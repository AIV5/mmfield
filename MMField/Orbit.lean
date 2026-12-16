module

public import MMField.DefectBounds

@[expose] public section

/-! Follow a single diagonal for s steps. To land back in the full
input space at step s it suffices to keep the first s-1 iterates in the
common kernel. This saves one step in both finite-field inequalities. -/

noncomputable section
namespace MMField.Normal
open LinearMap Module

universe u
variable {K : Type u} [Field K] {p k m r d s : ℕ} (N : Normal K p k m r (d+1))

theorem lift_diagonals :
    ∃ Q : Fin (d+1) → N.core.common →ₗ[K] (Fin k → Vec K m),
      ∀ i x, N.X (Q i x) = N.D i * N.X x.val := by
  obtain ⟨g,hg⟩ := N.X.exists_leftInverse_of_injective (ker_eq_bot.mpr N.inj)
  refine ⟨fun i => (g.comp ((LinearMap.mulLeft K (N.D i)).comp N.X)).domRestrict
    N.core.common, ?_⟩
  intro i x
  have hf : N.F i x.val = 0 := N.core.zero_on i x
  let z : ker N.W := ⟨N.D i * N.X x.val,mem_ker.mpr (N.dx i x.val)⟩
  have hm : z ∈ LinearMap.range N.xMap := (Submodule.Quotient.mk_eq_zero _).mp hf
  obtain ⟨y,hy⟩ := hm
  have he : N.X y = N.D i * N.X x.val := congrArg Subtype.val hy
  change N.X (g (N.D i * N.X x.val)) = _
  rw [← he, show g (N.X y) = y from DFunLike.congr_fun hg y]

theorem lift_commute (Q : Fin (d+1) → N.core.common →ₗ[K] (Fin k → Vec K m))
    (hQ : ∀ i x, N.X (Q i x) = N.D i * N.X x.val) (i j x) :
    N.core.F i (Q j x) = N.core.F j (Q i x) := by
  let z := fun a b => (⟨N.D a * N.X (Q b x), mem_ker.mpr (N.dx a (Q b x))⟩ : ker N.W)
  have he : z i j = z j i := by
    apply Subtype.ext
    change N.D i * N.X (Q j x) = N.D j * N.X (Q i x)
    rw [hQ, hQ, mul_left_comm]
  exact congrArg (LinearMap.range N.xMap).mkQ he

/-- At cost at most s times the one-step loss, the (s+1)-st power
lands in the image of X. The statement includes s = 0. -/
theorem orbit (s : ℕ) :
    ∃ (e : ℕ) (H : Submodule K ↥N.core.common),
      d*e + (d+1)*finrank K N.core.common ≤ finrank K (ker N.core.sumF) ∧
      finrank K N.core.common ≤ s*e + finrank K H ∧
      ∀ x : H, N.D 0 ^ (s+1) * N.X x.val.val ∈ LinearMap.range N.X := by
  obtain ⟨Q,hQ⟩ := N.lift_diagonals
  let U := N.core.common
  let f := N.core.stack.comp (Q 0)
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr Subtype.val_injective)
  let A : Module.End K U := g.comp (Q 0)
  let B : U →ₗ[K] (Fin s → LinearMap.range f) :=
    LinearMap.pi fun i => f.rangeRestrict.comp (A^i.val)
  refine ⟨finrank K (LinearMap.range f),ker B,N.core.movement Q (N.lift_commute Q hQ),?_,?_⟩
  · have he := B.finrank_range_add_finrank_ker
    have hl := (LinearMap.range B).finrank_le
    rw [show finrank K (Fin s → LinearMap.range f) =
      s*finrank K (LinearMap.range f) by simp [finrank_pi_fintype]] at hl
    exact he.symm.le.trans (Nat.add_le_add_right hl _)
  · intro x
    have ha (j : ℕ) (hj : j ≤ s) :
        N.X ((A^j) x.val).val = N.D 0 ^ j * N.X x.val.val := by
      induction j with
      | zero => simp
      | succ j ih =>
        let y := (A^j) x.val
        have hy : Q 0 y ∈ U := by
          apply mem_ker.mpr
          exact congrArg Subtype.val (congrFun (mem_ker.mp x.property) ⟨j,hj⟩)
        have h₀ : (A y).val = Q 0 y :=
          congrArg Subtype.val (DFunLike.congr_fun hg (⟨_,hy⟩ : U))
        rw [pow_succ' A, Module.End.mul_apply, h₀, hQ, pow_succ' (N.D 0), mul_assoc,
          ← ih (by omega)]
    refine ⟨Q 0 ((A^s) x.val),?_⟩
    rw [hQ,ha _ le_rfl,pow_succ',mul_assoc]

/-- A return to the image of X detects vectors supported in one input row. -/
def Detects (s : ℕ) (j : Fin k) : Prop :=
  ∀ x : Fin k → Vec K m, N.D 0 ^ s * N.X x ∈ LinearMap.range N.X →
    (∀ i, i ≠ j → x i = 0) → x j = 0

theorem finite_four (N : Normal K 3 1 m r 3) {δ : ℕ} (hδ : r = 6*m+δ)
    (h : N.Detects (s+1) 0) : 2*m ≤ (27*s+19)*δ := by
  have hj : finrank K N.J = finrank K (Vec K m) + δ := by
    have he := N.dim
    rw [show finrank K (Vec K m) = m by simp [Vec]]
    omega
  obtain ⟨ha,hb⟩ := N.core.three_bounds 0 hj
  obtain ⟨e,H,he,hn,hH⟩ := N.orbit s
  have hz : finrank K H = 0 := by
    have hsub : Subsingleton H := by
      suffices hh : ∀ x : H, x = 0 from ⟨fun a b => (hh a).trans (hh b).symm⟩
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      rw [show i = 0 by omega]
      exact h x.val.val (hH x) (by intro j hj; omega)
    exact finrank_zero_of_subsingleton
  rw [show finrank K (Fin 1 → Vec K m) = m by simp [Vec, finrank_pi_fintype],
    show finrank K (Vec K m) = m by simp [Vec]] at hb
  have he' : e ≤ 9 * δ := by have := he.trans ha; omega
  have ht := Nat.mul_le_mul_left s he'
  rw [Nat.add_mul, Nat.mul_assoc 27]
  rw [Nat.mul_left_comm s 9] at ht
  omega

theorem finite_three (N : Normal K 2 2 m r 2) {δ : ℕ} (hδ : r = 6*m+δ)
    (h : N.Detects (s+1) 0) : 3*m ≤ (16*s+9)*δ := by
  have hj : finrank K N.J = finrank K (Vec K m) + δ := by
    have he := N.dim
    rw [show finrank K (Vec K m) = m by simp [Vec]]
    omega
  obtain ⟨ha,hb,hc⟩ := N.core.two_bounds hj
  obtain ⟨e,H,he,hn,hH⟩ := N.orbit s
  have hz : 2 * finrank K H ≤ finrank K (LinearMap.range N.core.total) := by
    let T : (Fin 2 → H) →ₗ[K] (Fin 2 → Vec K m) :=
      LinearMap.pi fun i => (LinearMap.proj 1).comp (N.core.common.subtype.comp
        (H.subtype.comp (LinearMap.proj i)))
    have hm : LinearMap.range T ≤ LinearMap.range N.core.total := by
      rintro _ ⟨x,rfl⟩
      have hh : T x = ∑ i, row (K:=K) i ((x i).val.val 1) := by
        funext i
        simp [T,row,Finset.sum_apply,Pi.single_apply]
      rw [hh]
      exact Submodule.sum_mem _ (fun i _ => N.core.in_total (x i).val i 1)
    have hi : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      funext i
      apply Subtype.ext
      apply Subtype.ext
      funext j
      have h₁ : (x i).val.val 1 = 0 := congrFun hx i
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact h _ (hH (x i)) (by intro l hl; rw [show l = 1 by omega]; exact h₁)
      · exact h₁
    have hh := Submodule.finrank_mono hm
    rw [finrank_range_of_inj hi] at hh
    have pair_dim (V : Type u) [AddCommGroup V] [Module K V] [Module.Finite K V] :
        finrank K (Fin 2 → V) = 2 * finrank K V := by simp [finrank_pi_fintype]
    have hv := pair_dim ↥H
    exact hv.ge.trans hh
  rw [show finrank K (Vec K m) = m by simp [Vec]] at hb
  have he' : e ≤ 4 * δ := by have := he.trans ha; omega
  have ht := Nat.mul_le_mul_left s he'
  rw [Nat.add_mul, Nat.mul_assoc 16]
  rw [Nat.mul_left_comm s 4] at ht
  omega

end MMField.Normal
