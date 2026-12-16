module

public import MMField.Directions
public import MMField.FiniteRemainder

@[expose] public section

/-! No positive width attains the nonexceptional limit p+q, over any
field. Two directions and polynomial interpolation suffice. -/

noncomputable section
namespace MMField
open Module LinearMap
variable {K : Type*} [Field K] {p q m d k r : ℕ}

namespace Directions

/-- If the sum of the F maps has no extra kernel, the diagonal preserves
X of the common kernel. Projection away from row zero is then injective. -/
theorem thin (N : Normal K p (k+1) m r (d+1)) (hd : 0 < d)
    (hker : finrank K (ker N.core.sumF) ≤ (d+1)*finrank K N.core.common)
    (ho : ∀ U : Submodule K (Vec K r), U ≤ LinearMap.range N.X →
      (∀ x ∈ U, N.D 0 * x ∈ U) → ∀ x, N.X x ∈ U → (∀ j, j ≠ 0 → x j = 0) → x 0 = 0) :
    finrank K N.core.common ≤ k*m := by
  obtain ⟨Q,hQ⟩ := N.lift_diagonals
  have he := (N.core.movement Q (N.lift_commute Q hQ)).trans hker
  have hz : finrank K (LinearMap.range (N.core.stack.comp (Q 0))) = 0 := by
    have hh : d * finrank K (LinearMap.range (N.core.stack.comp (Q 0))) = 0 := by omega
    exact (Nat.mul_eq_zero.mp hh).resolve_left hd.ne'
  let U := N.core.common.map N.X
  have hu : U ≤ LinearMap.range N.X := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hi : ∀ x ∈ U, N.D 0 * x ∈ U := by
    rintro _ ⟨y,hy,rfl⟩
    let x : N.core.common := ⟨y,hy⟩
    have hx : Q 0 x ∈ N.core.common := by
      have hh := LinearMap.mem_range_self (N.core.stack.comp (Q 0)) x
      rw [Submodule.finrank_eq_zero.mp hz] at hh
      exact mem_ker.mpr hh
    exact ⟨Q 0 x,hx,hQ 0 x⟩
  let f : N.core.common →ₗ[K] (Fin k → Vec K m) :=
    LinearMap.pi fun i => (LinearMap.proj i.succ).comp N.core.common.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have ht (i : Fin k) : x.val i.succ = 0 := congrFun hx i
    have h₀ : x.val 0 = 0 := by
      apply ho U hu hi _ (show N.X x.val ∈ U from ⟨_,x.property,rfl⟩)
      intro j hj
      cases j using Fin.cases with
      | zero => contradiction
      | succ i => exact ht i
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => exact h₀
    | succ i => exact ht i
  exact (finrank_le_finrank_of_injective hf).trans (by simp [Vec,finrank_pi_fintype])

theorem no_four [Infinite K] (hm : 0 < m) (S : Scheme K 4 2 m (6*m)) : False := by
  obtain ⟨N,h⟩ := obstruction (d:=2) (k:=0) S
  have he : finrank K N.J = finrank K (Vec K m) + 0 := by
    have := N.dim
    rw [show finrank K (Vec K m) = m by simp [Vec]]
    omega
  obtain ⟨ha,hb⟩ := N.core.three_bounds 0 he
  rw [show finrank K (Fin (0+1) → Vec K m) = m by simp [Vec,finrank_pi_fintype],
    show finrank K (Vec K m) = m by simp [Vec]] at hb
  have ht := thin N (by decide) (by simpa using ha) h
  omega

theorem no_three [Infinite K] (hm : 0 < m) (S : Scheme K 3 3 m (6*m)) : False := by
  obtain ⟨N,h⟩ := obstruction (d:=1) (k:=1) S
  have he : finrank K N.J = finrank K (Vec K m) + 0 := by
    have := N.dim
    rw [show finrank K (Vec K m) = m by simp [Vec]]
    omega
  obtain ⟨ha,hb,_⟩ := N.core.two_bounds he
  rw [show finrank K (Vec K m) = m by simp [Vec]] at hb
  have ht := thin N (by decide) (by simpa using ha) h
  have hb' := hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht) _)
  omega

end Directions

theorem strict_four (K : Type*) [Field K] (hm : 0 < m) : 6*m < rank K 4 2 m := by
  by_contra! h
  obtain ⟨S⟩ := ((hasFormula_iff.mpr h).baseChange
    (algebraMap K (AlgebraicClosure K))).scheme
  exact Directions.no_four hm S

theorem strict_three (K : Type*) [Field K] (hm : 0 < m) : 6*m < rank K 3 3 m := by
  by_contra! h
  obtain ⟨S⟩ := ((hasFormula_iff.mpr h).baseChange
    (algebraMap K (AlgebraicClosure K))).scheme
  exact Directions.no_three hm S

/-- Strictness holds without any condition on the characteristic or size of K. -/
theorem rank_strict_baseline (K : Type*) [Field K] (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) : (p+q)*m < rank K p q m := by
  by_cases h : q = 2
  · subst q
    have ha := excess_mono K (a:=4) (b:=2) (by decide) (by decide)
      (by omega : 4 ≤ p) le_rfl m
    have := strict_four K hm
    omega
  by_cases h' : p = 2
  · subst p
    have ha := excess_mono K (a:=4) (b:=2) (by decide) (by decide)
      (by omega : 4 ≤ q) le_rfl m
    have := strict_four K hm
    rw [rank_swap_first, Nat.add_comm 2 q]
    omega
  have ha := excess_mono K (a:=3) (b:=3) (by decide) (by decide)
    (by omega : 3 ≤ p) (by omega : 3 ≤ q) m
  have := strict_three K hm
  omega

theorem slope_not_attained (K : Type*) [Field K] [Infinite K]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    slope K p q < (rank K p q m : ℝ) / m := by
  rw [slope_infinite K hp hq hs, lt_div_iff₀ (Nat.cast_pos.mpr hm)]
  exact_mod_cast rank_strict_baseline K hp hq hs hm

end MMField
