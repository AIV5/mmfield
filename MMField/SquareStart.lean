module

public import MMField.SquareChart

@[expose] public section

/-! Initial invariance on the large parameter subspace for (3,3).
The two commuting directions control one another through ker sumF. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

variable {K : Type*} [Field K] {m r δ : ℕ}

namespace Normal
variable (N : Normal K 2 2 m r 2)

theorem stable_part (hj : finrank K N.J = finrank K (Vec K m) + δ) :
    ∃ U ≤ N.core.common, finrank K N.core.common ≤ finrank K U + 4*δ ∧
      ∀ x ∈ U, ∀ i, ∃ y ∈ N.core.common, N.X y = N.D i * N.X x := by
  obtain ⟨Q,hQ⟩ := N.lift_diagonals
  let L : N.core.common →ₗ[K] (Fin 2 → Fin 2 → Vec K m) :=
    (row 0).comp (Q 1) - (row 1).comp (Q 0)
  have he : LinearMap.range L ≤ ker N.core.sumF := by
    rintro _ ⟨x,rfl⟩
    apply mem_ker.mpr
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [map_sub,Core.sumF_row,Core.sumF_row,N.lift_commute Q hQ,sub_self]
  have hi : Core.square N.core.common ≤ ker N.core.sumF := by
    intro x hx
    apply mem_ker.mpr
    rw [Core.sumF_apply]
    exact Finset.sum_eq_zero fun i _ => N.core.zero_on i ⟨_,Core.mem_square.mp hx i⟩
  have hd := (N.core.two_bounds hj).1
  rw [← Core.square_dim] at hd
  obtain ⟨E,hE,h⟩ := OnLarge.into L he hi hd
  refine ⟨E.map N.core.common.subtype,LinearMap.map_le_range.trans
    N.core.common.range_subtype.le,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    exact hE
  · rintro _ ⟨x,hx,rfl⟩ i
    refine ⟨Q i x,?_,hQ i x⟩
    have hh := Core.mem_square.mp (h x hx)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa [L,row] using hh 1
    · simpa [L,row] using hh 0

end Normal

namespace Chart
variable (C : Chart K 3 3 m r)

def Initial (x : Vec K m) := ∀ i j : Fin 2,
  ∃ y ∈ Core.square C.S, C.tail y = C.D i.succ 0 * C.X j.succ x

theorem initial_large (hδ : r = 6*m+δ) :
    OnLarge K (12*δ) (fun x : C.S => C.Initial x.val) := by
  obtain ⟨U,hu,h₀,h₁⟩ := C.normal.stable_part (C.jdim hδ)
  have h₂ : U ≤ Core.square C.S := hu.trans C.normal.core.common_wide
  have h₃ : finrank K (Core.square C.S) ≤ finrank K U + 6*δ := by
    have hh := (C.normal.core.gaps (C.jdim hδ)).1.trans (Nat.add_le_add_right h₀ _)
    exact hh.trans (by omega)
  let f (j : Fin 2) := (MMField.row j).comp C.S.subtype
  have hf (j) : LinearMap.range (f j) ≤ Core.square C.S := by
    rintro _ ⟨x,rfl⟩
    apply Core.mem_square.mpr
    intro i
    by_cases h : i = j
    · subst i
      simp [f,MMField.row]
    · simp [f,MMField.row,h]
  have he := OnLarge.many fun j => OnLarge.into (f j) (hf j) h₂ h₃
  rw [Fintype.card_fin,show 2*(6*δ) = 12*δ by omega] at he
  refine he.mono ?_
  intro x hx i j
  obtain ⟨y,hy,heq⟩ := h₁ _ (hx j) i
  refine ⟨y,C.normal.core.common_wide hy,?_⟩
  change C.tail y = C.D i.succ 0 * C.tail (MMField.row (K:=K) j x.val) at heq
  rwa [tail_row] at heq

def ZeroClean (x : Vec K m) := ∀ b j : Fin 2,
  C.off 0 b.succ j.succ x ∈ LinearMap.range C.tail

theorem zero_clean (hδ : r = 6*m+δ) :
    OnLarge K (4*(12*δ+6*δ)) (fun x : C.S => C.Initial x.val ∧ C.ZeroClean x.val) := by
  have h (b j : Fin 2) :
      OnLarge K (12*δ+6*δ) (fun x : C.S =>
        C.Initial x.val ∧ C.off 0 b.succ j.succ x.val ∈ LinearMap.range C.tail) := by
    let T := (C.off 0 b.succ j.succ).comp C.S.subtype
    have ht : LinearMap.range T ≤ C.null :=
      (LinearMap.range_comp_le_range _ _).trans (C.off_null _ _ _)
    refine C.cancelB hδ 0 ht (C.initial_large hδ) ?_
    intro x hx l
    have hh (a c : Fin 2) :
        C.W l.succ (C.D (Fin.succ (0:Fin 2)) 0 * (C.D 0 a.succ * C.X c.succ x.val)) = 0 := by
      obtain ⟨y,_,he⟩ := hx 0 c
      rw [mul_left_comm,← he,C.tail_pos,ite_eq_right (Fin.succ_ne_zero _)]
    have hp : C.W l.succ (C.D (Fin.succ (0:Fin 2)) 0 * C.pre 0 x.val) = 0 := by
      obtain ⟨c,hc⟩ := Fin.exists_succ_eq_of_ne_zero (C.col_ne 0)
      change C.W _ (_ * (C.D 0 (C.col 0) * C.X (C.col 0) x.val)) = _
      rw [← hc]
      exact hh c c
    change C.W _ (_ * C.off _ _ _ x.val) = _
    rw [off_eq,mul_sub,map_sub,hh]
    split
    · rw [hp,sub_self]
    · simp
  have he := OnLarge.many (ι := Fin 2 × Fin 2) (fun t => h t.1 t.2)
  rw [Fintype.card_prod,Fintype.card_fin] at he
  exact he.mono fun _ hx => ⟨(hx (0,0)).1,fun b j => (hx (b,j)).2⟩

def firstOp (i : Fin 2) : Module.End K (Vec K m) :=
  (C.W 0).comp ((C.op i.succ 0).comp (C.pre 0))

def ScalarAt (x : Vec K m) := ∀ i : Fin 2, C.firstOp i x ∈ C.S ∧
  ∀ j : Fin 3, j ≠ 0 → C.D i.succ 0 * C.X j x = C.X j (C.firstOp i x)

theorem initial_scalar {x : Vec K m} (h : C.Initial x) (h' : C.ZeroClean x) : C.ScalarAt x := by
  intro i
  have he (j : Fin 2) : ∃ y ∈ Core.square C.S,
      C.tail y = C.D i.succ 0 * C.X j.succ x ∧ y = MMField.row (K:=K) j (C.firstOp i x) := by
    obtain ⟨y,hy,hy'⟩ := h i j
    refine ⟨y,hy,hy',?_⟩
    funext l
    obtain ⟨z,hz⟩ := h' l j
    have hh := C.tail_zero z i.succ 0
    rw [hz,off_eq,mul_sub,map_sub,mul_left_comm,← hy',tail_pos,ite_eq_left rfl,
      sub_eq_zero] at hh
    by_cases hl : l = j
    · subst l
      simpa [MMField.row,firstOp,op] using hh
    · simpa [MMField.row,hl] using hh
  constructor
  · obtain ⟨y,hy,_,h₀⟩ := he 0
    simpa [h₀,MMField.row] using Core.mem_square.mp hy 0
  · intro j hj
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    obtain ⟨y,_,ha,hb⟩ := he a
    rw [← ha,hb,tail_row]

theorem scalar_large (hδ : r = 6*m+δ) :
    OnLarge K (72*δ) (fun x : C.S => C.ScalarAt x.val) :=
  ((C.zero_clean hδ).relax (by omega : 4*(12*δ+6*δ) ≤ 72*δ)).mono fun _ h =>
    C.initial_scalar h.1 h.2

end Chart
end MMField
