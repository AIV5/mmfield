module

public import MMField.SquarePair

@[expose] public section

/-! Completing the missing slot on S. Read the two first-column
errors against the zeroth row, then use a different row for every
remaining error. -/

noncomputable section
namespace MMField.Chart
open Module LinearMap Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {m r δ b : ℕ} (C : Chart K 3 3 m r)

theorem first_zero {x} (hx : C.Ready x) (hi : C.FirstTail x)
    (hj : ∀ j : Fin 3, C.R 0 j x ∈ LinearMap.range C.tail) (i : Fin 2) :
    C.R i.succ 0 x = 0 := by
  obtain ⟨y,hy⟩ := hi i
  have he : y = 0 := by
    funext j
    obtain ⟨z,hz⟩ := hj j.succ
    have hh := C.R_symm hx i.succ 0 0 j.succ 0
    rw [← hy,← hz,tail_pos,ite_eq_left rfl,tail_zero] at hh
    exact hh
  rw [← hy,he,map_zero]

theorem first_vanish (hδ : r = 6*m+δ) :
    OnLarge K (5422*δ)
      (fun x : C.S => C.StableReady x.val ∧ ∀ i : Fin 2, C.R i.succ 0 x.val = 0) := by
  let T (b : Fin 3) := (C.R 0 b).comp C.S.subtype
  have ht (b) : LinearMap.range (T b) ≤ C.null :=
    (LinearMap.range_comp_le_range _ _).trans (C.R_null _ _)
  have he := C.cancel_many hδ T ht (C.first_tail hδ) (by
    intro x hx b l
    change C.W _ (_ * C.R _ _ x.val) = 0
    rw [C.R_symm hx.1.1]
    obtain ⟨y,hy⟩ := hx.2 0
    rw [← hy]
    exact C.annihilate (Fin.succ_ne_zero _) b (C.tail_mem y))
  rw [Fintype.card_fin] at he
  refine (he.relax (by omega : 5404*δ+3*(6*δ) ≤ 5422*δ)).mono ?_
  exact fun _ hx => ⟨hx.1.1,C.first_zero hx.1.1.1 hx.1.2 hx.2⟩

theorem all_zero {x} (hx : C.Ready x) (h : ∀ a b, C.R a b x ∈ LinearMap.range C.tail)
    (a b) : C.R a b x = 0 := by
  obtain ⟨y,hy⟩ := h a b
  obtain ⟨c,hc⟩ := exists_ne a
  have he : y = 0 := by
    funext j
    obtain ⟨z,hz⟩ := h c j.succ
    have hh := C.R_symm hx a b c j.succ c
    rw [← hy,← hz,tail_pos,ite_eq_left rfl,C.annihilate hc b (C.tail_mem z)] at hh
    exact hh
  rw [← hy,he,map_zero]

theorem square_complete (hδ : r = 6*m+δ) :
    OnLarge K (5476*δ) (fun x : C.S => C.Complete x.val ∧ ∀ a b, C.T a b x.val ∈ C.S) := by
  let T (u : Fin 3 × Fin 3) := (C.R u.1 u.2).comp C.S.subtype
  have ht (u) : LinearMap.range (T u) ≤ C.null :=
    (LinearMap.range_comp_le_range _ _).trans (C.R_null _ _)
  have he := C.cancel_many hδ T ht (C.first_vanish hδ) (by
    intro x hx u l
    change C.W _ (_ * C.R _ _ x.val) = 0
    rw [C.R_symm hx.1.1,hx.2,mul_zero,map_zero])
  rw [Fintype.card_prod,Fintype.card_fin] at he
  refine (he.relax (by omega : 5422*δ+3*3*(6*δ) ≤ 5476*δ)).mono ?_
  exact fun _ hx => ⟨⟨hx.1.1.1,C.all_zero hx.1.1.1 (fun a b => hx.2 (a,b))⟩,hx.1.1.2⟩

end MMField.Chart
