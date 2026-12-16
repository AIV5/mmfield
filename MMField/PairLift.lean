module

public import MMField.ThreeRelations

@[expose] public section

/-! Lift three compatible classes to a single parameter. The same
linear section of F₀ is used for both pairs. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

variable {K M J V W : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup J]
    [Module K J] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K M] [FiniteDimensional K J] [FiniteDimensional K V]
    {δ b : ℕ}
namespace Core
variable (C : Core K M J 3 1)
local notation "U" => (Fin 1 → M)

theorem pair_lift (hδ : finrank K J = finrank K M + δ) {j l : Fin 3}
    (hj : 0 ≠ j) (hl : 0 ≠ l) (hjl : j ≠ l) (T : Fin 3 → V →ₗ[K] J)
    (g : J →ₗ[K] U) (hg : ∀ x ∈ LinearMap.range (C.F 0), C.F 0 (g x) = x)
    {P : V → Prop} (hp : OnLarge K b P)
    (he : ∀ x, P x → C.B 0 (T j x) = C.B j (T 0 x)) :
    OnLarge K (b+21*δ+18*δ)
      (fun x => P x ∧ C.F 0 (g (T 0 x)) = T 0 x ∧ C.F j (g (T 0 x)) = T j x) := by
  let L := (row (0:Fin 3)).comp (T j) - (row j).comp (T 0)
  have hh (x) (hx : P x) : L x ∈ C.walls l := by
    constructor
    · apply mem_ker.mpr
      simp only [L,LinearMap.sub_apply,comp_apply,map_sub,total_row,he x hx,sub_self]
    · simp [L,mem_ker,row,Ne.symm hl,Ne.symm hjl]
  obtain ⟨f,hf⟩ := partial_inverse (C.pairMap 0 j)
  let A := f.comp L
  have ha : OnLarge K (b+21*δ) (fun x => P x ∧ C.F 0 (A x) = T 0 x ∧ C.F j (A x) = T j x) := by
    refine hp.trim L hh (C.pair_walls hl hjl) (C.pair_gap hδ hj hl hjl) ?_
    intro x hx hm
    have hu : C.pairMap 0 j (A x) = L x := hf _ hm
    refine ⟨hx,?_,?_⟩
    · simpa [pairMap,L,row,Ne.symm hj] using congrFun hu j
    · simpa [pairMap,L,row,hj] using congrFun hu 0
  have hr := C.uncross hδ hj (A - g.comp (T 0)) 0 ha (by
    intro x hx
    rw [LinearMap.sub_apply,comp_apply g,map_sub,hx.2.1,hg _ ⟨_,hx.2.1⟩,sub_self,
      zero_apply,map_zero])
  refine hr.mono ?_
  intro x hx
  refine ⟨hx.1.1,hg _ ⟨_,hx.1.2.1⟩,?_⟩
  have hy : C.F j ((A-g.comp (T 0)) x) = 0 := C.zero_on j ⟨_,hx.2⟩
  rw [LinearMap.sub_apply,comp_apply g,map_sub,sub_eq_zero,hx.1.2.2] at hy
  exact hy.symm

theorem triple_lift (hδ : finrank K J = finrank K M + δ)
    (T : Fin 3 → V →ₗ[K] J) {P : V → Prop} (hp : OnLarge K b P)
    (he : ∀ x, P x → ∀ i j, C.B i (T j x) = C.B j (T i x)) :
    ∃ v : V →ₗ[K] U, OnLarge K (2*(b+39*δ))
      (fun x => P x ∧ ∀ j, C.F j (v x) = T j x) := by
  obtain ⟨g,hg⟩ := partial_inverse (C.F 0)
  have h₁ := C.pair_lift hδ (j:=1) (l:=2) (by decide) (by decide) (by decide)
    T g hg hp (fun x hx => he x hx _ _)
  have h₂ := C.pair_lift hδ (j:=2) (l:=1) (by decide) (by decide) (by decide)
    T g hg hp (fun x hx => he x hx _ _)
  refine ⟨g.comp (T 0),?_⟩
  rw [show 2*(b+39*δ)=b+21*δ+18*δ+(b+21*δ+18*δ) by omega]
  refine (h₁.inter h₂).mono ?_
  intro x hx
  refine ⟨hx.1.1,?_⟩
  intro j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact hx.1.2.1
  · exact hx.1.2.2
  · exact hx.2.2.2

end Core
end MMField
