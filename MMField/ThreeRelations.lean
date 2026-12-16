module

public import MMField.TwoRows

@[expose] public section

/-! On three output rows, there are few relations among the images
of the F maps. There are also few relations on two slots of the total
B map beyond those parametrized by the corresponding pair of F maps. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

variable {K M J V W : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup J]
    [Module K J] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K M] [FiniteDimensional K J] [FiniteDimensional K V]
    {δ b : ℕ}

omit [FiniteDimensional K V] in
theorem partial_inverse (f : V →ₗ[K] W) :
    ∃ g : W →ₗ[K] V, ∀ x ∈ LinearMap.range f, f (g x) = x := by
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨l,hl⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨r.comp l,?_⟩
  intro x hx
  let y : LinearMap.range f := ⟨x,hx⟩
  rw [comp_apply,show l x = y from DFunLike.congr_fun hl y]
  exact congrArg Subtype.val (DFunLike.congr_fun hr y)

namespace Core
variable (C : Core K M J 3 1)
local notation "U" => (Fin 1 → M)

def cube (H : Submodule K U) : Submodule K (Fin 3 → U) :=
  Submodule.pi Set.univ (fun _ => H)

omit [FiniteDimensional K M] in
theorem mem_cube {H : Submodule K U} {x} : x ∈ cube H ↔ ∀ i, x i ∈ H := by
  simp [cube,Submodule.mem_pi]

theorem cube_dim (H : Submodule K U) : finrank K (cube H) = 3*finrank K H := by
  let e : (Fin 3 → H) ≃ₗ[K] cube H :=
    { toFun := fun x => ⟨fun i => (x i).val,mem_cube.mpr fun i => (x i).property⟩
      invFun := fun x i => ⟨x.val i,mem_cube.mp x.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq]
  simp [finrank_pi_fintype]

omit [FiniteDimensional K M] [FiniteDimensional K J] in
theorem cube_le : cube C.common ≤ ker C.sumF := by
  intro x hx
  apply mem_ker.mpr
  rw [sumF_apply]
  exact Finset.sum_eq_zero fun i _ => C.zero_on i ⟨_,mem_cube.mp hx i⟩

theorem uncross (hδ : finrank K J = finrank K M + δ) {i j : Fin 3} (hij : i ≠ j)
    (A B : V →ₗ[K] U) {P : V → Prop} (hp : OnLarge K b P)
    (he : ∀ x, P x → C.F i (A x) = C.F j (B x)) :
    OnLarge K (b+18*δ) (fun x => P x ∧ A x ∈ C.common) := by
  let L := (row i).comp A - (row j).comp B
  have hh (x) (hx : P x) : L x ∈ ker C.sumF := by
    rw [mem_ker]
    simp only [L,LinearMap.sub_apply,comp_apply,map_sub,sumF_row,he x hx,sub_self]
  refine hp.trim L hh C.cube_le ?_ ?_
  · rw [cube_dim]
    exact (C.three_bounds 0 hδ).1
  · intro x hx hm
    exact ⟨hx,by simpa [L,row,hij] using mem_cube.mp hm i⟩

theorem almost_common (hδ : finrank K J = finrank K M + δ) {i j : Fin 3} (hij : i ≠ j) :
    finrank K (C.H i) ≤ finrank K C.common + 18*δ := by
  have hh : OnLarge K 0 (fun _ : C.H i => True) := OnLarge.all (fun _ => trivial)
  obtain ⟨V,hV,h⟩ := C.uncross hδ hij (C.H i).subtype 0 hh (by
    intro x _
    rw [zero_apply,map_zero]
    exact mem_ker.mp x.property)
  have he : V.map (C.H i).subtype ≤ C.common := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).2
  rw [zero_add] at hV
  have hi := finrank_mono he
  rw [Submodule.finrank_map_subtype_eq] at hi
  omega

def pairMap (i j : Fin 3) : U →ₗ[K] (Fin 3 → J) :=
  (row i).comp (C.F j) - (row j).comp (C.F i)

def walls (l : Fin 3) := (ker C.total ⊓ ker (LinearMap.proj l) : Submodule K (Fin 3 → J))

omit [FiniteDimensional K M] [FiniteDimensional K J] in
theorem pair_walls {i j l : Fin 3} (hil : i ≠ l) (hjl : j ≠ l) :
    LinearMap.range (C.pairMap i j) ≤ C.walls l := by
  rintro _ ⟨x,rfl⟩
  exact ⟨(C.rel i j x).property,mem_ker.mpr (C.take_other (Ne.symm hil) (Ne.symm hjl) x)⟩

theorem pair_gap (hδ : finrank K J = finrank K M + δ)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    finrank K (C.walls l) ≤ finrank K (LinearMap.range (C.pairMap i j)) + 21*δ := by
  let I := (C.I i ⊔ C.I j : Submodule K J)
  have h₀ : finrank K C.images ≤ finrank K I + finrank K (C.I l) := by
    have hh := I.finrank_sup_add_finrank_inf_eq (C.I l)
    rw [show I ⊔ C.I l = C.images from C.triple i j l hij hil hjl] at hh
    omega
  have hl (a) (ha : a ≠ l) : C.I a ≤ (ker C.total).map (LinearMap.proj l) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(C.rel l a x).property,C.take_rel (Ne.symm ha) x⟩
  have h₁ := finrank_mono (sup_le (hl i hil) (hl j hjl))
  have h₂ := Growth.rank_restrict (LinearMap.proj l) (ker C.total)
  have h₃ : C.common ≤ C.H l := fun x hx => mem_ker.mpr (C.zero_on l ⟨x,hx⟩)
  have h₄ : ker (C.pairMap i j) ≤ C.H i := by
    intro x hx
    apply mem_ker.mpr
    simpa [pairMap,row,Ne.symm hij] using congrFun (mem_ker.mp hx) j
  have ha := finrank_mono h₃
  have hb := (finrank_mono h₄).trans (C.almost_common hδ hij)
  have hc := (C.pairMap i j).finrank_range_add_finrank_ker
  have hd : finrank K (C.I l) + finrank K (C.H l) = finrank K U :=
    (C.F l).finrank_range_add_finrank_ker
  have ht := (LinearMap.range C.total).finrank_sup_add_finrank_inf_eq (C.images.map (C.A 0))
  rw [C.covered 0,finrank_top] at ht
  have hx := C.total.finrank_range_add_finrank_ker
  have hy := Submodule.finrank_map_le (C.A 0) C.images
  simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul,hδ] at ht hx
  unfold walls
  unfold I at h₀
  omega

end Core
end MMField
