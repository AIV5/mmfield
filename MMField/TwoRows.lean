module

public import MMField.LargeKernel

@[expose] public section

/-! Dimension estimates for the 3 by 3 pair. A vector belongs to wide if
it can be inserted in either slot of the range of the total B map. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

variable {K M J V W : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup J]
    [Module K J] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {δ a b : ℕ}

namespace OnLarge

theorem trim [FiniteDimensional K V] [FiniteDimensional K W]
    {P Q : V → Prop} (hp : OnLarge K a P) (T : V →ₗ[K] W) {D E : Submodule K W}
    (hT : ∀ x, P x → T x ∈ E) (hd : D ≤ E) (he : finrank K E ≤ finrank K D + b)
    (hq : ∀ x, P x → T x ∈ D → Q x) : OnLarge K (a+b) Q := by
  obtain ⟨U,hu,h⟩ := hp
  have hh : LinearMap.range (T.domRestrict U) ≤ E := by
    rintro _ ⟨x,rfl⟩
    exact hT x (h x x.property)
  obtain ⟨L,hl,hL⟩ := into (T.domRestrict U) hh hd he
  refine ⟨L.map U.subtype,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    omega
  · rintro _ ⟨x,hx,rfl⟩
    exact hq _ (h x x.property) (hL x hx)

end OnLarge

namespace Core
variable (C : Core K M J 2 2)

def wide : Submodule K M := ⨅ i : Fin 2, (LinearMap.range C.total).comap (row i)
def square (H : Submodule K M) : Submodule K (Fin 2 → M) :=
  Submodule.pi Set.univ (fun _ => H)

theorem mem_square {H : Submodule K M} {x} : x ∈ square H ↔ ∀ i, x i ∈ H := by
  simp [square,Submodule.mem_pi]

theorem common_wide : C.common ≤ square C.wide := by
  intro x hx
  exact mem_square.mpr (fun j => (Submodule.mem_iInf (fun i : Fin 2 => (LinearMap.range C.total).comap (row i))).mpr fun i => C.in_total ⟨x,hx⟩ i j)

theorem wide_range : square C.wide ≤ LinearMap.range C.total := by
  intro x hx
  have h : ∑ i, row (K:=K) i (x i) = x := by
    funext j
    simp [row,Finset.sum_apply,Pi.single_apply]
  rw [← h]
  exact Submodule.sum_mem _ (fun i _ =>
    (Submodule.mem_iInf (fun i : Fin 2 => (LinearMap.range C.total).comap (row i))).mp (mem_square.mp hx i) i)

def pairs : (Fin 2 → M) →ₗ[K] (Fin 2 → J) :=
  (row 0).comp (C.F 1) - (row 1).comp (C.F 0)

theorem pairs_le : LinearMap.range C.pairs ≤ ker C.total := by
  rintro _ ⟨x,rfl⟩
  exact (C.rel 0 1 x).property

theorem pairs_ker : ker C.pairs = C.common := by
  ext x
  rw [mem_ker,mem_ker]
  constructor
  · intro hx
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa [pairs,row,stack] using congrFun hx 1
    · simpa [pairs,row,stack] using congrFun hx 0
  · intro hx
    have hf (i) : C.F i x = 0 := congrFun hx i
    simp [pairs,hf]

/-- Images of the allowed pair parameters. -/
def relationSpace := (square C.wide).map C.pairs

theorem relation_le : C.relationSpace ≤ ker C.total :=
  le_trans (LinearMap.map_le_range) C.pairs_le

theorem pair_parameter (x : Fin 2 → M) (h : ∀ i j, C.A j (C.F i x) ∈ LinearMap.range C.total) :
    x ∈ square C.wide := by
  apply mem_square.mpr
  intro j
  apply (Submodule.mem_iInf (fun i : Fin 2 => (LinearMap.range C.total).comap (row i))).mpr
  intro i
  change row (K:=K) i (x j) ∈ LinearMap.range C.total
  rw [← C.split]
  exact Submodule.add_mem _ (h i j) ⟨_,C.total_row i _⟩

variable [FiniteDimensional K M] [FiniteDimensional K J]

theorem square_dim (H : Submodule K M) : finrank K (square H) = 2*finrank K H := by
  let e : (Fin 2 → H) ≃ₗ[K] square H :=
    { toFun := fun x => ⟨fun i => (x i).val,mem_square.mpr fun i => (x i).property⟩
      invFun := fun x i => ⟨x.val i,mem_square.mp x.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq]
  simp [finrank_pi_fintype]

theorem gaps (hδ : finrank K J = finrank K M + δ) :
    finrank K (square C.wide) ≤ finrank K C.common + 2*δ ∧
    3*finrank K M ≤ 4*finrank K C.wide + 5*δ ∧
    finrank K (ker C.total) ≤ finrank K (LinearMap.range C.pairs) + 2*δ := by
  obtain ⟨_,hn,hb⟩ := C.two_bounds hδ
  have h₁ := finrank_mono C.common_wide
  have h₂ := finrank_mono C.wide_range
  have h₃ := C.total.finrank_range_add_finrank_ker
  have h₄ := C.pairs.finrank_range_add_finrank_ker
  have h₅ := square_dim C.wide
  rw [pairs_ker] at h₄
  simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at h₃ h₄
  omega

theorem relation_dim (hδ : finrank K J = finrank K M + δ) :
    finrank K C.relationSpace ≤ 2*δ := by
  have he := Growth.rank_restrict C.pairs (square C.wide)
  rw [pairs_ker, inf_eq_right.mpr C.common_wide] at he
  have := (C.gaps hδ).1
  unfold relationSpace
  omega

theorem single_kernel (hδ : finrank K J = finrank K M + δ) (i : Fin 2) :
    finrank K (ker (C.B i)) ≤ 6*δ := by
  obtain ⟨j,hj⟩ := exists_ne i
  let T : (ker (C.F i) × ↥C.common) →ₗ[K] (Fin 2 → Fin 2 → M) :=
    (row i).comp ((ker (C.F i)).subtype.comp (LinearMap.fst K _ _)) +
    (row j).comp (C.common.subtype.comp (LinearMap.snd K _ _))
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ he
    change row (K:=K) i x.val + row (K:=K) j y.val = 0 at he
    apply Prod.ext
    · apply Subtype.ext
      simpa [row,Ne.symm hj] using congrFun he i
    · apply Subtype.ext
      simpa [row,hj] using congrFun he j
  have ht : LinearMap.range T ≤ ker C.sumF := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    apply mem_ker.mpr
    change C.sumF (row (K:=K) i x.val + row (K:=K) j y.val) = 0
    rw [map_add,sumF_row,sumF_row,C.zero_on,mem_ker.mp x.property,zero_add]
  have h₀ := (finrank_mono ht).trans (C.two_bounds hδ).1
  rw [finrank_range_of_inj hi,finrank_prod] at h₀
  let g : ker (C.B i) →ₗ[K] (Fin 2 → J) := (row i).comp (ker (C.B i)).subtype
  have hg (x) : g x ∈ ker C.total := mem_ker.mpr ((C.total_row _ _).trans (mem_ker.mp x.property))
  let G := g.codRestrict _ hg
  have hG : Function.Injective G := by
    intro x y he
    apply Subtype.ext
    have hh : row (K:=K) i x.val = row (K:=K) i y.val := congrArg Subtype.val he
    simpa [row] using congrFun hh i
  have h₁ : LinearMap.range G ≤ ker (C.take j) := by
    rintro _ ⟨x,rfl⟩
    apply mem_ker.mpr
    change row (K:=K) i x.val j = 0
    simp [row,hj]
  have h₂ : LinearMap.range (C.F i) ≤ LinearMap.range (C.take j) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,C.take_rel hj x⟩
  have h₃ := finrank_mono h₁
  rw [finrank_range_of_inj hG] at h₃
  have h₄ := finrank_mono h₂
  have h₅ := (C.take j).finrank_range_add_finrank_ker
  have h₆ := (C.gaps hδ).2.2
  have h₇ := C.pairs.finrank_range_add_finrank_ker
  rw [pairs_ker] at h₇
  have h₈ := (C.F i).finrank_range_add_finrank_ker
  omega

end Core
end MMField
