module

public import MMField.Quotient

@[expose] public section

/-! The kernel of the sum of the F maps controls movement of the common
kernel under an individual diagonal. Only linear algebra is used here. -/

noncomputable section
namespace MMField.Core
open Module LinearMap Submodule

variable {K M J : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup J] [Module K J] {d k : ℕ} (C : Core K M J d k)

def stack : (Fin k → M) →ₗ[K] (Fin d → J) := LinearMap.pi C.F

abbrev common := ker C.stack

theorem zero_on (i : Fin d) (x : C.common) : C.F i x.val = 0 :=
  congrFun (mem_ker.mp x.property) i

def sumF : (Fin d → Fin k → M) →ₗ[K] J :=
  ∑ i, (C.F i).comp (LinearMap.proj i)

theorem sumF_apply (x : Fin d → Fin k → M) : C.sumF x = ∑ i, C.F i (x i) := by
  simp [sumF, LinearMap.sum_apply]

theorem sumF_row (i : Fin d) (v : Fin k → M) : C.sumF (row (K:=K) i v) = C.F i v := by
  rw [sumF_apply]
  simp [row, LinearMap.single_apply, Pi.single_apply, apply_ite]

theorem sumF_range : LinearMap.range C.sumF = C.images := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [sumF_apply]
    exact Submodule.sum_mem _ (fun i _ =>
      (le_iSup (fun i => LinearMap.range (C.F i)) i) (LinearMap.mem_range_self _ _))
  · apply iSup_le
    rintro i _ ⟨x,rfl⟩
    exact ⟨_,C.sumF_row i x⟩

theorem in_total (x : C.common) (i : Fin d) (j : Fin k) :
    row (K:=K) i (x.val j) ∈ LinearMap.range C.total := by
  refine ⟨_, (C.total_row i (C.G j x.val)).trans ?_⟩
  simpa only [C.zero_on, map_zero, zero_add] using C.split i j x.val

theorem transpose_mem (x : ker C.sumF) (j : Fin k) :
    (fun i => x.val i j) ∈ LinearMap.range C.total := by
  have he : ∑ i, C.F i (x.val i) = 0 := (C.sumF_apply x.val).symm.trans (mem_ker.mp x.property)
  refine ⟨fun i => C.G j (x.val i), ?_⟩
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => C.split i j (x.val i))
  rw [Finset.sum_add_distrib, ← map_sum, he, map_zero, zero_add] at hh
  rw [total_apply, hh]
  funext i
  simp [row, Finset.sum_apply, Pi.single_apply]

variable [FiniteDimensional K J] [FiniteDimensional K M]

omit [FiniteDimensional K M] in
theorem sumF_kernel_le : finrank K (ker C.sumF) ≤ k * finrank K (LinearMap.range C.total) := by
  let f : ker C.sumF →ₗ[K] (Fin k → LinearMap.range C.total) :=
    LinearMap.pi fun j =>
      ((LinearMap.pi fun i => (LinearMap.proj j).comp
        ((LinearMap.proj i).comp (ker C.sumF).subtype))).codRestrict _ (fun x => C.transpose_mem x j)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i j
    exact congrFun (congrArg Subtype.val (congrFun he j)) i
  simpa [finrank_pi_fintype] using finrank_le_finrank_of_injective hi

omit [FiniteDimensional K J] in
/-- On the common kernel, Qᵢ lifts multiplication by the i-th diagonal.
For each nonzero slot j, the relation between Q₀ and Qⱼ allows one copy
of the range of stack ∘ Q₀ to be inserted in the kernel of sumF. -/
theorem movement (C : Core K M J (d+1) k)
    (Q : Fin (d+1) → C.common →ₗ[K] (Fin k → M))
    (crossQ : ∀ i j x, C.F i (Q j x) = C.F j (Q i x)) :
    d * finrank K (LinearMap.range (C.stack.comp (Q 0))) + (d+1) * finrank K C.common ≤
      finrank K (ker C.sumF) := by
  let f := C.stack.comp (Q 0)
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  let T := (Fin d → LinearMap.range f) × (Fin (d+1) → C.common)
  let y (i : Fin d) : T →ₗ[K] C.common :=
    g.comp ((LinearMap.proj i).comp (LinearMap.fst K _ _))
  let V : T →ₗ[K] (Fin (d+1) → Fin k → M) :=
    LinearMap.pi fun i => C.common.subtype.comp
      ((LinearMap.proj i).comp (LinearMap.snd K _ _))
  let R (i : Fin d) : T →ₗ[K] (Fin (d+1) → Fin k → M) :=
    ((row i.succ).comp (Q 0) - (row 0).comp (Q i.succ)).comp (y i)
  let H := V + ∑ i, R i
  have hH (z : T) : H z ∈ ker C.sumF := by
    apply mem_ker.mpr
    rw [show H z = V z + ∑ i, R i z by simp [H, LinearMap.sum_apply], map_add, map_sum]
    have hv : C.sumF (V z) = 0 := by
      rw [sumF_apply]
      exact Finset.sum_eq_zero fun i _ => C.zero_on i (z.2 i)
    rw [hv, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    simp only [R,comp_apply, LinearMap.sub_apply, map_sub, sumF_row, crossQ i.succ 0, sub_self]
  have hi : Function.Injective H := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,v⟩ hx
    have hz : x = 0 := by
      funext j
      have hh := congrArg (fun w => C.stack (w j.succ)) hx
      have he : V (x,v) j.succ = (v j.succ).val := rfl
      simp only [H,LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, he,
        Finset.sum_apply, map_add, mem_ker.mp (v j.succ).property, zero_add,
        Pi.zero_apply, map_zero] at hh
      have hr : ∑ i, R i (x,v) j.succ = Q 0 (g (x j)) := by
        rw [Finset.sum_eq_single j]
        · simp [R,row]; rfl
        · intro i _ hne
          simp [R,row,Ne.symm hne]
        · simp
      rw [hr] at hh
      have hgf : f.rangeRestrict (g (x j)) = x j := DFunLike.congr_fun hg (x j)
      apply Subtype.ext
      exact (congrArg Subtype.val hgf).symm.trans hh
    subst x
    have hy (i) : y i (0,v) = 0 := (map_zero g)
    have hv : V (0,v) = 0 := by simpa [H, LinearMap.sum_apply, R, hy] using hx
    have : v = 0 := funext fun i => Subtype.ext (congrFun hv i)
    rw [this]
    rfl
  have hh := finrank_le_finrank_of_injective
    (show Function.Injective (H.codRestrict _ hH) from fun _ _ he => hi (congrArg Subtype.val he))
  simpa [T,finrank_prod, finrank_pi_fintype,f] using hh

end MMField.Core
