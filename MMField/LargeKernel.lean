module

public import MMField.DefectBounds
public import MMField.Codimension

@[expose] public section

/-! Three output directions and at least two free inner coordinates.
Only fourteen times the excess is lost on taking the common kernel. -/

noncomputable section
namespace MMField.Core
open Module LinearMap Submodule
variable {K M J : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup J]
    [Module K J] [FiniteDimensional K J] [FiniteDimensional K M]
    {d k δ : ℕ} (C : Core K M J d k)

theorem common_bound : d * finrank K C.common ≤ k * finrank K (LinearMap.range C.total) := by
  let f : (Fin d → C.common) →ₗ[K] (Fin k → Fin d → M) :=
    LinearMap.pi fun j => LinearMap.pi fun i => (LinearMap.proj j).comp
      (C.common.subtype.comp (LinearMap.proj i))
  have hm (x) (j) : f x j ∈ LinearMap.range C.total := by
    have hh : f x j = ∑ i, row (K:=K) i ((x i).val j) := by
      funext i
      simp [f,row,Finset.sum_apply,Pi.single_apply]
    rw [hh]
    exact Submodule.sum_mem _ (fun i _ => C.in_total (x i) i j)
  let g : (Fin d → C.common) →ₗ[K] (Fin k → LinearMap.range C.total) :=
    LinearMap.pi fun j => ((LinearMap.proj j).comp f).codRestrict _ (fun x => hm x j)
  have hi : Function.Injective g := by
    intro x y he
    funext i
    apply Subtype.ext
    funext j
    exact congrFun (congrArg Subtype.val (congrFun he j)) i
  simpa [finrank_pi_fintype] using finrank_le_finrank_of_injective hi

theorem three_small (C : Core K M J 3 k) (hk : 2 ≤ k)
    (hδ : finrank K J = finrank K M + δ) :
    finrank K C.images ≤ 24*δ ∧ finrank K (Fin k → M) ≤ finrank K C.common + 14*δ := by
  have ha := (C.three_bounds ⟨0,by omega⟩ hδ).1
  have h₀ := C.sumF.finrank_range_add_finrank_ker
  rw [sumF_range, show finrank K (Fin 3 → Fin k → M) = 3 * finrank K (Fin k → M) by
    simp [finrank_pi_fintype]] at h₀
  have h₁ := C.common_bound
  have h₂ := C.image_cost
  have h₃ := C.total.finrank_range_add_finrank_ker
  rw [show finrank K (Fin 3 → J) = 3 * finrank K J by simp [finrank_pi_fintype]] at h₃
  have h₄ : finrank K (Fin k → M) = k * finrank K M := by simp [finrank_pi_fintype]
  have h₅ : k * finrank K C.images ≤ finrank K C.images + 18*δ + 3*k*δ := by
    have h₆ := Nat.mul_le_mul_left k (show finrank K C.images + finrank K (LinearMap.range C.total)
      ≤ 3 * (finrank K M + δ) by omega)
    rw [Nat.mul_add, Nat.mul_left_comm k 3, Nat.mul_add k,
      Nat.mul_add 3, ← Nat.mul_assoc 3 k δ] at h₆
    omega
  by_cases hh : finrank K C.images ≤ 24*δ
  · exact ⟨hh,by omega⟩
  have h₇ := Nat.mul_le_mul_left (k-2) (Nat.le_of_not_ge hh)
  have h₈ := Nat.sub_add_cancel hk
  generalize k-2 = l at h₇ h₈
  generalize finrank K C.images = r at h₅ h₇ hh
  rw [← h₈] at h₅
  nlinarith only [h₅,h₇,hh,Nat.zero_le (l*δ)]

end MMField.Core
