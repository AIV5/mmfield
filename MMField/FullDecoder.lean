module

public import MMField.PencilGrowth

@[expose] public section

/-! Dimension of the span of W Dᵢ on the decoder kernel, keeping
the zeroth output row. Every two-slot relation still vanishes. -/

noncomputable section
namespace MMField
open LinearMap Module Submodule

namespace Core
variable {K M J : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup J]
    [Module K J] [FiniteDimensional K J] (C : Core K M J 3 1)

/-- The three-row relation count uses only the listed relations. -/
theorem alt_cost (S : Submodule K (Fin 3 → J))
    (h : ∀ i j x, (C.rel i j x).val ∈ S) :
    finrank K C.images ≤ finrank K S := by
  let f (i : Fin 3) := (LinearMap.proj i).comp S.subtype
  have he {i j : Fin 3} (hij : i ≠ j) : C.I j ≤ LinearMap.range (f i) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,h i j x⟩,C.take_rel hij x⟩
  have ha (i j l : Fin 3) (a : i ≠ j) (b : i ≠ l) (c : j ≠ l)
      (hh : finrank K (C.I i) ≤ finrank K (C.I j)) : finrank K C.images ≤ finrank K S := by
    let T := (f l).domRestrict (ker (f i))
    have ht : C.I j ≤ LinearMap.range T := by
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨⟨_,h l j x⟩,mem_ker.mpr (C.take_other b a x)⟩,C.take_rel (Ne.symm c) x⟩
    have hi := (finrank_mono ht).trans T.finrank_range_le
    have hj := finrank_mono (sup_le (he a) (he b))
    have hk := (f i).finrank_range_add_finrank_ker
    have hu := (C.I j ⊔ C.I l : Submodule K J).finrank_sup_add_finrank_inf_eq (C.I i)
    rw [C.triple j l i c (Ne.symm a) (Ne.symm b)] at hu
    omega
  rcases le_total (finrank K (C.I 0)) (finrank K (C.I 1)) with ht|ht
  · exact ha 0 1 2 (by decide) (by decide) (by decide) ht
  · exact ha 1 0 2 (by decide) (by decide) (by decide) ht
end Core

namespace Pencil
variable {K : Type*} [Field K] {r m δ : ℕ} (C : Pencil K 3 m r)

abbrev Out (K : Type*) (m : ℕ) := Fin 4 → Vec K m
abbrev N := C.normal.core.common

def fullB (i : Fin 3) : C.normal.J →ₗ[K] Out K m :=
  (LinearMap.range C.normal.xMap).liftQ
    ((C.W.comp (LinearMap.mulLeft K (C.D i))).domRestrict (ker C.normal.W))
    (by rintro _ ⟨x,rfl⟩; exact mem_ker.mpr (C.dx i (x 0)))

def full := ∑ i, (C.fullB i).comp (LinearMap.proj i)

theorem full_row (i) (v) : C.full (row (K:=K) i v) = C.fullB i v := by
  simp [full,LinearMap.sum_apply,row,LinearMap.single_apply,Pi.single_apply,apply_ite]

theorem full_mem (i) {z} (hz : C.W z = 0) : C.W (C.D i*z) ∈ LinearMap.range C.full := by
  let w : ker C.normal.W := ⟨z,mem_ker.mpr (congrArg Matrix.of hz)⟩
  exact ⟨_,C.full_row i ((LinearMap.range C.normal.xMap).mkQ w)⟩

theorem full_bound (hδ : r = 6*m+δ) :
    finrank K (LinearMap.range C.full) ≤ 3*finrank K C.N + 21*δ := by
  have he : finrank K C.normal.core.images ≤ finrank K (ker C.full) := by
    apply C.normal.core.alt_cost
    intro i j x
    apply mem_ker.mpr
    change C.full (row (K:=K) i (C.normal.core.F j x) - row (K:=K) j (C.normal.core.F i x)) = _
    rw [map_sub,full_row,full_row,sub_eq_zero]
    change C.W (C.D i*(C.D j*C.X (x 0))) = C.W (C.D j*(C.D i*C.X (x 0)))
    rw [mul_left_comm]
  have hh := C.full.finrank_range_add_finrank_ker
  have ht := C.normal.core.sumF.finrank_range_add_finrank_ker
  rw [Core.sumF_range] at ht
  have hd := C.jdim hδ
  have hb := (C.normal.core.three_bounds 0 hd).1
  have h₀ : finrank K (Fin 3 → C.normal.J) = 3*(m+δ) := by
    have hm (V : Type _) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
        finrank K (Fin 3 → V) = 3*finrank K V := by simp [finrank_pi_fintype]
    rw [hm C.normal.J,hd,show finrank K (Vec K m) = m by simp [Vec]]
  have h₁ : finrank K (Fin 3 → Fin 1 → Vec K m) = 3*m := by simp [finrank_pi_fintype,Vec]
  rw [h₀] at hh
  rw [h₁] at ht
  unfold N
  omega

end Pencil
end MMField
