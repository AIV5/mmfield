module

public import MMField.Growth
public import MMField.Diagonal
public import GapArithmetic

@[expose] public section

/-!
A dimension criterion for the lower bound. If a family of diagonal
operators sends the input space into the kernel at the first step, but
separates p copies at the s-th step, then the kernel is large.
-/

noncomputable section
namespace MMField

open Module Submodule
variable {L : Type*} [Field L] {r p m s : ℕ}

def pack (a : Fin p → Vec L r) (s : ℕ) (V : Submodule L (Vec L r)) :
    (Fin p → V) →ₗ[L] Vec L r where
  toFun x := ∑ i, (a i)^s * (x i : Vec L r)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

theorem pack_bound (a : Fin p → Vec L r) (s : ℕ) (V : Submodule L (Vec L r))
    (inj : Function.Injective (pack a s V)) :
    p * finrank L V ≤ finrank L ((span L (Set.range a))^s * V) := by
  let A := span L (Set.range a)
  have he : LinearMap.range (pack a s V) ≤ A^s * V := by
    rintro _ ⟨x, rfl⟩
    change (∑ i, a i ^ s * (x i : Vec L r)) ∈ A^s * V
    exact Submodule.sum_mem _ (fun i _ =>
      mul_mem_mul (A.pow_mem_pow (subset_span (Set.mem_range_self i)) s) (x i).property)
  have h := finrank_mono he
  rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi_fintype] at h
  simpa using h

/-- The diagonal powers are distinguished by a linear decoder.
The map b parametrizes the subspace on which the first step vanishes. -/
theorem power_lower_of_diagonals (W : Vec L r →ₗ[L] Mat L p m)
    (a : Fin p → Vec L r) (b : Vec L m →ₗ[L] Vec L r)
    (hs : Function.Surjective W) (hb : Function.Injective b) (hm : 0 < m)
    (vanish : ∀ i z, W (a i * b z) = 0)
    (expand : ∀ z : Fin p → Vec L m, W (∑ i, a i ^ s * b (z i)) = 0 → ∀ i, z i = 0) :
    PowerLower s p m r := by
  let A := span L (Set.range a)
  let U := LinearMap.range b
  have hU : finrank L U = m := by
    unfold U
    rw [LinearMap.finrank_range_of_inj hb]
    simp [Vec]
  have hi : A*U ≤ LinearMap.ker W := by
    apply Submodule.mul_le.mpr
    rintro d hd y ⟨z,rfl⟩
    have hc : A ≤ LinearMap.ker (W.comp (LinearMap.mulRight L (b z))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (vanish i z)
    exact hc hd
  have hh : ∀ V ≤ U, 0 < finrank L V → p * finrank L V ≤ finrank L (A^s * V) := by
    intro V hV _
    apply pack_bound
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hex : ∀ i, ∃ z, b z = (x i : Vec L r) := fun i => hV (x i).property
    choose z hz using hex
    have hy : W (∑ i, a i ^ s * b (z i)) = 0 := by
      simp_rw [hz]
      exact (congrArg W hx).trans (map_zero W)
    funext i
    apply Subtype.ext
    rw [← hz, expand z hy i, map_zero]
    rfl
  have hp := Growth.power_lower A U (by rwa [hU]) s p hh
  rw [hU] at hp
  have hd := W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hd
  simp only [Mat, Vec, finrank_matrix, finrank_pi, Fintype.card_fin, finrank_self, mul_one] at hd
  exact ⟨finrank L (LinearMap.ker W), hd.symm,
    hp.trans (Nat.pow_le_pow_left (finrank_mono hi) _)⟩

end MMField
