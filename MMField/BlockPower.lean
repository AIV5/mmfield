module

public import MMField.Frobenius
public import MMField.Deletion

@[expose] public section

/-! Block version of the Frobenius test. Packing p copies into k copies
of the expanded space avoids any rounding of the expansion factor p/k. -/

noncomputable section
namespace MMField
open Module Submodule
variable {K L : Type*} [Field K] [Field L] {p q k m r s : ℕ}

namespace BlockPower

theorem growth (W : Vec L r →ₗ[L] Mat L p m)
    (a : Fin k → Fin p → Vec L r) (b : Mat L k m →ₗ[L] Vec L r)
    (hs : Function.Surjective W) (hb : Function.Injective b)
    (hk : 0 < k) (hm : 0 < m)
    (vanish : ∀ j i z, W (a j i * b z) = 0)
    (expand : ∀ z : Fin p → Mat L k m,
      (∀ j, W (∑ i, a j i ^ s * b (z i)) = 0) → ∀ i, z i = 0) :
    ∃ d : ℕ, r = p*m + d ∧ p*(k*m)^s ≤ k*d^s := by
  let A := span L (Set.range (Function.uncurry a))
  let U := LinearMap.range b
  have hU : finrank L U = k*m := by
    unfold U
    rw [LinearMap.finrank_range_of_inj hb]
    simp [Mat, finrank_matrix]
  have hi : A*U ≤ LinearMap.ker W := by
    apply Submodule.mul_le.mpr
    rintro d hd y ⟨z,rfl⟩
    have hc : A ≤ LinearMap.ker (W.comp (LinearMap.mulRight L (b z))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j,i⟩,rfl⟩
      exact LinearMap.mem_ker.mpr (vanish j i z)
    exact hc hd
  obtain ⟨V,hV,hv,h⟩ := Growth.petridis A U (by rw [hU]; exact Nat.mul_pos hk hm)
  have he (j) (x : Fin p → V) : pack (a j) s V x ∈ A^s * V := by
    change (∑ i, a j i ^ s * (x i : Vec L r)) ∈ A^s * V
    apply Submodule.sum_mem
    intro i _
    have ha : a j i ∈ A := subset_span ⟨(j,i),rfl⟩
    exact mul_mem_mul (A.pow_mem_pow ha s) (x i).property
  let P : (Fin p → V) →ₗ[L] (Fin k → ↥(A^s * V)) :=
    LinearMap.pi fun j => (pack (a j) s V).codRestrict _ (he j)
  have hP : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    choose z hz using (show ∀ i, ∃ z, b z = (x i : Vec L r) from
      fun i => hV (x i).property)
    have hy (j) : W (∑ i, a j i ^ s * b (z i)) = 0 := by
      simp_rw [hz]
      have h' : pack (a j) s V x = 0 :=
        congrArg Subtype.val (congrFun hx j)
      exact (congrArg W h').trans (map_zero W)
    funext i
    apply Subtype.ext
    rw [← hz, expand z hy i, map_zero]
    rfl
  have hh : p * finrank L V ≤ k * finrank L (A^s * V) := by
    simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hP
  have h₁ := Nat.mul_le_mul_right ((finrank L U)^s) hh
  rw [Nat.mul_right_comm p, Nat.mul_assoc k] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_left k (h s))
  rw [← Nat.mul_assoc k] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ hv
  rw [hU] at h₃
  have hd := W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hd
  simp only [Mat, Vec, finrank_matrix, finrank_pi, Fintype.card_fin, finrank_self, mul_one] at hd
  exact ⟨finrank L (LinearMap.ker W), hd.symm,
    h₃.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (finrank_mono hi) _))⟩

def test (t : L) (j : Fin k) (i : Fin p) : Mat L p (k+k) :=
  Matrix.single i (Fin.castAdd k j) 1 + t • Matrix.single i (Fin.natAdd k j) 1

def input (t : L) : Mat L k m →ₗ[L] Mat L (k+k) m :=
  (-t) • Deletion.topRows k + Deletion.botRows k

theorem input_injective (t : L) :
    Function.Injective (input (k := k) (m := m) t) := by
  intro x y he
  ext i l
  simpa [-Fin.natAdd_eq_addNat, input, Deletion.topRows, Deletion.botRows] using
    congrArg (fun M => M (Fin.natAdd k i) l) he

theorem test_input (s t : L) (j : Fin k) (i : Fin p) (z : Mat L k m) (u l) :
    (test s j i * input t z) u l = if i = u then (s-t) * z j l else 0 := by
  by_cases h : i = u
  · subst u
    simp [test, Matrix.add_mul, -Fin.natAdd_eq_addNat, input, Deletion.topRows, Deletion.botRows,
      sub_eq_add_neg, add_mul, add_comm]
  · simp [Matrix.mul_apply, test, h]

theorem orbit_scalar [Fintype K] [Algebra K L] (U : Mat K p (k+k)) (t : L) (j i) :
    (form (U.map (algebraMap K L)) (test t j i)) ^ Fintype.card K =
      form (U.map (algebraMap K L)) (test (t ^ Fintype.card K) j i) := by
  let f := FiniteField.frobeniusAlgHom K L
  change f _ = form _ _
  simp only [test, map_add, map_smul, form_single, Matrix.map_apply, smul_eq_mul, mul_one]
  rw [map_mul, AlgHom.commutes, AlgHom.commutes]
  rfl

theorem lower (S : Scheme L p (k+k) m r) (hp : 0 < p) (hk : 0 < k) (hm : 0 < m)
    (t u : L) (hne : u ≠ t)
    (orbit : ∀ (j : Fin k) i, (S.α (test t j i))^s = S.α (test u j i)) :
    ∃ d : ℕ, r = p*m + d ∧ p*(k*m)^s ≤ k*d^s := by
  refine growth S.W (fun j i => S.α (test t j i)) (S.β.comp (input t))
    (S.W_surjective (by omega)) ((S.β_injective hp).comp (input_injective t)) hk hm ?_ ?_
  · intro j i z
    rw [LinearMap.comp_apply, S.eval]
    ext a b
    simp [test_input]
  · intro z hz i
    ext j l
    have h := congrArg (fun M => M i l) (hz j)
    simp only [map_sum, LinearMap.comp_apply, orbit, S.eval, Matrix.sum_apply, test_input,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

end BlockPower

theorem rank_block_power (K : Type*) [Field K] [Fintype K]
    (hp : 0 < p) (hk : 0 < k) (hm : 0 < m) :
    ∃ d : ℕ, rank K p (k+k) m = p*m + d ∧ p*(k*m)^Fintype.card K ≤ k*d^Fintype.card K := by
  let E := AlgebraicClosure K
  let f := algebraMap K E
  obtain ⟨U,V,W,hw⟩ := (optimal K p (k+k) m).coefficients
  let U' := fun i => (U i).map f
  let V' := fun i => (V i).map f
  let W' := fun i => (W i).map f
  have he : Equations U' V' W' := by
    intro i j l a u v
    simpa [U', V', W', map_sum, map_mul, apply_ite f] using congrArg f (hw i j l a u v)
  let S : Scheme E p (k+k) m (rank K p (k+k) m) :=
    ⟨LinearMap.pi (fun i => form (U' i)), LinearMap.pi (fun i => form (V' i)),
      decode W', fun A B => (he.eval A B).symm⟩
  obtain ⟨t, ht⟩ := Pencil.exists_moved E (Fintype.one_lt_card (α := K))
  refine BlockPower.lower S hp hk hm t _ ht ?_
  intro j i
  funext a
  exact BlockPower.orbit_scalar (U a) t j i

end MMField
