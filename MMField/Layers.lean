module

public import MMField.Leibniz
public import PartialBlock
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Ordinary homogeneous layers, including partial blocks.
An exponent vector in the combinatorial proof is converted to the finitely
supported exponent used by MvPolynomial. -/

noncomputable section
namespace MMField.Layers
open MvPolynomial Submodule Module PartialBlock
variable {K : Type*} [Field K] {N p q m D : ℕ}

def exponent (w : Fin N → ℕ) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm w

@[simp] theorem exponent_apply (w : Fin N → ℕ) (i : Fin N) : exponent w i = w i := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply w) i

theorem degree_eq (w : Fin N → ℕ) : (exponent w).degree = PartialBlock.degree w := by
  rw [Finsupp.degree_eq_sum]
  simp only [exponent_apply]
  induction N with
  | zero => simp [PartialBlock.degree]
  | succ N ih => rw [Fin.sum_univ_succ, ih, PartialBlock.degree]

theorem exponent_mulX (w : Fin N → ℕ) (i : Fin N) :
    exponent (mulX i w) = exponent w + Finsupp.single i 1 := by
  ext j
  simp [mulX, Finsupp.single_apply, eq_comm]

def mono (K : Type*) [Field K] (w : Fin N → ℕ) : MvPolynomial (Fin N) K :=
  monomial (exponent w) 1

def layer (K : Type*) [Field K] (T : Finset (Fin N → ℕ)) :
    Submodule K (MvPolynomial (Fin N) K) :=
  span K (Set.range fun w : T => mono K w.val)

instance finite_layer (T : Finset (Fin N → ℕ)) : FiniteDimensional K (layer K T) :=
  Module.Finite.iff_fg.mpr (fg_span (Set.finite_range _))

theorem layer_dim (K : Type*) [Field K] (T : Finset (Fin N → ℕ)) :
    finrank K (layer K T) = T.card := by
  have he : Function.Injective (fun w : T => exponent w.val) :=
    Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
  have hi := (basisMonomials (Fin N) K).linearIndependent.comp _ he
  rw [coe_basisMonomials] at hi
  exact (finrank_span_eq_card hi).trans (Fintype.card_coe T)

theorem layer_homogeneous {T : Finset (Fin N → ℕ)}
    (hT : ∀ w ∈ T, PartialBlock.degree w = D) :
    layer K T ≤ homogeneousSubmodule (Fin N) K D := by
  apply span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact isHomogeneous_monomial 1 ((degree_eq w.val).trans (hT w w.property))

theorem layer_mul {T B : Finset (Fin N → ℕ)}
    (h : ∀ w ∈ T, ∀ i, mulX i w ∈ B) (i : Fin N) :
    ∀ P ∈ layer K T, X i * P ∈ layer K B := by
  have hs : layer K T ≤ (layer K B).comap (LinearMap.mulLeft K (X i)) := by
    apply span_le.mpr
    rintro _ ⟨w,rfl⟩
    change X i * mono K w.val ∈ layer K B
    have e : X i * mono K w.val = mono K (mulX i w.val) := by
      unfold mono
      rw [exponent_mulX, monomial_add_single, pow_one, mul_comm]
    rw [e]
    exact subset_span ⟨⟨_,h w w.property i⟩,rfl⟩
  exact fun _ hp => hs hp

theorem rank_of_layers (K : Type*) [Field K] (hN : p*q = N)
    (hk : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K)
    (T B : Finset (Fin N → ℕ)) (ht : ∀ w ∈ T, PartialBlock.degree w = D)
    (hb : ∀ w ∈ B, PartialBlock.degree w = D+1)
    (hmul : ∀ w ∈ T, ∀ i, mulX i w ∈ B) :
    rank K p q T.card ≤ p*T.card + q*B.card := by
  let e : (Fin p × Fin q) ≃ Fin N := Fintype.equivFinOfCardEq (by simpa using hN)
  have hk' : (D : Cardinal) ≤ Cardinal.mk K :=
    (Nat.cast_le.mpr (Nat.le_succ D)).trans hk
  obtain ⟨S⟩ := homogeneous_interpolation _ (layer_dim K T) (layer_homogeneous ht) hk'
  obtain ⟨R⟩ := homogeneous_interpolation _ (layer_dim K B) (layer_homogeneous hb) hk
  exact (interpolation_algorithm e.toEmbedding S R (layer_mul hmul)).rank_le

end MMField.Layers

namespace MMField
open PartialBlock Layers
variable (K : Type*) [Field K] {p q m D h : ℕ}

/-- An entire layer of degree D. The endpoint D + 1 = card K is allowed. -/
theorem rank_full_layer (hsize : p*q = h+1)
    (hk : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K) :
    rank K p q ((D+h).choose h) ≤
      p * (D+h).choose h + q * (D+1+h).choose h := by
  obtain ⟨T, hT, ht⟩ := full_layer h D
  obtain ⟨B, hB, hb⟩ := full_layer h (D+1)
  have hmul : ∀ w ∈ T, ∀ i, mulX i w ∈ B := by
    intro w hw i
    rw [hb, degree_mulX, (ht w).mp hw]
  rw [← hT, ← hB]
  exact rank_of_layers K hsize hk T B (fun w => (ht w).mp) (fun w => (hb w).mp) hmul

/-- A partial layer costs at most one full boundary, independently of m. -/
theorem rank_partial_layer (hsize : p*q = h+1) (hh : 1 ≤ h)
    (hk : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K) (hm : m ≤ (D+h).choose h) :
    rank K p q m ≤ (p+q)*m + q*(D+h).choose (h-1) := by
  obtain ⟨T, ht, hc, hB⟩ := monomial_count h D m hh hm
  have hb : ∀ w ∈ shadow T, PartialBlock.degree w = D+1 := by
    intro w hw
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rw [degree_mulX, ht v hv]
  have hmul : ∀ w ∈ T, ∀ i, mulX i w ∈ shadow T := by
    intro w hw i
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have he := rank_of_layers K hsize hk T (shadow T) ht hb hmul
  rw [hc] at he
  apply he.trans
  rw [Nat.add_mul, Nat.add_assoc, ← Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left q hB) _

end MMField
