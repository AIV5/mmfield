module

public import MMField.Layers
public import Mathlib.FieldTheory.Finite.Polynomial

@[expose] public section

/-!
Two-degree interpolation over finite fields. Evaluation identifies a pure
Qth power with the corresponding variable. It is not a ring homomorphism
on the truncated ring. We interpolate both possible degrees and read the
coefficients of the higher one.
-/

noncomputable section
namespace MMField.Cut
open Layers PartialBlock MvPolynomial
open scoped Classical

variable {h d Q : ℕ}

def layerSet (Q h d : ℕ) : Finset (Fin (h+1) → ℕ) :=
  (full_layer h d).choose.filter fun w => ∀ i, w i < Q

theorem mem_layer {w : Fin (h+1) → ℕ} :
    w ∈ layerSet Q h d ↔ PartialBlock.degree w = d ∧ ∀ i, w i < Q := by
  rw [layerSet, Finset.mem_filter, (full_layer h d).choose_spec.2]

theorem layer_bound (Q h d : ℕ) : (layerSet Q h d).card ≤ (d+h).choose h := by
  rw [← (full_layer h d).choose_spec.1]
  exact Finset.card_filter_le _ _

theorem layer_zero (hq : 0 < Q) (h : ℕ) : (layerSet Q h 0).card = 1 := by
  have he : layerSet Q h 0 = {fun _ => 0} := by
    ext w
    rw [mem_layer, PartialBlock.degree_zero, Finset.mem_singleton]
    exact ⟨And.left, fun he => ⟨he, by rw [he]; exact fun _ => hq⟩⟩
  rw [he, Finset.card_singleton]

def extra (Q h d : ℕ) : Finset (Fin (h+1) → ℕ) :=
  if Q ≤ d+1 then layerSet Q h (d+1-Q) else ∅

def window (Q h d : ℕ) := layerSet Q h d ∪ extra Q h d

theorem mem_window {w : Fin (h+1) → ℕ} (hw : w ∈ window Q h d) :
    ∀ i, w i < Q := by
  rcases Finset.mem_union.mp hw with ha | hb
  · exact (mem_layer.mp ha).2
  · unfold extra at hb
    split at hb
    · exact (mem_layer.mp hb).2
    · simp at hb

variable (K : Type) [Field K] [Fintype K]

theorem window_interpolation (h d : ℕ) :
    Nonempty (Interpolation (layer K (window (Fintype.card K) h d))
      (window (Fintype.card K) h d).card) := by
  have he : layer K (window (Fintype.card K) h d) ≤
      restrictDegree (Fin (h+1)) K (Fintype.card K - 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change mono K w.val ∈ restrictDegree (Fin (h+1)) K (Fintype.card K - 1)
    rw [mem_restrictDegree]
    intro s hs i
    have hs' := MvPolynomial.mem_support_iff.mp hs
    have hw : exponent w.val = s := by
      by_contra hn
      simp [mono, coeff_monomial, hn] at hs'
    rw [← hw, exponent_apply]
    exact Nat.le_sub_one_of_lt (mem_window w.property i)
  apply interpolate _ (layer_dim K _)
  exact fun P hp hz => MvPolynomial.eq_zero_of_eval_eq_zero _ K P hz (he hp)

/-- A monomial with a single overflow has the same evaluations as a
lower-degree monomial. -/
theorem reduce_top (a : Fin (h+1)) {w : Fin (h+1) → ℕ}
    (hw : PartialBlock.degree w = d) (ha : w a = Fintype.card K)
    (hb : ∀ i, i ≠ a → w i < Fintype.card K) :
    ∃ v ∈ extra (Fintype.card K) h d, PartialBlock.degree v ≠ d ∧
      ∀ x, eval x (mono K w) = eval x (mono K v) := by
  let z := fun i => if i = a then 0 else w i
  have ez : exponent w = exponent z + Finsupp.single a (Fintype.card K) := by
    ext i
    by_cases hi : i = a
    · simp [hi, z, ha]
    · simp [hi, z]
  have ed : d = PartialBlock.degree z + Fintype.card K := by
    rw [← hw, ← degree_eq, ez, map_add, Finsupp.degree_single, degree_eq]
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  refine ⟨mulX a z, ?_, ?_, ?_⟩
  · rw [extra, ite_eq_left (by omega), mem_layer, degree_mulX]
    refine ⟨by omega, ?_⟩
    intro i
    by_cases hi : i = a
    · simpa [hi, mulX, z] using hq
    · simpa [hi, mulX, z] using hb i hi
  · rw [degree_mulX]
    omega
  · intro x
    unfold mono
    rw [ez, exponent_mulX, monomial_add_single, monomial_add_single, map_mul, map_mul,
      map_pow, FiniteField.pow_card, pow_one]

variable {K}

/-- The selected coefficient of any monomial with at most one overflow
can be read from its evaluations. -/
theorem read_top {n : ℕ}
    (T : Interpolation (layer K (window (Fintype.card K) h d)) n)
    (a : Fin (h+1)) {w v : Fin (h+1) → ℕ}
    (hw : PartialBlock.degree w = d)
    (ha : w a ≤ Fintype.card K) (hb : ∀ i, i ≠ a → w i < Fintype.card K)
    (hv : v ∈ layerSet (Fintype.card K) h d) :
    (∑ i, eval (T.pt i) (mono K w) * (T.pol i).coeff (exponent v)) =
      (mono K w).coeff (exponent v) := by
  have he (z) (hz : z ∈ window (Fintype.card K) h d) :
      (∑ i, eval (T.pt i) (mono K z) * (T.pol i).coeff (exponent v)) =
        (mono K z).coeff (exponent v) := by
    have hm : mono K z ∈ layer K (window (Fintype.card K) h d) :=
      Submodule.subset_span ⟨⟨z,hz⟩,rfl⟩
    have ht := congrArg (fun P : MvPolynomial (Fin (h+1)) K => P.coeff (exponent v)) (T.expand _ hm)
    simpa only [coeff_sum, coeff_smul, smul_eq_mul] using ht.symm
  rcases ha.eq_or_lt with heq | hlt
  · obtain ⟨z,hz,hd,hval⟩ := reduce_top K a hw heq hb
    have hv' := mem_layer.mp hv
    have hwv : exponent w ≠ exponent v := by
      intro hh
      have := congrArg (fun x : Fin (h+1) →₀ ℕ => x a) hh
      simp only [exponent_apply] at this
      exact (hv'.2 a).ne (this.symm.trans heq)
    have hzv : exponent z ≠ exponent v := by
      intro hh
      exact hd ((degree_eq z).symm.trans (by rw [hh, degree_eq, hv'.1]))
    simp_rw [hval]
    rw [he z (Finset.mem_union_right _ hz)]
    simp [mono, coeff_monomial, hwv, hzv]
  · apply he
    exact Finset.mem_union_left _ (mem_layer.mpr ⟨hw,fun i =>
      if hi : i = a then hi.symm ▸ hlt else hb i hi⟩)

end MMField.Cut
