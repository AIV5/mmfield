module

public import MMField.Truncated

@[expose] public section

/-! The two-layer interpolation algorithm over a finite field, with an
explicit product count at each admissible layer. -/

noncomputable section
namespace MMField.Cut

open Layers PartialBlock MvPolynomial
variable {K : Type} [Field K] [Fintype K] {h d n : ℕ}

theorem read_mul
    (T : Interpolation (layer K (window (Fintype.card K) h (d+1))) n)
    (a : Fin (h+1)) {w v : Fin (h+1) → ℕ}
    (hw : w ∈ layerSet (Fintype.card K) h d)
    (hv : v ∈ layerSet (Fintype.card K) h (d+1)) :
    (∑ i, T.pt i a * eval (T.pt i) (mono K w) * (T.pol i).coeff (exponent v)) =
      (X a * mono K w).coeff (exponent v) := by
  obtain ⟨hd,hb⟩ := mem_layer.mp hw
  have he : mono K (mulX a w) = X a * mono K w := by
    unfold mono
    rw [exponent_mulX, monomial_add_single, pow_one, mul_comm]
  have hr := read_top T a (w := mulX a w) (by rw [degree_mulX,hd])
    (by simpa [mulX] using hb a) (fun i hi => by simpa [mulX,hi] using hb i) hv
  simpa only [he, map_mul, eval_X] using hr

theorem read_jet
    (T : Interpolation (layer K (window (Fintype.card K) h (d+1))) n)
    (a b : Fin (h+1)) {w v : Fin (h+1) → ℕ}
    (hw : w ∈ layerSet (Fintype.card K) h d)
    (hv : v ∈ layerSet (Fintype.card K) h d) :
    (∑ i, T.pt i a * eval (T.pt i) (mono K w) *
      (pderiv b (T.pol i)).coeff (exponent v)) =
      (pderiv b (X a * mono K w)).coeff (exponent v) := by
  simp only [coeff_pderiv, exponent_apply, ← mul_assoc, ← Finset.sum_mul]
  by_cases hb : v b + 1 < Fintype.card K
  · have hl : mulX b v ∈ layerSet (Fintype.card K) h (d+1) := by
      obtain ⟨hd,hf⟩ := mem_layer.mp hv
      rw [mem_layer, degree_mulX, hd]
      refine ⟨rfl, ?_⟩
      intro i
      by_cases hi : i = b
      · simpa [hi,mulX] using hb
      · simpa [hi,mulX] using hf i
    rw [← exponent_mulX, read_mul T a hw hl]
  · have he : v b + 1 = Fintype.card K := by
      have := (mem_layer.mp hv).2 b
      omega
    rw [← Nat.cast_add_one, he, FiniteField.cast_card_eq_zero, mul_zero, mul_zero]

theorem read_derivative
    (T : Interpolation (layer K (window (Fintype.card K) h d)) n)
    (a b : Fin (h+1)) {w v : Fin (h+1) → ℕ}
    (hw : w ∈ layerSet (Fintype.card K) h d)
    (hv : v ∈ layerSet (Fintype.card K) h d) :
    (∑ i, T.pt i a * eval (T.pt i) (pderiv b (mono K w)) *
      (T.pol i).coeff (exponent v)) =
      (X a * pderiv b (mono K w)).coeff (exponent v) := by
  by_cases hb : w b = 0
  · simp [mono, pderiv_monomial, hb]
  let z := fun i => w i - if i = b then 1 else 0
  have ez : exponent z = exponent w - Finsupp.single b 1 := by
    ext i
    simp [Finsupp.tsub_apply, Finsupp.single_apply, z, eq_comm]
  have em : mulX b z = w := by
    funext i
    by_cases hi : i = b
    · simp [mulX,z,hi]; omega
    · simp [mulX,z,hi]
  have ed : d = PartialBlock.degree z + 1 := by
    rw [← degree_mulX (i := b), em, (mem_layer.mp hw).1]
  have hz : z ∈ layerSet (Fintype.card K) h (PartialBlock.degree z) := by
    exact mem_layer.mpr ⟨rfl, fun i => (Nat.sub_le _ _).trans_lt ((mem_layer.mp hw).2 i)⟩
  have hd : pderiv b (mono K w) = C (w b : K) * mono K z := by
    unfold mono
    rw [pderiv_monomial, ez, exponent_apply, one_mul, C_mul_monomial, mul_one]
  rw [hd]
  subst d
  rw [mul_left_comm (X a), coeff_C_mul, ← read_mul T a hz hv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, eval_C]
  ac_rfl

/-- For the higher sampled degree take the derivative after reconstruction.
For the lower one take it before sampling. The product rule leaves only
the required coefficient of the output. -/
theorem rank_window (K : Type) [Field K] [Fintype K] {p q : ℕ}
    (hsize : p*q = h+1) (d : ℕ) :
    rank K p q (layerSet (Fintype.card K) h d).card ≤
      p * (window (Fintype.card K) h d).card + q * (window (Fintype.card K) h (d+1)).card := by
  classical
  let Z := layerSet (Fintype.card K) h d
  let e : (Fin p × Fin q) ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by simpa using hsize)
  let f : Fin Z.card ≃ Z := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let w := fun l => (f l).val
  have hw (l) : w l ∈ layerSet (Fintype.card K) h d := (f l).property
  have hi : Function.Injective (fun i => exponent (w i)) :=
    Finsupp.equivFunOnFinite.symm.injective.comp (Subtype.val_injective.comp f.injective)
  obtain ⟨S⟩ := window_interpolation K h d
  obtain ⟨T⟩ := window_interpolation K h (d+1)
  apply HasFormula.rank_le
  refine assemble (fun s => Matrix.of fun i j => T.pt s (e (i,j)))
    (fun s l => eval (T.pt s) (mono K (w l)))
    (fun s u k v => (pderiv (e (u,k)) (T.pol s)).coeff (exponent (w v)))
    (fun t => Matrix.of fun i j => S.pt t (e (i,j)))
    (fun t u k l => eval (S.pt t) (pderiv (e (u,k)) (mono K (w l))))
    (fun t v => (S.pol t).coeff (exponent (w v))) ?_
  intro i j k l u v
  simp only [Matrix.of_apply]
  rw [read_jet T _ _ (hw l) (hw v), read_derivative S _ _ (hw l) (hw v),
    pderiv_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_sub_cancel_right, pderiv_X, Pi.single_apply]
  have hwv : exponent (w l) = exponent (w v) ↔ l = v := hi.eq_iff
  by_cases a : i = u <;> by_cases b : j = k <;> simp [a, b, mono, coeff_monomial, hwv]

theorem rank_two_layers (K : Type) [Field K] [Fintype K] {p q : ℕ}
    (hsize : p*q = h+1) (d : ℕ) :
    rank K p q (layerSet (Fintype.card K) h d).card ≤
      p * ((layerSet (Fintype.card K) h d).card + (extra (Fintype.card K) h d).card) +
      q * ((layerSet (Fintype.card K) h (d+1)).card + (extra (Fintype.card K) h (d+1)).card) :=
  (rank_window K hsize d).trans (Nat.add_le_add
    (Nat.mul_le_mul_left p (Finset.card_union_le _ _))
    (Nat.mul_le_mul_left q (Finset.card_union_le _ _)))

end MMField.Cut
