module

public import MMField

/-!
# Proofs of the claims in Challenge

The two definitions are repeated verbatim. Private lemmas connect the infima
to the minimum and subadditive limit used by the library.
-/

@[expose] public noncomputable section

namespace MMFieldClaims
open Filter
open scoped Topology
universe u v

/-- Exact bilinear rank of multiplying a p by q matrix and a q by m matrix.
Each term uses one linear form on each input and a fixed output matrix, all
over K. The infimum in the natural numbers is attained, as proved below. -/
def R (K : Type*) [Field K] (p q m : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ (a : Fin r → (Matrix (Fin p) (Fin q) K →ₗ[K] K))
    (b : Fin r → (Matrix (Fin q) (Fin m) K →ₗ[K] K))
    (C : Fin r → Matrix (Fin p) (Fin m) K),
    ∀ A B, A * B = ∑ i, (a i A * b i B) • C i}

/-- Infimum of the rank per column over positive widths, also its limit. -/
def slope (K : Type*) [Field K] (p q : ℕ) : ℝ :=
  sInf ((fun m : ℕ => (R K p q m : ℝ) / m) '' Set.Ici 1)

private theorem rank_eq (K : Type*) [Field K] (p q m : ℕ) :
    R K p q m = MMField.rank K p q m := by
  change sInf {r : ℕ | MMField.HasFormula K p q m r} = _
  have hs : {r : ℕ | MMField.HasFormula K p q m r} = Set.Ici (MMField.rank K p q m) :=
    Set.ext fun _ => MMField.hasFormula_iff
  rw [hs, csInf_Ici]

private theorem slope_eq (K : Type*) [Field K] (p q : ℕ) :
    slope K p q = MMField.slope K p q := by
  simp only [slope, rank_eq, MMField.slope_eq_sInf]

/-- The defining set is nonempty and its least element is the stated rank. -/
theorem attained (K : Type*) [Field K] (p q m : ℕ) :
    IsLeast {r : ℕ | ∃ (a : Fin r → (Matrix (Fin p) (Fin q) K →ₗ[K] K))
      (b : Fin r → (Matrix (Fin q) (Fin m) K →ₗ[K] K))
      (C : Fin r → Matrix (Fin p) (Fin m) K),
      ∀ A B, A * B = ∑ i, (a i A * b i B) • C i} (R K p q m) := by
  rw [rank_eq]
  exact ⟨MMField.optimal K p q m, fun _ h => MMField.HasFormula.rank_le h⟩

/-- The limit as the width tends to infinity exists for every field. -/
theorem limit (K : Type*) [Field K] (p q : ℕ) :
    Tendsto (fun m : ℕ => (R K p q m : ℝ) / m) atTop (𝓝 (slope K p q)) := by
  simp only [rank_eq, slope_eq]
  exact MMField.tendsto_ratio K p q

/-- A strict inequality at a single width between fields of characteristic two. -/
theorem same_characteristic_example :
    R (GaloisField 2 6) 6 2 (Nat.choose 60 11) < R (ZMod 2) 6 2 (Nat.choose 60 11) := by
  simp only [rank_eq]
  exact MMField.same_characteristic_example

/-- One pair of positive dimensions separates K from every nonisomorphic L.
The difference is formed in the integers, and the prescribed gap is arbitrary. -/
theorem separates (K : Type u) [Field K] [Finite K] (C : ℕ) :
    ∃ p m : ℕ, 0 < p ∧ 0 < m ∧
      ∀ (L : Type v) [Field L], ¬ Nonempty (K ≃+* L) →
        (C : ℤ) < |(R K p 2 m : ℤ) - (R L p 2 m : ℤ)| := by
  obtain ⟨p, m, hp, hm, hall⟩ := MMField.separates.{u,v} K C
  refine ⟨p, m, hp, hm, ?_⟩
  intro L hL h
  rw [rank_eq, rank_eq]
  rcases hall L h with h₁ | h₂
  · exact lt_of_lt_of_le (by omega) (le_abs_self _)
  · exact lt_of_lt_of_le (by omega) (neg_le_abs _)

/-- Explicit threshold and direction of the gap when L is larger than finite K. -/
theorem signed_gap (K : Type u) (L : Type v) [Field K] [Field L] [Finite K]
    (hL : Infinite L ∨ Nat.card K < Nat.card L) {p m : ℕ}
    (hp : 4 ^ (Nat.card K * (Nat.card K + 1)) ≤ p) (hm : 16 ^ p ≤ m) :
    R L p 2 m + 9 * m ≤ R K p 2 m := by
  rw [rank_eq, rank_eq]
  refine MMField.signed_gap K L ?_ hp hm
  rcases hL with h | h
  · exact Or.inl Nat.card_eq_zero_of_infinite
  · exact Or.inr h

/-- The logarithmic growth of the excess slope recovers the finite field order. -/
theorem recover_order (K : Type*) [Field K] [Finite K] :
    Tendsto (fun p : ℕ => Real.log (slope K p 2 - p) / Real.log p)
      atTop (𝓝 (1 / (Nat.card K : ℝ))) := by
  simp only [slope_eq]
  exact MMField.recover_from_slope K

/-- Eventual agreement of the slopes characterizes isomorphism or joint infinitude. -/
theorem classification (K : Type u) (L : Type v) [Field K] [Field L] :
    (∀ᶠ p : ℕ in atTop, slope K p 2 = slope L p 2) ↔
      Nonempty (K ≃+* L) ∨ (Infinite K ∧ Infinite L) := by
  simp only [slope_eq]
  exact MMField.classification_eventually K L

/-- All slopes agree between infinite fields of the same characteristic,
including the exceptional pair (2,3) and its transpose. -/
theorem same_characteristic (K : Type u) (L : Type v) [Field K] [Field L]
    [Infinite K] [Infinite L] (hc : ringChar K = ringChar L) (p q : ℕ) :
    slope K p q = slope L p q := by
  rw [slope_eq, slope_eq]
  exact MMField.slope_same_char K L hc p q

/-- Across characteristics the slopes still agree for every positive pair
other than (2,3) and (3,2). -/
theorem infinite_profile (K : Type u) (L : Type v) [Field K] [Field L]
    [Infinite K] [Infinite L] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h23 : (p,q) ≠ (2,3)) (h32 : (p,q) ≠ (3,2)) :
    slope K p q = slope L p q := by
  rw [slope_eq, slope_eq]
  simp only [Ne, Prod.mk.injEq] at h23 h32
  exact MMField.infinite_profile K L hp hq (by omega)

/-- The infinite-field slope in the range of the two-sided estimate. -/
theorem infinite_slope (K : Type*) [Field K] [Infinite K] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) :
    slope K p q = (p : ℝ) + q := by
  rw [slope_eq]
  exact MMField.slope_infinite K hp hq hs

/-- For fixed p and q the finite-field slope has a positive correction
of order one over the size of K. -/
theorem finite_slope (K : Type*) [Field K] [Finite K] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) :
    2 / (27 * (Nat.card K : ℝ)) ≤ slope K p q - ((p : ℝ) + q) ∧
    slope K p q - ((p : ℝ) + q) ≤ q * ((p*q - 1 : ℕ) : ℝ) / Nat.card K := by
  rw [slope_eq]
  exact MMField.slope_finite_excess K hp hq hs

/-- Two-sided excess bound at every positive width over infinite fields. -/
theorem infinite_bounds (K : Type*) [Field K] [Infinite K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) (hm : 0 < m) :
    let a := (m : ℝ) ^ ((1 : ℝ) - 1 / ((p*q - 1 : ℕ) : ℝ))
    let d := (R K p q m : ℝ) - (p + q : ℝ) * m
    a / (40 * p * q : ℝ)^6 ≤ d ∧ d ≤ (min p q : ℕ) * ((p*q - 1 : ℕ) : ℝ) * a := by
  simpa only [rank_eq, Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero, add_zero]
    using MMField.rank_sharp_bounds K hp hq hs hm

/-- Two-sided excess bound at every positive width over finite fields.
The linear term subtracted is (p+q)m, even when the slope is larger. -/
theorem finite_bounds (K : Type*) [Field K] [Finite K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) (hm : 0 < m) :
    let a := (m : ℝ) ^ ((1 : ℝ) - 1 / ((p*q - 1 : ℕ) : ℝ)) + (m : ℝ) / Nat.card K
    let d := (R K p q m : ℝ) - (p + q : ℝ) * m
    a / (40 * p * q : ℝ)^6 ≤ d ∧ d ≤ (min p q : ℕ) * ((p*q - 1 : ℕ) : ℝ) * a := by
  simpa only [rank_eq] using MMField.rank_sharp_bounds K hp hq hs hm

/-- The largest exponent in a lower bound uniform in both the dimensions
and field, even when only sufficiently large widths are required. -/
theorem uniform_exponent (a : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] (p q : ℕ),
      2 ≤ p → 2 ≤ q → 6 ≤ p + q →
      c * (m : ℝ)^a ≤ (R K p q m : ℝ) - (p + q : ℝ) * m) ↔ a ≤ 6/7 := by
  simp only [rank_eq]
  exact MMField.uniform_exponent_iff a

end MMFieldClaims
