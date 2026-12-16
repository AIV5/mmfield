module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Exact rectangular matrix multiplication over different fields

Only Mathlib is imported. The two definitions below are fully specified.
The theorem bodies in this file alone are placeholders for Comparator.
The other module, Solution, proves the same statements without importing this file.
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

/-- The defining set is nonempty and its least element is the stated rank. -/
theorem attained (K : Type*) [Field K] (p q m : ℕ) :
    IsLeast {r : ℕ | ∃ (a : Fin r → (Matrix (Fin p) (Fin q) K →ₗ[K] K))
      (b : Fin r → (Matrix (Fin q) (Fin m) K →ₗ[K] K))
      (C : Fin r → Matrix (Fin p) (Fin m) K),
      ∀ A B, A * B = ∑ i, (a i A * b i B) • C i} (R K p q m) := by
  sorry

/-- The limit as the width tends to infinity exists for every field. -/
theorem limit (K : Type*) [Field K] (p q : ℕ) :
    Tendsto (fun m : ℕ => (R K p q m : ℝ) / m) atTop (𝓝 (slope K p q)) := by
  sorry

/-- A strict inequality at a single width between fields of characteristic two. -/
theorem same_characteristic_example :
    R (GaloisField 2 6) 6 2 (Nat.choose 60 11) < R (ZMod 2) 6 2 (Nat.choose 60 11) := by
  sorry

/-- One pair of positive dimensions separates K from every nonisomorphic L.
The difference is formed in the integers, and the prescribed gap is arbitrary. -/
theorem separates (K : Type u) [Field K] [Finite K] (C : ℕ) :
    ∃ p m : ℕ, 0 < p ∧ 0 < m ∧
      ∀ (L : Type v) [Field L], ¬ Nonempty (K ≃+* L) →
        (C : ℤ) < |(R K p 2 m : ℤ) - (R L p 2 m : ℤ)| := by
  sorry

/-- Explicit threshold and direction of the gap when L is larger than finite K. -/
theorem signed_gap (K : Type u) (L : Type v) [Field K] [Field L] [Finite K]
    (hL : Infinite L ∨ Nat.card K < Nat.card L) {p m : ℕ}
    (hp : 4 ^ (Nat.card K * (Nat.card K + 1)) ≤ p) (hm : 16 ^ p ≤ m) :
    R L p 2 m + 9 * m ≤ R K p 2 m := by
  sorry

/-- The logarithmic growth of the excess slope recovers the finite field order. -/
theorem recover_order (K : Type*) [Field K] [Finite K] :
    Tendsto (fun p : ℕ => Real.log (slope K p 2 - p) / Real.log p)
      atTop (𝓝 (1 / (Nat.card K : ℝ))) := by
  sorry

/-- Eventual agreement of the slopes characterizes isomorphism or joint infinitude. -/
theorem classification (K : Type u) (L : Type v) [Field K] [Field L] :
    (∀ᶠ p : ℕ in atTop, slope K p 2 = slope L p 2) ↔
      Nonempty (K ≃+* L) ∨ (Infinite K ∧ Infinite L) := by
  sorry

/-- All slopes agree between infinite fields of the same characteristic,
including the exceptional pair (2,3) and its transpose. -/
theorem same_characteristic (K : Type u) (L : Type v) [Field K] [Field L]
    [Infinite K] [Infinite L] (hc : ringChar K = ringChar L) (p q : ℕ) :
    slope K p q = slope L p q := by
  sorry

/-- Across characteristics the slopes still agree for every positive pair
other than (2,3) and (3,2). -/
theorem infinite_profile (K : Type u) (L : Type v) [Field K] [Field L]
    [Infinite K] [Infinite L] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h23 : (p,q) ≠ (2,3)) (h32 : (p,q) ≠ (3,2)) :
    slope K p q = slope L p q := by
  sorry

/-- The infinite-field slope in the range of the two-sided estimate. -/
theorem infinite_slope (K : Type*) [Field K] [Infinite K] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) :
    slope K p q = (p : ℝ) + q := by
  sorry

/-- For fixed p and q the finite-field slope has a positive correction
of order one over the size of K. -/
theorem finite_slope (K : Type*) [Field K] [Finite K] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) :
    2 / (27 * (Nat.card K : ℝ)) ≤ slope K p q - ((p : ℝ) + q) ∧
    slope K p q - ((p : ℝ) + q) ≤ q * ((p*q - 1 : ℕ) : ℝ) / Nat.card K := by
  sorry

/-- Two-sided excess bound at every positive width over infinite fields. -/
theorem infinite_bounds (K : Type*) [Field K] [Infinite K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) (hm : 0 < m) :
    let a := (m : ℝ) ^ ((1 : ℝ) - 1 / ((p*q - 1 : ℕ) : ℝ))
    let d := (R K p q m : ℝ) - (p + q : ℝ) * m
    a / (40 * p * q : ℝ)^6 ≤ d ∧ d ≤ (min p q : ℕ) * ((p*q - 1 : ℕ) : ℝ) * a := by
  sorry

/-- Two-sided excess bound at every positive width over finite fields.
The linear term subtracted is (p+q)m, even when the slope is larger. -/
theorem finite_bounds (K : Type*) [Field K] [Finite K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p + q) (hm : 0 < m) :
    let a := (m : ℝ) ^ ((1 : ℝ) - 1 / ((p*q - 1 : ℕ) : ℝ)) + (m : ℝ) / Nat.card K
    let d := (R K p q m : ℝ) - (p + q : ℝ) * m
    a / (40 * p * q : ℝ)^6 ≤ d ∧ d ≤ (min p q : ℕ) * ((p*q - 1 : ℕ) : ℝ) * a := by
  sorry

/-- The largest exponent in a lower bound uniform in both the dimensions
and field, even when only sufficiently large widths are required. -/
theorem uniform_exponent (a : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] (p q : ℕ),
      2 ≤ p → 2 ≤ q → 6 ≤ p + q →
      c * (m : ℝ)^a ≤ (R K p q m : ℝ) - (p + q : ℝ) * m) ↔ a ≤ 6/7 := by
  sorry

end MMFieldClaims
