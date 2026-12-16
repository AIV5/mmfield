module

public import Std

@[expose] public section

/-!
Arithmetic for separating field sizes by rectangular matrix multiplication rank.

All comparisons are conditional on the indicated bounds.
The rank estimates are explicit hypotheses. No field or matrix theorem is assumed
globally. The intended application uses R i p m = rank over field i of (p,2,m).
-/

namespace MMField

/-- For a field of size s, give the excess a explicitly to avoid truncated subtraction. -/
def PowerLower (s p m r : Nat) : Prop :=
  ∃ a : Nat, r = p * m + a ∧ p * m ^ s ≤ a ^ s

/-- Scaled interpolation bound for a field with at least s+1 elements.
The conditions on a/b say that it is at least one and its (s+1)-st power
is at least p. This form also applies to an infinite field. -/
def ScaleUpper (s p m r : Nat) : Prop :=
  ∀ a b : Nat, 0 < b → b ≤ a → p * b ^ (s + 1) ≤ a ^ (s + 1) →
    b * r ≤ (b * (p + 7) + 3 * a) * m

/-- Compare the two bounds without taking roots. The smaller field has rank r. -/
theorem gap_of_bounds {s p m r t : Nat}
    (hs : 2 ≤ s) (hp : 4 ^ (s * (s + 1)) ≤ p) (hm : 0 < m)
    (lo : PowerLower s p m r) (hi : ScaleUpper s p m t) :
    t + 9 * m ≤ r := by
  obtain ⟨a, hr, ha⟩ := lo
  have big : 4 ^ (s + 1) * m ≤ a := by
    refine (Nat.pow_le_pow_iff_left (n := s) (by omega)).mp ?_
    calc
      (4 ^ (s + 1) * m) ^ s = 4 ^ (s * (s + 1)) * m ^ s := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (s + 1) s]
      _ ≤ p * m ^ s := Nat.mul_le_mul_right _ hp
      _ ≤ a ^ s := ha
  have base : (4 : Nat) ^ 3 ≤ 4 ^ (s + 1) :=
    Nat.pow_le_pow_right (n := 4) (by decide) (by omega)
  have excess : 64 * m ≤ a := Nat.le_trans (Nat.mul_le_mul_right m base) big
  have scale : p * (4 * m) ^ (s + 1) ≤ a ^ (s + 1) := by
    calc
      p * (4 * m) ^ (s + 1) = (p * m ^ s) * (4 ^ (s + 1) * m) := by
        rw [Nat.mul_pow 4 m (s + 1), Nat.pow_succ m s]
        ac_rfl
      _ ≤ a ^ s * a := Nat.mul_le_mul ha big
      _ = a ^ (s + 1) := (Nat.pow_succ a s).symm
  have h := hi a (4 * m) (by omega) (by omega) scale
  have cancel : 4 * t ≤ 4 * (p * m) + 28 * m + 3 * a := by
    refine Nat.le_of_mul_le_mul_right ?_ hm
    calc
      4 * t * m = 4 * m * t := by ac_rfl
      _ ≤ (4 * m * (p + 7) + 3 * a) * m := h
      _ = (4 * (p * m) + 28 * m + 3 * a) * m := by
        have h₁ : 4 * m * p = 4 * (p * m) := by ac_rfl
        have h₂ : 4 * m * 7 = 28 * m := by
          calc
            4 * m * 7 = 4 * 7 * m := by ac_rfl
            _ = 28 * m := rfl
        rw [Nat.mul_add (4 * m) p 7, h₁, h₂]
  omega

/-- Numerical part of the characteristic-two example. The intended width is
Nat.choose 60 11, but only positivity of m is needed in this comparison. -/
theorem example_of_bounds {m r t : Nat} (hm : 0 < m)
    (lo : PowerLower 2 6 m r) (hi : 25 * t ≤ 211 * m) :
    25 * t ≤ 211 * m ∧ 211 * m < 25 * r := by
  obtain ⟨a, hr, ha⟩ := lo
  have h : 61 * m < 25 * a := by
    apply Nat.lt_of_not_ge
    intro hn
    have hc : 25 * a ≤ 61 * m := hn
    have sq := Nat.pow_le_pow_left hc 2
    rw [Nat.mul_pow 25 a 2, Nat.mul_pow 61 m 2] at sq
    change 625 * a ^ 2 ≤ 3721 * m ^ 2 at sq
    have pos : 0 < m ^ 2 := Nat.pow_pos hm
    omega
  exact ⟨hi, by omega⟩

universe u

/-- The arithmetic is uniform over any collection of fields. A size of zero
denotes an infinite field. Both bounds concern the actual rank in the intended
application. They must be proved separately. -/
structure Bounds {ι : Type u} (size : ι → Nat) (R : ι → Nat → Nat → Nat) : Prop where
  sizeCases : ∀ i, size i = 0 ∨ 2 ≤ size i
  lower : ∀ i p m, 2 ≤ size i → 2 ≤ p → 0 < m → PowerLower (size i) p m (R i p m)
  upper : ∀ i s p m, 2 ≤ s → (size i = 0 ∨ s < size i) →
    2 ≤ p → 16 ^ p ≤ m → ScaleUpper s p m (R i p m)

variable {ι : Type u} {size : ι → Nat} {R : ι → Nat → Nat → Nat}

/-- The format is fixed before the second field is chosen. -/
theorem uniform_gap (H : Bounds size R) (i : ι) (hi : 2 ≤ size i)
    {p m : Nat} (hp : 4 ^ (size i * (size i + 1)) ≤ p) (hm : 16 ^ p ≤ m) :
    ∀ j, size j ≠ size i →
      R j p m + 9 * m ≤ R i p m ∨ R i p m + 9 * m ≤ R j p m := by
  have hpos : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (16 : Nat))) hm
  have hexp : 1 ≤ size i * (size i + 1) := Nat.mul_pos (by omega) (by omega)
  have hfour : (4 : Nat) ^ 1 ≤ p :=
    Nat.le_trans (Nat.pow_le_pow_right (n := 4) (by decide) hexp) hp
  have hp2 : 2 ≤ p := Nat.le_trans (by decide : 2 ≤ (4 : Nat) ^ 1) hfour
  intro j hj
  by_cases h : size j = 0 ∨ size i < size j
  · exact Or.inl (gap_of_bounds hi hp hpos
      (H.lower i p m hi hp2 hpos) (H.upper j (size i) p m hi h hp2 hm))
  · have hj0 := H.sizeCases j
    have hj2 : 2 ≤ size j := by omega
    have hji : size j < size i := by omega
    have e : size j * (size j + 1) ≤ size i * (size i + 1) :=
      Nat.mul_le_mul (Nat.le_of_lt hji) (by omega)
    have hpj : 4 ^ (size j * (size j + 1)) ≤ p :=
      Nat.le_trans (Nat.pow_le_pow_right (n := 4) (by decide) e) hp
    exact Or.inr (gap_of_bounds hj2 hpj hpos
      (H.lower j p m hj2 hp2 hpos)
      (H.upper i (size j) p m hj2 (Or.inr hji) hp2 hm))

/-- The threshold C and the reference field determine one pair of dimensions
for all competitors. To use nonisomorphism, first turn it into unequal sizes
by the classification of finite fields. -/
theorem separates_of_bounds (H : Bounds size R) (i : ι) (hi : 2 ≤ size i) (C : Nat) :
    ∃ p m : Nat, 0 < p ∧ 0 < m ∧ ∀ j, size j ≠ size i →
      R j p m + C < R i p m ∨ R i p m + C < R j p m := by
  let p : Nat := 4 ^ (size i * (size i + 1))
  let m : Nat := 16 ^ p + C + 1
  have hp : 0 < p := Nat.pow_pos (by decide : 0 < (4 : Nat))
  have hm : 16 ^ p ≤ m := by unfold m; omega
  have hc : C < m := Nat.lt_succ_of_le (Nat.le_add_left C (16 ^ p))
  refine ⟨p, m, hp, by omega, ?_⟩
  intro j hj
  have hgap := uniform_gap H i hi (p := p) (m := m) (Nat.le_refl _) hm j hj
  omega

end MMField
