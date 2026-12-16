module

public import MMField.FiniteRemainder
public import MMField.RemainderUpper

@[expose] public section

/-! A common width threshold for all sufficiently large comparison fields
at a prescribed nonexceptional pair of short dimensions. -/

noncomputable section
namespace MMField
open Filter

variable (K : Type*) [Field K] [Finite K] {p q m : ℕ}

theorem finite_linear (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (m : ℕ) :
    2*m ≤ 27*Nat.card K * (rank K p q m - (p+q)*m) := by
  by_cases h : q = 2
  · subst q
    exact (rank_finite_two K (by omega) m).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  by_cases h' : p = 2
  · subst p
    rw [rank_swap_first, Nat.add_comm 2 q]
    exact (rank_finite_two K (by omega) m).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  exact (show 2*m ≤ 3*m by omega).trans
    ((rank_finite_many K (by omega) (by omega) m).trans (Nat.mul_le_mul_right _ (by omega)))

private theorem small_overhead (L : Type*) [Field L] (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hs : 6 ≤ p+q)
    (hm : (54*Nat.card K*q*(p*q-1))^(p*q-1) ≤ m)
    (hL : Nat.card L = 0 ∨ 54*Nat.card K*q*(p*q-1) ≤ Nat.card L) :
    27*Nat.card K * rank L p q m ≤ 27*Nat.card K * ((p+q)*m) + m := by
  let h := p*q-1
  let t := 54*Nat.card K*q*h
  have hh : 0 < h := by unfold h; have := Nat.mul_le_mul hp hq; omega
  have hK : 0 < Nat.card K := Nat.card_pos
  have ht : 0 < t := by unfold t; positivity
  have hm' : 0 < m := (Nat.pow_pos ht).trans_le hm
  let x := (m:ℝ) ^ (1 / (h:ℝ))
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm'
  have ht₀ : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hx : (t:ℝ) ≤ x := by
    have hh' : (t:ℝ)^h ≤ x^h := by
      unfold x
      rw [one_div,Real.rpow_inv_natCast_pow hm₀.le hh.ne']
      exact_mod_cast hm
    by_contra! hlt
    exact (not_lt_of_ge hh') (pow_lt_pow_left₀ hlt (by unfold x; positivity) hh.ne')
  have hl : (m:ℝ)/Nat.card L ≤ (m:ℝ)/t := by
    rcases hL with hz | hz
    · rw [hz,Nat.cast_zero,div_zero]
      positivity
    · exact div_le_div_of_nonneg_left hm₀.le ht₀ (Nat.cast_le.mpr hz)
  have he := rank_remainder_upper L hp hq hs hm'
  rw [Real.rpow_sub hm₀,Real.rpow_one] at he
  have hv : (rank L p q m : ℝ) - (p+q:ℝ)*m ≤
      q*(h:ℝ)*((m:ℝ)/t + m/t) :=
    he.trans (mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_left hm₀.le ht₀ hx) hl) (by positivity))
  have hc : (t:ℝ) = 54*Nat.card K*q*(h:ℝ) := by unfold t; push_cast; rfl
  have hb : 27*(Nat.card K:ℝ)*(q*h*((m:ℝ)/t + m/t)) = m := by
    field_simp
    rw [hc]
    ring
  have ha := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 27*(Nat.card K:ℝ))
  rw [hb,mul_sub,sub_le_iff_le_add'] at ha
  exact_mod_cast ha

/-- K is finite. The same lower bound on the gap applies to every
infinite L and also all finite L beyond the displayed size threshold. -/
theorem rank_fixed_gap (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q)
    (hm : (54*Nat.card K*q*(p*q-1))^(p*q-1) ≤ m)
    (L : Type*) [Field L]
    (hL : Nat.card L = 0 ∨ 54*Nat.card K*q*(p*q-1) ≤ Nat.card L) :
    27*Nat.card K * rank L p q m + m ≤ 27*Nat.card K * rank K p q m := by
  have hh := finite_linear K hp hq hs m
  rw [Nat.mul_sub] at hh
  have hb := Nat.mul_le_mul_left (27*Nat.card K) (rank_baseline K hp hq hs m)
  have he := small_overhead K L hp hq hs hm hL
  omega

/-- The order of quantifiers is uniform in the comparison field. -/
theorem fixed_pair_uniform (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L : Type*) [Field L],
      Nat.card L = 0 ∨ 54*Nat.card K*q*(p*q-1) ≤ Nat.card L →
      rank L p q m + C < rank K p q m := by
  filter_upwards [eventually_ge_atTop ((54*Nat.card K*q*(p*q-1))^(p*q-1)),
    eventually_gt_atTop (27*Nat.card K*C)] with m hm hc
  intro L _ hL
  have he := rank_fixed_gap K hp hq hs hm L hL
  apply Nat.lt_of_mul_lt_mul_left (a := 27*Nat.card K)
  rw [Nat.mul_add]
  exact (Nat.add_lt_add_left hc _).trans_le he

/-- Sharp order in the size of the field for each nonexceptional pair.
The constants are independent of the characteristic. -/
theorem slope_finite_excess (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    2 / (27*(Nat.card K:ℝ)) ≤ slope K p q - ((p:ℝ)+q) ∧
    slope K p q - ((p:ℝ)+q) ≤ q * ((p*q-1:ℕ):ℝ) / Nat.card K := by
  let _ := Fintype.ofFinite K
  constructor
  · have hc : 0 < Nat.card K := Nat.card_pos
    have hl := slope_from_cost K (by positivity) (finite_linear K hp hq hs)
      (rank_baseline K hp hq hs)
    rw [le_sub_iff_add_le']
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hl
  · have he : p*q = p*q-1+1 := by have := Nat.mul_le_mul hp hq; omega
    rw [sub_le_iff_le_add',Nat.card_eq_fintype_card]
    exact slope_le_finite K he

end MMField
