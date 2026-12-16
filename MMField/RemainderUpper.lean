module

public import MMField.Upper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Explicit upper bound for the remainder. The estimate is valid at
every positive width and uses no unspecified asymptotic constants. -/

noncomputable section
namespace MMField.Width

theorem step (d h : ℕ) :
    (d+(h+1)).choose (h+1) * (h+1) = (d+h+1) * (d+h).choose h :=
  (Nat.add_one_mul_choose_eq (d+h) h).symm

theorem compare (h D : ℕ) (x : ℝ) (hx : 3 ≤ x) (hD : (D:ℝ) ≤ 2*x) :
    ((D+h).choose h : ℝ) * 3^h ≤ ((6+h).choose h : ℝ) * x^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he (d : ℕ) :
        ((d+(h+1)).choose (h+1) : ℝ) * ((h:ℝ)+1) =
        ((d:ℝ)+h+1) * ((d+h).choose h : ℝ) := by exact_mod_cast step d h
    have hu : ((D:ℝ)+h+1)*3 ≤ ((6:ℝ)+h+1)*x := by
      nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    have he6 := he 6
    norm_num at he6
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<h+1 by positivity)
    rw [mul_right_comm, mul_right_comm ((Nat.choose (6+(h+1)) (h+1) : ℝ)),
        he,he6,pow_succ,pow_succ]
    convert! mul_le_mul hu ih (by positivity) (by linarith : 0 ≤ (6+(h:ℝ)+1)*x) using 1 <;> ring

theorem at_three (h : ℕ) (hh : 7 ≤ h) : (6+h).choose h ≤ 3^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
    rw [step, pow_succ]
    calc
      _ ≤ ((h+1)*3) * 3^h := Nat.mul_le_mul (by omega) ih
      _ = _ := by rw [Nat.succ_eq_add_one]; ring

theorem size {h D m : ℕ} (hh : 7 ≤ h) {x : ℝ} (hx : 3 ≤ x) (hD : (D:ℝ) ≤ 2*x)
    (hm : x^h = m) : (D+h).choose h ≤ m := by
  have he := compare h D x hx hD
  rw [hm] at he
  have ht : ((6+h).choose h : ℝ) ≤ (3:ℝ)^h := by exact_mod_cast at_three h hh
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3^h by positivity)
  rw [mul_comm (m:ℝ)]
  exact he.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))

theorem boundary (h D : ℕ) (hh : 1 ≤ h) :
    (D+h).choose (h-1) * (D+1) = (D+h).choose h * h := by
  have he := Nat.choose_succ_right_eq (D+h) (h-1)
  rw [Nat.sub_add_cancel hh, show D+h-(h-1)=D+1 by omega] at he
  exact he.symm

theorem rounding (m w : ℕ) : ((m+w-1)/w)*w ≤ m+w :=
  (Nat.div_mul_le_self (m+w-1) w).trans (Nat.sub_le _ _)

/-- Cut off the degree just below the order of the field when necessary. -/
theorem cutoff (K : Type*) [Field K] (t : ℕ) :
    ∃ D ≤ t, ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K ∧
      1 / ((D:ℝ)+1) ≤ 1 / ((t:ℝ)+1) + 1 / (Nat.card K : ℝ) := by
  by_cases hk : ((t+1 : ℕ) : Cardinal) ≤ Cardinal.mk K
  · exact ⟨t,le_rfl,hk,le_add_of_nonneg_right (by positivity)⟩
  cases finite_or_infinite K with
  | inr hi => exact False.elim (hk (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk K)))
  | inl hf =>
    let _ := Fintype.ofFinite K
    rw [Cardinal.mk_fintype] at hk
    have he : Fintype.card K < t+1 := Nat.cast_lt.mp (lt_of_not_ge hk)
    obtain ⟨D,hD⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=K)).ne'
    refine ⟨D, by omega, ?_, ?_⟩
    · rw [Cardinal.mk_fintype,hD]
    · rw [Nat.card_eq_fintype_card,hD,Nat.cast_succ]
      exact le_add_of_nonneg_left (by positivity)

theorem block_boundary {m h D t : ℕ} (hh : 1 ≤ h) (hle : D ≤ t)
    (ht : (t+h).choose h ≤ m) :
    ((((m+(D+h).choose h-1)/(D+h).choose h : ℕ) : ℝ) * (D+h).choose (h-1)) ≤
      (m:ℝ)*h * (1 / ((D:ℝ)+1) + 1 / ((t:ℝ)+1)) := by
  let k := (m+(D+h).choose h-1)/(D+h).choose h
  have he (j : ℕ) :
      ((j+h).choose (h-1) : ℝ) * ((j:ℝ)+1) = ((j+h).choose h : ℝ) * h := by
    exact_mod_cast boundary h j hh
  have h₁ : (k : ℝ) * ((D+h).choose (h-1) : ℝ) ≤
      (m:ℝ)*h / ((D:ℝ)+1) + ((D+h).choose (h-1) : ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<D+1 by positivity)
    rw [add_mul _ _ ((D:ℝ)+1), div_mul_cancel₀ _ (by positivity), mul_assoc, he]
    rw [← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast rounding m ((D+h).choose h)
  have h₂ : ((D+h).choose (h-1) : ℝ) ≤ (m:ℝ)*h / ((t:ℝ)+1) := by
    apply (Nat.cast_le.mpr (Nat.choose_le_choose (h-1) (Nat.add_le_add_right hle h))).trans
    rw [le_div_iff₀ (by positivity), he]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg _)
  rw [mul_add,mul_one_div,mul_one_div]
  exact h₁.trans (add_le_add le_rfl h₂)

theorem large (K : Type*) [Field K] {p q m h : ℕ} (hh : 7 ≤ h) (he : p*q = h+1)
    {x : ℝ} (hx : 3 ≤ x) (hm : x^h = m) :
    (rank K p q m : ℝ) ≤ (p+q : ℝ)*m +
      q*(h:ℝ) * ((m:ℝ)/x + m/(Nat.card K : ℝ)) := by
  let t := ⌈2*x⌉₊ - 1
  have hceil := Nat.le_ceil (2*x)
  have hpos : 0 < ⌈2*x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have e : (t:ℝ)+1 = (⌈2*x⌉₊ : ℝ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
  have ht : (t:ℝ) ≤ 2*x := by
    have ha := Nat.ceil_lt_add_one (show 0 ≤ 2*x by linarith)
    linarith
  obtain ⟨D,hD,hk,ht'⟩ := cutoff K t
  have hb := block_boundary (by omega : 1 ≤ h) hD (size hh hx ht hm)
  have h₁ : 1 / ((t:ℝ)+1) ≤ 1 / (2*x) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₂ : 1 / ((D:ℝ)+1) + 1 / ((t:ℝ)+1) ≤ 1/x + 1/(Nat.card K:ℝ) := by
    have ha : 1/x = 1/(2*x) + 1/(2*x) := by rw [← add_div]; ring
    linarith
  have hr := Nat.cast_le (α:=ℝ) |>.mpr
    (rank_interpolation K he (by omega) hk m)
  simp only [Nat.cast_add, Nat.cast_mul] at hr
  apply hr.trans
  apply add_le_add le_rfl
  rw [mul_left_comm _ (q:ℝ), mul_assoc (q:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine hb.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (m:ℝ)*h)).trans ?_)
  exact le_of_eq (by ring)
end MMField.Width

namespace MMField

/-- Uniform in the base field. The finite-field summand is zero for an
infinite field because Nat.card K = 0 and division by zero in ℝ gives zero. -/
theorem rank_remainder_upper (K : Type*) [Field K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    (rank K p q m : ℝ) - (p+q : ℝ)*m ≤
    q * ((p*q-1:ℕ):ℝ) *
      ((m:ℝ) ^ ((1:ℝ) - 1 / ((p*q-1:ℕ):ℝ)) + (m:ℝ)/(Nat.card K:ℝ)) := by
  let h := p*q-1
  have hh : 7 ≤ h := by
    unfold h
    have := Nat.mul_le_mul hp hq
    have he : 8 ≤ p*q := by nlinarith
    omega
  have hsize : p*q = h+1 := by unfold h at *; omega
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let x := (m:ℝ) ^ (1 / (h:ℝ))
  have hx : 0 < x := Real.rpow_pos_of_pos hm' _
  have hxpow : x^h = m := by
    rw [show x = (m:ℝ) ^ (h:ℝ)⁻¹ by simp [x], Real.rpow_inv_natCast_pow hm'.le (by omega)]
  rw [Real.rpow_sub hm',Real.rpow_one, sub_le_iff_le_add', show p*q-1 = h from rfl]
  by_cases hlarge : 3 ≤ x
  · exact Width.large K hh hsize hlarge hxpow
  have hcoeff : (p:ℝ)*q ≤ ((p:ℝ)+q) + (q:ℝ)*h/3 := by
    have he : (p:ℝ)*q = (h:ℝ)+1 := by exact_mod_cast hsize
    have ht : (0:ℝ) ≤ (q:ℝ)^2-3*q+3 := by nlinarith [sq_nonneg ((q:ℝ)-3/2)]
    nlinarith [mul_nonneg (Nat.cast_nonneg p) ht, congrArg (fun z : ℝ => (q:ℝ)*z) he]
  have hl : (m:ℝ)/3 ≤ (m:ℝ)/x + m/(Nat.card K:ℝ) := by
    exact (div_le_div_of_nonneg_left hm'.le hx (lt_of_not_ge hlarge).le).trans
      (le_add_of_nonneg_right (by positivity))
  have hna : (rank K p q m : ℝ) ≤ (p:ℝ)*q*m := by exact_mod_cast rank_le_naive K p q m
  refine hna.trans ((mul_le_mul_of_nonneg_right hcoeff hm'.le).trans ?_)
  rw [add_mul _ _ (m:ℝ)]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end MMField
