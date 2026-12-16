module

public import MMField.Classification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Recover the field order from the slopes, or just from the ranks
at widths m = 16^p. Nat.card is zero for infinite fields. -/
noncomputable section
namespace MMField
open Filter Real
open scoped Topology

variable (K : Type*) [Field K]

/-- The factor p^(1/|K|), including the infinite-field convention. -/
def scale (p : ℕ) := exp (log p / (Nat.card K : ℝ))

omit [Field K] in
theorem one_le_scale {p : ℕ} (hp : 0 < p) : 1 ≤ scale K p :=
  Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg (by exact_mod_cast hp))
    (Nat.cast_nonneg _))

theorem scale_pow [Fintype K] {p : ℕ} (hp : 0 < p) :
    (scale K p) ^ Fintype.card K = p := by
  have hc : (Fintype.card K : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [scale, ← Real.exp_nat_mul, Nat.card_eq_fintype_card, mul_div_cancel₀ _ hc,
    Real.exp_log (Nat.cast_pos.mpr hp)]

theorem scale_lower {p : ℕ} (hp : 4 ≤ p) :
    scale K p ≤ slope K p 2 - p := by
  cases finite_or_infinite K with
  | inl hf =>
    let _ := Fintype.ofFinite K
    have hu := slope_ge_output K p 2 (by decide)
    have hl := slope_power_lower K (p:=p) (by omega)
    have hx := (scale_pow K (p:=p) (by omega)).le.trans hl
    by_contra! h
    exact (not_lt_of_ge hx) (pow_lt_pow_left₀ h (sub_nonneg.mpr hu) Fintype.card_ne_zero)
  | inr hi =>
    rw [scale, Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero, Real.exp_zero,
      slope_infinite K (by omega) (by decide) (by omega)]
    norm_num

theorem scale_upper {p m : ℕ} (hp : 0 < p) (hm : 16^p ≤ m) :
    (rank K p 2 m : ℝ) ≤ (p+3*scale K p+7)*m := by
  cases finite_or_infinite K with
  | inl hf =>
    let _ := Fintype.ofFinite K
    exact rank_uniform_finite K hp hm (one_le_scale K hp) (scale_pow K hp).ge
  | inr hi => exact rank_uniform_infinite K hp hm (one_le_scale K hp)

theorem slope_scale_upper {p : ℕ} (hp : 0 < p) :
    slope K p 2 - p ≤ 3 * scale K p + 7 := by
  have h := slope_le_of_rank_le K p 2 (p+3*scale K p+7)
    ((eventually_ge_atTop (16^p)).mono fun _ hm => scale_upper K hp hm)
  linarith

omit [Field K] in
theorem recovery_of_bounds (y : ℕ → ℝ)
    (h : ∀ p : ℕ, 4 ≤ p → scale K p ≤ y p ∧ y p ≤ 3 * scale K p + 7) :
    Tendsto (fun p : ℕ => Real.log (y p) / Real.log p) atTop (𝓝 (1 / (Nat.card K : ℝ))) := by
  have ht : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (tendsto_const_nhds (x := 1 / (Nat.card K : ℝ))).add
    ((tendsto_const_nhds (x := Real.log 10)).div_atTop ht)
  rw [add_zero] at hu
  have he : ∀ᶠ p : ℕ in atTop,
      1 / (Nat.card K : ℝ) ≤ Real.log (y p) / Real.log p ∧
      Real.log (y p) / Real.log p ≤ 1 / (Nat.card K : ℝ) + Real.log 10 / Real.log p := by
    filter_upwards [eventually_ge_atTop (4:ℕ)] with p hp
    have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast (show 1 < p by omega))
    have hx := one_le_scale K (p:=p) (by omega)
    have hx' : 0 < scale K p := lt_of_lt_of_le zero_lt_one hx
    obtain ⟨hlow,hhigh⟩ := h p hp
    have h₁ := Real.log_le_log hx' hlow
    have h₂ := Real.log_le_log (hx'.trans_le hlow)
      (show y p ≤ scale K p * 10 by linarith)
    rw [Real.log_mul hx'.ne' (by norm_num)] at h₂
    have h₃ : Real.log (scale K p) / Real.log p = 1 / (Nat.card K : ℝ) := by
      rw [scale, Real.log_exp, div_right_comm, div_self hl.ne']
    rw [← h₃, ← add_div]
    exact ⟨div_le_div_of_nonneg_right h₁ hl.le, div_le_div_of_nonneg_right h₂ hl.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (he.mono fun _ hx => hx.1) (he.mono fun _ hx => hx.2)

theorem recover_from_slope :
    Tendsto (fun p : ℕ => Real.log (slope K p 2 - p) / Real.log p)
      atTop (𝓝 (1 / (Nat.card K : ℝ))) :=
  recovery_of_bounds K (fun p => slope K p 2 - p)
    fun _ hp => ⟨scale_lower K hp, slope_scale_upper K (by omega)⟩

theorem recover_from_rank :
    Tendsto (fun p : ℕ => Real.log ((rank K p 2 (16^p) : ℝ) / (16^p : ℕ) - p) / Real.log p)
      atTop (𝓝 (1 / (Nat.card K : ℝ))) := by
  apply recovery_of_bounds K (fun p => (rank K p 2 (16^p) : ℝ) / (16^p : ℕ) - p)
  intro p hp
  have hm : 0 < (16:ℕ)^p := Nat.pow_pos (by decide)
  refine ⟨(scale_lower K hp).trans (sub_le_sub (slope_le_ratio K p 2 hm) le_rfl),?_⟩
  have he := (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
    (scale_upper K (p:=p) (by omega) (m:=16^p) le_rfl)
  linarith

end MMField
