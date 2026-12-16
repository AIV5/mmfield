module

public import MMField.BestExponent

@[expose] public section

/-! The transition in the power of the additive excess when the
coefficient field is allowed to change with the width. -/

noncomputable section
namespace MMField
open Filter Real
open scoped Topology

private theorem log_compare (x y : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ m : ℕ, 0 < m → 0 < y m ∧ y m / a ≤ x m ∧ x m ≤ b * y m) :
    Tendsto (fun m : ℕ => log (x m)/log m - log (y m)/log m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := -log a)).div_atTop ht
  have hu := (tendsto_const_nhds (x := log b)).div_atTop ht
  have hh : ∀ᶠ m : ℕ in atTop, -log a / log m ≤ log (x m)/log m - log (y m)/log m ∧
      log (x m)/log m - log (y m)/log m ≤ log b / log m := by
    filter_upwards [eventually_gt_atTop 1] with m hm
    have hp := log_pos (show (1:ℝ) < m by exact_mod_cast hm)
    obtain ⟨hy,h1,h2⟩ := h m (by omega)
    have h₁ := log_le_log (div_pos hy ha) h1
    have h₂ := log_le_log ((div_pos hy ha).trans_le h1) h2
    rw [log_div hy.ne' ha.ne'] at h₁
    rw [log_mul hb.ne' hy.ne'] at h₂
    rw [← sub_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hp.le,
      div_le_div_of_nonneg_right (by linarith) hp.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hh.mono fun _ h => h.1)
    (hh.mono fun _ h => h.2)

variable (K : ℕ → Type*) [∀ m, Field (K m)] {p q : ℕ}

theorem log_excess_uniform (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    Tendsto (fun m : ℕ =>
      log ((rank (K m) p q m:ℝ)-(p+q:ℝ)*m)/log m -
      log (max ((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))) ((m:ℝ)/Nat.card (K m)))/log m)
      atTop (𝓝 0) := by
  let c := (q:ℝ)*((p*q-1:ℕ):ℝ)
  have hc : 0 < c := by
    have hd : 0 < p*q-1 := by have := Nat.mul_le_mul hp hq; omega
    unfold c
    positivity
  refine log_compare _ _ (a:=(40*p*q:ℝ)^6) (b:=2*c) (by positivity) (by positivity) ?_
  intro m hm
  let x := (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))
  let y := (m:ℝ)/Nat.card (K m)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  refine ⟨hx.trans_le (le_max_left x y),?_,?_⟩
  · exact (div_le_div_of_nonneg_right (max_le (le_add_of_nonneg_right hy)
      (le_add_of_nonneg_left hx.le)) (by positivity)).trans (rank_sharp_lower (K m) hp hq hs hm)
  · apply (rank_remainder_upper (K m) hp hq hs hm).trans
    change c*(x+y) ≤ 2*c*max x y
    rw [mul_comm 2 c,mul_assoc c 2 (max x y),two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hc.le

theorem log_excess_finite [∀ m, Finite (K m)] (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q)
    {a : ℝ} (ha : Tendsto (fun m : ℕ => log (Nat.card (K m))/log m) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => log ((rank (K m) p q m:ℝ)-(p+q:ℝ)*m)/log m)
      atTop (𝓝 (max ((1:ℝ)-1/((p*q-1:ℕ):ℝ)) (1-a))) := by
  let e := (1:ℝ)-1/((p*q-1:ℕ):ℝ)
  have h := (log_excess_uniform K hp hq hs).add ((tendsto_const_nhds (x:=e)).max
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ha))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  have h₀ : (1:ℝ) < m := by exact_mod_cast hm
  have h₁ := log_pos h₀
  have h₂ : (0:ℝ) < Nat.card (K m) := Nat.cast_pos.mpr Nat.card_pos
  have hx : 0 < (m:ℝ)^e := by positivity
  have hy : 0 < (m:ℝ)/Nat.card (K m) := by positivity
  have hl {x y : ℝ} (h : 0 < x) (h' : 0 < y) : log (max x y) = max (log x) (log y) := by
    rcases le_total x y with u|u
    · rw [max_eq_right u,max_eq_right (log_le_log h u)]
    · rw [max_eq_left u,max_eq_left (log_le_log h' u)]
  have he : log (max ((m:ℝ)^e) ((m:ℝ)/Nat.card (K m)))/log m =
      max e (1-log (Nat.card (K m))/log m) := by
    rw [hl hx hy,← max_div_div_right h₁.le,log_rpow (by positivity),
      log_div (by positivity) h₂.ne',sub_div,div_self h₁.ne',mul_div_cancel_right₀ _ h₁.ne']
  dsimp only [e] at he ⊢
  rw [he,sub_add_cancel]

theorem log_excess_infinite (L : Type*) [Field L] [Infinite L]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    Tendsto (fun m : ℕ => log ((rank L p q m:ℝ)-(p+q:ℝ)*m)/log m)
      atTop (𝓝 ((1:ℝ)-1/((p*q-1:ℕ):ℝ))) := by
  let e := (1:ℝ)-1/((p*q-1:ℕ):ℝ)
  have h := (log_excess_uniform (fun _ => L) hp hq hs).add (tendsto_const_nhds (x:=e))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  have h₁ := log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have he : log (max ((m:ℝ)^e) ((m:ℝ)/Nat.card L))/log m = e := by
    rw [Nat.card_eq_zero_of_infinite,Nat.cast_zero,div_zero,max_eq_left (by positivity),
      log_rpow (by positivity),mul_div_cancel_right₀ _ h₁.ne']
  dsimp only [e] at he ⊢
  rw [he,sub_add_cancel]

end MMField
