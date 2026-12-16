module

public import MMField.SharpPower
public import Mathlib.Algebra.Field.ULift

@[expose] public section

/-! The largest possible exponent of a field- and dimension-independent
power lower bound. Only (4,2) and (3,3) are needed for uniformity. -/

noncomputable section
namespace MMField
open Filter

variable (K : Type*) [Field K] {p q m : ℕ}

private theorem from_four (hp : 4 ≤ p) (hq : 2 ≤ q) (hm : 0 < m) :
    (m:ℝ)^((6:ℝ)/7) / 1000000000000000 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := by
  have h : 6*m ≤ rank K 4 2 m :=
    rank_baseline K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide) _
  have hb := rank_baseline K (show 2 ≤ p by omega) hq (by omega) m
  have he := excess_mono K (by decide : 0 < 4) (by decide : 0 < 2) hp hq m
  have hh : rank K 4 2 m + (p+q)*m ≤ rank K p q m + 6*m := by omega
  apply (rank_four_sharp K hm).trans
  have hr : (rank K 4 2 m:ℝ)+(p+q:ℝ)*m ≤ (rank K p q m:ℝ)+6*m := by exact_mod_cast hh
  linarith only [hr]

theorem rank_uniform_sharp (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    (m:ℝ)^((6:ℝ)/7) / 1000000000000000 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := by
  by_cases h : 4 ≤ p
  · exact from_four K h hq hm
  by_cases h' : 4 ≤ q
  · rw [rank_swap_first,add_comm (p:ℝ)]
    exact from_four K h' hp hm
  obtain rfl : p = 3 := by omega
  obtain rfl : q = 3 := by omega
  have h₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he := Real.rpow_le_rpow_of_exponent_le h₀ (by norm_num : (6:ℝ)/7 ≤ 7/8)
  have hl := rank_remainder_lower K (by decide : 3 ≤ 3) (by decide : 3 ≤ 3) hm
  have hh : (0:ℝ) ≤ (m:ℝ)^((6:ℝ)/7) := by positivity
  have hg : (0:ℝ) ≤ (m:ℝ)/Nat.card K := by positivity
  norm_num at hl ⊢
  linarith only [he,hl,hh,hg]

theorem rank_four_upper [Infinite K] (hm : 0 < m) :
    (rank K 4 2 m:ℝ)-6*m ≤ 14*(m:ℝ)^((6:ℝ)/7) := by
  have hu := rank_remainder_upper K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide) hm
  norm_num [Nat.card_eq_zero_of_infinite] at hu
  exact sub_le_iff_le_add.mpr hu

theorem four_forces_exponent [Infinite K] {a c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^a ≤ (rank K 4 2 m:ℝ)-6*m) : a ≤ 6/7 := by
  by_contra! h'
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h')).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m,hm,hl,hu⟩ := ((eventually_gt_atTop 0).and
    (h.and (ht.eventually (eventually_gt_atTop (14/c))))).exists
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change 14/c < (m:ℝ)^(a-6/7) at hu
  rw [Real.rpow_sub hm',div_lt_div_iff₀ hc (by positivity)] at hu
  linarith only [hu,hl,rank_four_upper K hm]

universe u

theorem uniform_exponent_iff (a : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ (L : Type u) [Field L] (p q : ℕ),
      2 ≤ p → 2 ≤ q → 6 ≤ p+q → c*(m:ℝ)^a ≤ (rank L p q m:ℝ)-(p+q:ℝ)*m) ↔
      a ≤ 6/7 := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine four_forces_exponent (ULift.{u} ℚ) hc ?_
    filter_upwards [h] with m hm
    have hh := hm (ULift.{u} ℚ) 4 2 (by decide) (by decide) (by decide)
    norm_num at hh
    exact hh
  · intro ha
    refine ⟨1/1000000000000000,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    intro L _ p q hp hq hs
    have hu := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ m by exact_mod_cast hm) ha
    refine le_trans ?_ (rank_uniform_sharp L hp hq hs hm)
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hu (by norm_num)

end MMField
