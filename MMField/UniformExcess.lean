module

public import MMField.FourPower
public import MMField.Power
public import MMField.Strict

@[expose] public section

/-! A common quantitative divergence theorem. The threshold may be
chosen before the field and the two other dimensions are specified. -/

noncomputable section
namespace MMField
open Filter

variable (K : Type*) [Field K] {p q m : ℕ}

private theorem square_uniform (hm : 0 < m) :
    (m:ℝ)^((2:ℝ)/3) / 2000000 ≤ (rank K 3 3 m:ℝ)-6*m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases le_total (m:ℝ) ((2:ℝ)^30) with h|h
  · have hh : (1:ℝ) ≤ (rank K 3 3 m:ℝ)-6*m := by
      have hh : 1+6*m ≤ rank K 3 3 m := by
        have := rank_strict_baseline K (by decide : 2 ≤ 3) (by decide : 2 ≤ 3)
          (by decide) hm
        omega
      rw [le_sub_iff_add_le]
      exact_mod_cast hh
    refine le_trans ?_ hh
    have hu := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 2/3)
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
      show ((30:ℕ):ℝ)*(2/3) = ((20:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hu
    rw [div_le_iff₀ (by norm_num)]
    exact hu.trans (by norm_num)
  · have hh := rank_remainder_lower K (by decide : 3 ≤ 3) (by decide : 3 ≤ 3) hm
    norm_num at hh
    have hu := Real.rpow_le_rpow (by norm_num) h (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
      show ((30:ℕ):ℝ)*(1/5) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hu
    have he := Real.rpow_le_rpow_of_exponent_le hm' (by norm_num : (2:ℝ)/3+1/5 ≤ 7/8)
    rw [Real.rpow_add (by positivity)] at he
    have hz : (0:ℝ) ≤ (m:ℝ)/Nat.card K := by positivity
    have hv : (0:ℝ) ≤ (m:ℝ) ^ ((2:ℝ)/3) := by positivity
    norm_num at hu
    linarith only [hh,hz,he,hv,mul_le_mul_of_nonneg_left hu hv]

private theorem long_uniform (hp : 4 ≤ p) (hq : 2 ≤ q) (hm : 0 < m) :
    (m:ℝ)^((2:ℝ)/3) / 2000000 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := by
  have h : 6*m ≤ rank K 4 2 m :=
    rank_baseline K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide) _
  have hb := rank_baseline K (show 2 ≤ p by omega) hq (by omega) m
  have he := excess_mono K (by decide : 0 < 4) (by decide : 0 < 2) hp hq m
  have hh : rank K 4 2 m + (p+q)*m ≤ rank K p q m + 6*m := by omega
  apply (rank_four_power K hm).trans
  have hr : (rank K 4 2 m:ℝ)+(p+q:ℝ)*m ≤ (rank K p q m:ℝ)+6*m := by exact_mod_cast hh
  linarith only [hr]

theorem rank_uniform_excess (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    (m:ℝ)^((2:ℝ)/3) / 2000000 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := by
  by_cases h : 4 ≤ p
  · exact long_uniform K h hq hm
  by_cases h' : 4 ≤ q
  · rw [rank_swap_first,add_comm (p:ℝ)]
    exact long_uniform K h' hp hm
  obtain rfl : p = 3 := by omega
  obtain rfl : q = 3 := by omega
  norm_num
  exact square_uniform K hm

theorem tendsto_excess_all (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    Tendsto (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (show (0:ℝ) < 2000000 by norm_num))
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact rank_uniform_excess K hp hq hs hm

theorem uniform_excess (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L : Type*) [Field L] (p q : ℕ),
      2 ≤ p → 2 ≤ q → 6 ≤ p+q → (p+q)*m+C < rank L p q m := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)^((2:ℝ)/3) / 2000000) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop (C:ℝ))] with m hm hc
  intro L _ p q hp hq hs
  have hh := lt_sub_iff_add_lt.mp (lt_of_lt_of_le hc (rank_uniform_excess L hp hq hs hm))
  rw [add_comm] at hh
  exact_mod_cast hh

end MMField
