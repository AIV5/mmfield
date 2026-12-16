module

public import MMField.Example
public import MMField.Upper

@[expose] public section

/-!
Comparison theorems using the ordinary interpolation algorithm.
The gap estimates compare the actual ranks, with no auxiliary bounds as hypotheses.
-/

noncomputable section
namespace MMField

open Filter
open scoped Topology

theorem slope_power_lower (K : Type*) [Field K] [Fintype K] {p : ℕ} (hp : 0 < p) :
    (p : ℝ) ≤ (slope K p 2 - p) ^ Fintype.card K := by
  apply ge_of_tendsto (((tendsto_ratio K p 2).sub (tendsto_const_nhds (x := (p:ℝ)))).pow (Fintype.card K))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  obtain ⟨a,hr,ha⟩ := rank_power_lower K hp hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  change (p:ℝ) ≤ ((rank K p 2 m : ℝ) / m - p) ^ Fintype.card K
  rw [hr, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hm'.ne',
    add_sub_cancel_left, div_pow, le_div_iff₀ (pow_pos hm' _)]
  exact_mod_cast ha

theorem slope_gap_two (K L : Type*) [Field K] [Field L] [Fintype K]
    (hK : Fintype.card K = 2) (hL : (50 : Cardinal) ≤ Cardinal.mk L) :
    slope L 6 2 + (9:ℝ)/1000 ≤ slope K 6 2 := by
  have hlo := slope_power_lower K (p := 6) (by decide)
  rw [hK] at hlo
  have hhi := slope_layer L (p:=6) (q:=2) (h:=11) (D:=49) (by decide) (by exact_mod_cast hL)
  have hn := slope_ge_output K 6 2 (by decide)
  norm_num at hlo hhi hn
  have h : (2449:ℝ)/1000 ≤ slope K 6 2 - 6 := by
    by_contra! h
    nlinarith
  linarith

theorem same_characteristic_slope :
    slope (GaloisField 2 6) 6 2 + (9:ℝ)/1000 ≤ slope (ZMod 2) 6 2 := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  refine slope_gap_two _ _ (ZMod.card 2) ?_
  rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  norm_num

/-- A fixed format for every finite K against every sufficiently large L.
The width can be repeated to give any prescribed gap. -/
theorem gap_large_fields (K L : Type*) [Field K] [Field L] [Fintype K] {p h : ℕ}
    (hp : p = 4 ^ Fintype.card K) (hh : p*2 = h+1)
    (hL : ((2*h+1 : ℕ) : Cardinal) ≤ Cardinal.mk L) (n : ℕ) :
    rank L p 2 (n * (2*h+h).choose h) + n * (2*h+h).choose h ≤
      rank K p 2 (n * (2*h+h).choose h) := by
  let w := (2*h+h).choose h
  have hu : rank L p 2 w ≤ (p+3)*w := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*h+1 by omega)
    refine (layer_ratio L hh hL).trans ?_
    rw [Nat.mul_right_comm (p+3) w]
    apply Nat.mul_le_mul_right
    nlinarith
  have hr : rank L p 2 (n*w) ≤ (p+3)*(n*w) := by
    refine (rank_repeat L p 2 w n).trans ((Nat.mul_le_mul_left n hu).trans ?_)
    rw [Nat.mul_left_comm]
  change rank L p 2 (n*w) + n*w ≤ rank K p 2 (n*w)
  by_cases hm : n*w = 0
  · simp [hm]
  obtain ⟨a,he,ha⟩ := rank_power_lower K (show 0 < p by omega) (Nat.pos_of_ne_zero hm)
  rw [hp, ← Nat.mul_pow] at ha
  have hlo : 4*(n*w) ≤ a := (Nat.pow_le_pow_iff_left Fintype.card_ne_zero).mp ha
  rw [Nat.add_mul] at hr
  omega

end MMField
