module

public import MMField.FixedGap
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Extracting the real exponent from an integer dimension bound.
This part is independent of the construction of the jet representation. -/

noncomputable section
namespace MMField
open Filter Asymptotics

def PowerBound (K : Type*) [Field K] (p q B : ℕ) :=
  ∀ m n : ℕ, rank K p q m < (n+1)^(p*q-1) →
    m ≤ B*(p*q)^6*n*(rank K p q m - (p+q)*m)

namespace PowerBound
variable {K : Type*} [Field K] {p q m B : ℕ}

theorem extract {d c : ℕ} (hd : 0 < d) (hc : p*q ≤ 2^d)
    (hb : (p+q)*m ≤ rank K p q m) (hm : 0 < m)
    (h : ∀ n : ℕ, rank K p q m < (n+1)^d → m ≤ c*n*(rank K p q m - (p+q)*m)) :
    (m:ℝ) ^ ((1:ℝ)-1/(d:ℝ)) ≤
      2*c*((rank K p q m:ℝ)-(p+q:ℝ)*m) := by
  let x := (m:ℝ) ^ (1 / (d:ℝ))
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hx : 0 < x := Real.rpow_pos_of_pos hm' _
  have hxpow : x^d = m := by
    unfold x
    rw [one_div,Real.rpow_inv_natCast_pow hm'.le hd.ne']
  let n := ⌊2*x⌋₊
  have hn : (n:ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  have he : rank K p q m < (n+1)^d := by
    refine (rank_le_naive K p q m).trans_lt ((Nat.mul_le_mul_right _ hc).trans_lt ?_)
    have ht : 2*x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have ht' := pow_lt_pow_left₀ ht (by positivity) hd.ne'
    rw [mul_pow,hxpow] at ht'
    exact_mod_cast ht'
  have hh := Nat.cast_le (α := ℝ) |>.mpr (h n he)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_mul,Nat.cast_add] at hh
  have h₀ : 0 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := sub_nonneg.mpr (by exact_mod_cast hb)
  rw [Real.rpow_sub hm',Real.rpow_one,div_le_iff₀ hx]
  apply hh.trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) h₀).trans ?_
  unfold x
  exact le_of_eq (by ring)

theorem power (h : PowerBound K p q B) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) :
    (m:ℝ) ^ ((1:ℝ)-1/((p*q-1:ℕ):ℝ)) ≤
      2*B*((p:ℝ)*q)^6*((rank K p q m:ℝ)-(p+q:ℝ)*m) := by
  have hd : 0 < p*q-1 := by have := Nat.mul_le_mul hp hq; omega
  have hc : p*q ≤ 2^(p*q-1) := by
    have := Nat.lt_two_pow_self (n:=p*q-1)
    omega
  have he := extract hd hc (rank_baseline K hp hq hs m) hm (h m)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,← mul_assoc] at he
  exact he

theorem lower (h : PowerBound K p q B) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) :
    ((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K) /
        ((2*B+14)*((p:ℝ)*q)^6) ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := by
  have hb := rank_baseline K hp hq hs m
  have h₀ : 0 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := sub_nonneg.mpr (by exact_mod_cast hb)
  have hc : (1:ℝ) ≤ ((p:ℝ)*q)^6 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ p*q from Nat.mul_pos (by omega) (by omega)))
  have he : (m:ℝ)/Nat.card K ≤ 14*((rank K p q m:ℝ)-(p+q:ℝ)*m) := by
    cases finite_or_infinite K with
    | inr hi =>
      rw [Nat.card_eq_zero_of_infinite,Nat.cast_zero,div_zero]
      exact mul_nonneg (by norm_num) h₀
    | inl hf =>
      have hh := Nat.cast_le (α:=ℝ) |>.mpr (finite_linear K hp hq hs m)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_mul,
        Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat] at hh
      have ha : (0:ℝ) < Nat.card K := Nat.cast_pos.mpr Nat.card_pos
      rw [div_le_iff₀ ha]
      nlinarith only [hh,mul_nonneg ha.le h₀]
  have ht := h.power hp hq hs hm
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [ht,he,mul_le_mul_of_nonneg_right hc h₀]

theorem theta (h : PowerBound K p q B) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K) := by
  constructor
  · apply IsBigO.of_bound ((q:ℝ)*((p*q-1:ℕ):ℝ))
    filter_upwards [eventually_gt_atTop 0] with m hm
    have he : 0 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m :=
      sub_nonneg.mpr (by exact_mod_cast rank_baseline K hp hq hs m)
    rw [Real.norm_of_nonneg he,Real.norm_of_nonneg (by positivity)]
    exact rank_remainder_upper K hp hq hs hm
  · apply IsBigO.of_bound ((2*B+14)*((p:ℝ)*q)^6)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have he : 0 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m :=
      sub_nonneg.mpr (by exact_mod_cast rank_baseline K hp hq hs m)
    rw [Real.norm_of_nonneg he,Real.norm_of_nonneg (by positivity),mul_comm ((2*(B:ℝ)+14)*((p:ℝ)*q)^6)]
    exact (div_le_iff₀ (by positivity)).mp (h.lower hp hq hs hm)

theorem unbounded (h : PowerBound K p q B) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    Tendsto (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) atTop atTop := by
  have hd : (1:ℝ) < ((p*q-1:ℕ):ℝ) := by
    exact_mod_cast (show 1 < p*q-1 by have := Nat.mul_le_mul hp hq; omega)
  have he : (0:ℝ) < 1-1/((p*q-1:ℕ):ℝ) := by
    rw [sub_pos,div_lt_one (by linarith)]
    exact hd
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (show (0:ℝ) < (2*B+14)*((p:ℝ)*q)^6 by positivity))
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)).trans (h.lower hp hq hs hm)

end PowerBound
end MMField
