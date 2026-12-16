module

public import MMField.MinorBound
public import MMField.Power

@[expose] public section

/-! Matching lower and upper powers for all fixed p,q ≥ 2 with
p+q ≥ 6. The estimates, including the field-size term, hold at
every positive width. -/

noncomputable section
namespace MMField
open Asymptotics Filter
variable (K : Type*) [Field K] {p q m : ℕ}

theorem rank_four_sharp (hm : 0 < m) :
    (m:ℝ)^((6:ℝ)/7) / 1000000000000000 ≤ (rank K 4 2 m:ℝ)-6*m := by
  have hb := rank_baseline K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide) m
  have he := PowerBound.extract (by decide : 0 < 7) (by decide : 4*2 ≤ 2^7)
    hb hm (c:=120099450000*8^4) (fun _ => rank_full_four K)
  have h₀ : (6:ℝ)*m ≤ rank K 4 2 m := by exact_mod_cast hb
  norm_num at he
  rw [div_le_iff₀ (by norm_num)]
  linarith only [he,h₀]

theorem rank_two_sharp (hp : 5 ≤ p) (hm : 0 < m) :
    (m:ℝ)^((1:ℝ)-1/((p*2-1:ℕ):ℝ)) / (200000*((p:ℝ)*2)^4) ≤
      (rank K p 2 m:ℝ)-(p+2:ℝ)*m := by
  have hc : p*2 ≤ 2^(p*2-1) := by
    have := Nat.lt_two_pow_self (n:=p*2-1)
    omega
  have he := PowerBound.extract (by omega) hc
    (rank_baseline K (by omega) (by decide) (by omega) m) hm (c:=100000*(p*2)^4)
    (fun _ => rank_full_many K hp)
  rw [div_le_iff₀ (by positivity),mul_comm (_-_)]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,← mul_assoc] at he
  norm_num at he ⊢
  exact he

theorem power_bound_two (hp : 4 ≤ p) : PowerBound K p 2 2000000000 := by
  intro m n hsize
  rcases hp.eq_or_lt with h|h
  · subst p
    have hh : 120099450000 * 8^4 ≤ 2000000000 * (4*2)^6 := by decide
    exact (rank_full_four K hsize).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hh))
  · have hh : 100000*(p*2)^4 ≤ 2000000000*(p*2)^6 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
    exact (rank_full_many K h hsize).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hh))

theorem power_bound_all (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    PowerBound K p q 2000000000 := by
  by_cases h : q = 2
  · subst q
    exact power_bound_two K (by omega)
  by_cases h' : p = 2
  · subst p
    intro m n hsize
    rw [rank_swap_first,Nat.mul_comm 2] at hsize
    rw [rank_swap_first,Nat.mul_comm 2,Nat.add_comm 2]
    exact power_bound_two K (by omega) m n hsize
  intro m n hsize
  exact (rank_power_bound K (by omega) (by omega) m n hsize).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

theorem rank_sharp_lower (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    ((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K) /
      (40*p*q:ℝ)^6 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := by
  have h := (power_bound_all K hp hq hs).lower hp hq hs hm
  have he : (0:ℝ) < (2*((2000000000:ℕ):ℝ)+14)*((p:ℝ)*q)^6 := by positivity
  have hl : (2*((2000000000:ℕ):ℝ)+14)*((p:ℝ)*q)^6 ≤ (40*p*q:ℝ)^6 := by
    rw [mul_assoc (40:ℝ),mul_pow (40:ℝ)]
    apply mul_le_mul_of_nonneg_right
    · norm_num
    positivity
  exact (div_le_div_of_nonneg_left (by positivity) he hl).trans h

theorem rank_sharp_bounds (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    let a := (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K
    let e := (rank K p q m:ℝ)-(p+q:ℝ)*m
    a / (40*p*q:ℝ)^6 ≤ e ∧ e ≤ (min p q:ℕ)*((p*q-1:ℕ):ℝ)*a := by
  refine ⟨rank_sharp_lower K hp hq hs hm,?_⟩
  rcases le_total q p with h|h
  · rw [min_eq_right h]
    exact rank_remainder_upper K hp hq hs hm
  · rw [min_eq_left h,rank_swap_first,add_comm (p:ℝ) q,Nat.mul_comm p q]
    exact rank_remainder_upper K hq hp (by omega) hm

theorem rank_sharp_theta (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K) :=
  (power_bound_all K hp hq hs).theta hp hq hs

theorem rank_sharp_infinite [Infinite K] (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))) := by
  simpa only [Nat.card_eq_zero_of_infinite,Nat.cast_zero,div_zero,add_zero] using
    rank_sharp_theta K hp hq hs

end MMField
