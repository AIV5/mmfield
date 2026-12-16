module

public import MMField.PowerLimit
public import MMField.SquareBudget

@[expose] public section

/-! The second order term when both fixed dimensions are at least
three. All field dependence is explicit, including in the constants. -/

noncomputable section
namespace MMField
open Filter Asymptotics
variable (K : Type*) [Field K] {p q m : ℕ}

theorem rank_power_bound_sorted (hp : 3 ≤ p) (hq : 3 ≤ q) (hle : q ≤ p) :
    PowerBound K p q 65 := by
  intro m n hsize
  by_cases h : 4 ≤ p
  · exact rank_power_budget K h hq hle hsize
  obtain rfl : p = 3 := by omega
  obtain rfl : q = 3 := by omega
  have hb := rank_baseline K (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) (by decide) m
  exact (optimal K 3 3 m).square_budget (Nat.add_sub_of_le hb).symm hsize

theorem rank_power_bound (hp : 3 ≤ p) (hq : 3 ≤ q) : PowerBound K p q 65 := by
  rcases le_total q p with h|h
  · exact rank_power_bound_sorted K hp hq h
  · intro m n hsize
    rw [rank_swap_first, Nat.mul_comm p q] at hsize
    rw [rank_swap_first, Nat.mul_comm p q, Nat.add_comm p q]
    exact rank_power_bound_sorted K hq hp h m n hsize

theorem rank_remainder_lower (hp : 3 ≤ p) (hq : 3 ≤ q) (hm : 0 < m) :
    ((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K) /
      (144*((p:ℝ)*q)^6) ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m := by
  have h := (rank_power_bound K hp hq).lower (by omega) (by omega) (by omega) hm
  norm_num at h ⊢
  exact h

theorem rank_remainder_bounds (hp : 3 ≤ p) (hq : 3 ≤ q) (hm : 0 < m) :
    let a := (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K
    let e := (rank K p q m:ℝ)-(p+q:ℝ)*m
    a / (144*((p:ℝ)*q)^6) ≤ e ∧ e ≤ (min p q:ℕ)*((p*q-1:ℕ):ℝ)*a := by
  refine ⟨rank_remainder_lower K hp hq hm,?_⟩
  rcases le_total q p with h|h
  · rw [min_eq_right h]
    exact rank_remainder_upper K (by omega) (by omega) (by omega) hm
  · rw [min_eq_left h,rank_swap_first,add_comm (p:ℝ) q,Nat.mul_comm p q]
    exact rank_remainder_upper K (by omega) (by omega) (by omega) hm

theorem rank_remainder_theta (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ)) + (m:ℝ)/Nat.card K) :=
  (rank_power_bound K hp hq).theta (by omega) (by omega) (by omega)

theorem rank_remainder_infinite [Infinite K] (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))) := by
  simpa only [Nat.card_eq_zero_of_infinite,Nat.cast_zero,div_zero,add_zero] using
    rank_remainder_theta K hp hq

theorem tendsto_excess (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Tendsto (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) atTop atTop :=
  (rank_power_bound K hp hq).unbounded (by omega) (by omega) (by omega)

end MMField
