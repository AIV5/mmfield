module

public import MMField.FrobeniusReturn
public import MMField.Deletion
public import MMField.Baseline

@[expose] public section

/-! A strictly positive linear correction over every finite field. The
order of the field enters through the return of a Frobenius power. -/

noncomputable section
namespace MMField
open Filter
open scoped Topology

variable (K : Type*) [Field K] [Finite K] {p q m : ℕ}

theorem finite_four_two (m : ℕ) :
    2*m ≤ (27*Nat.card K - 8) * (rank K 4 2 m - 6*m) := by
  let _ := Fintype.ofFinite K
  obtain ⟨N,h⟩ := (optimal K (2+1+1) (1+1) m).detects 0
  have hb : 6*m ≤ rank K 4 2 m := rank_baseline K (p:=4) (q:=2) (by decide) (by decide) (by decide) _
  have hs : Fintype.card K - 1 + 1 = Fintype.card K := Nat.sub_add_cancel Fintype.card_pos
  have he := N.finite_four (δ := rank K 4 2 m - 6*m) (Nat.add_sub_of_le hb).symm
    (s := Fintype.card K - 1) (by rw [hs]; exact h)
  rw [Nat.card_eq_fintype_card, show 27*Fintype.card K-8 = 27*(Fintype.card K-1)+19 by omega]
  exact he

theorem finite_three_three (m : ℕ) :
    3*m ≤ (16*Nat.card K - 7) * (rank K 3 3 m - 6*m) := by
  let _ := Fintype.ofFinite K
  obtain ⟨N,h⟩ := (optimal K (1+1+1) (2+1) m).detects 0
  have hb : 6*m ≤ rank K 3 3 m := rank_baseline K (p:=3) (q:=3) (by decide) (by decide) (by decide) _
  have hs : Fintype.card K - 1 + 1 = Fintype.card K := Nat.sub_add_cancel Fintype.card_pos
  have he := N.finite_three (δ := rank K 3 3 m - 6*m) (Nat.add_sub_of_le hb).symm
    (s := Fintype.card K - 1) (by rw [hs]; exact h)
  rw [Nat.card_eq_fintype_card, show 16*Fintype.card K-7 = 16*(Fintype.card K-1)+9 by omega]
  exact he

section Extension
omit [Finite K] in
theorem excess_mono {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : a ≤ p) (hq : b ≤ q) (m : ℕ) :
    rank K a b m - (a+b)*m ≤ rank K p q m - (p+q)*m := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hr := rank_delete K ha b v m
  have hs := rank_delete_left K a u (show 0 < b+v by omega) m
  simp only [Nat.add_mul]
  omega

theorem rank_finite_two (hp : 4 ≤ p) (m : ℕ) :
    2*m ≤ (27*Nat.card K - 8) * (rank K p 2 m - (p+2)*m) :=
  (finite_four_two K m).trans (Nat.mul_le_mul_left _
    (excess_mono K (by decide) (by decide) hp le_rfl m))

theorem rank_finite_many (hp : 3 ≤ p) (hq : 3 ≤ q) (m : ℕ) :
    3*m ≤ (16*Nat.card K - 7) * (rank K p q m - (p+q)*m) :=
  (finite_three_three K m).trans (Nat.mul_le_mul_left _
    (excess_mono K (by decide) (by decide) hp hq m))

omit [Finite K] in
theorem slope_from_cost {a b : ℕ} (hb : 0 < b)
    (h : ∀ m, a*m ≤ b * (rank K p q m - (p+q)*m))
    (hbase : ∀ m, (p+q)*m ≤ rank K p q m) :
    (p:ℝ) + q + (a:ℝ)/b ≤ slope K p q := by
  rw [le_slope_iff]
  intro m _
  have hc := (Nat.cast_le (α := ℝ)).mpr (h m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (hbase m), Nat.cast_mul,Nat.cast_add] at hc
  rw [add_mul,div_mul_eq_mul_div,add_comm _ (_ / _),← le_sub_iff_add_le,
    div_le_iff₀ (Nat.cast_pos.mpr hb),mul_comm _ (b:ℝ)]
  exact hc

theorem slope_finite_two (hp : 4 ≤ p) :
    (p:ℝ)+2+2/(27*(Nat.card K:ℝ)-8) ≤ slope K p 2 := by
  have : 0 < Nat.card K := Nat.card_pos
  have he := slope_from_cost K (by omega) (rank_finite_two K hp)
    (rank_baseline K (by omega) (by decide) (by omega))
  rw [Nat.cast_sub (by omega)] at he
  norm_num at he
  exact he

theorem slope_finite_many (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (p:ℝ)+q+3/(16*(Nat.card K:ℝ)-7) ≤ slope K p q := by
  have : 0 < Nat.card K := Nat.card_pos
  have he := slope_from_cost K (by omega) (rank_finite_many K hp hq)
    (rank_baseline K (by omega) (by omega) (by omega))
  rw [Nat.cast_sub (by omega)] at he
  norm_num at he
  exact he

end Extension

/-- All orientations, with no assumption that the first dimension is larger. -/
theorem slope_finite_strict (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    (p:ℝ)+q < slope K p q := by
  have hK : 1 ≤ (Nat.card K : ℝ) := by exact_mod_cast (Nat.card_pos (α := K))
  by_cases h : q = 2
  · subst q
    push_cast
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (by norm_num) (by linarith)))
      (slope_finite_two K (by omega))
  by_cases h' : p = 2
  · subst p
    rw [add_comm,slope_swap]
    push_cast
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (by norm_num) (by linarith)))
      (slope_finite_two K (by omega))
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (by norm_num) (by linarith)))
    (slope_finite_many K (by omega) (by omega))

/-- Fix the two short dimensions. The comparison field may have a
completely different characteristic. -/
theorem fixed_pair_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (C : ℕ)
    (L : Type*) [Field L] [Infinite L] :
    ∀ᶠ m : ℕ in atTop, rank L p q m + C < rank K p q m := by
  have hz : Tendsto (fun m : ℕ => (C:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (tendsto_ratio L p q).add hz
  rw [add_zero, slope_infinite L hp hq hs] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (slope_finite_strict K hp hq hs)),
    eventually_gt_atTop 0] with m he hm
  have he' : (rank L p q m : ℝ)/m + (C:ℝ)/m < (rank K p q m : ℝ)/m :=
    lt_of_lt_of_le he (slope_le_ratio K p q hm)
  rw [← add_div,div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hm)] at he'
  exact_mod_cast he'

end MMField
