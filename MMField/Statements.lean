module

public import MMField.Recovery
public import MMField.RemainderUpper

@[expose] public section

/-! Reader-facing forms of the estimates. -/
namespace MMField

open Module

variable (K : Type*) [Field K]

theorem rank_basic {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (m : ℕ) :
    (p+q-1)*m ≤ rank K p q m := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨S⟩ := ((optimal K (p+1) (k+1) m).baseChange
    (algebraMap K (AlgebraicClosure K))).scheme
  obtain ⟨N⟩ := S.normalize (Function.Embedding.refl (Fin p))
  have he := N.dim
  rw [show (p+1) + (k+1) - 1 = k + (p+1) by omega, Nat.add_mul]
  change k*m+(p+1)*m ≤ rank K (p+1) (k+1) m
  omega

omit [Field K] in
theorem scale_eq_rpow {p : ℕ} (hp : 0 < p) :
    scale K p = (p:ℝ) ^ (1 / (Nat.card K : ℝ)) := by
  rw [scale, Real.rpow_def_of_pos (Nat.cast_pos.mpr hp), mul_one_div]

theorem rank_uniform_lower {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (p:ℝ) ^ (1 / (Nat.card K : ℝ)) ≤ (rank K p 2 m : ℝ) / m - p := by
  rw [← scale_eq_rpow K hp]
  cases finite_or_infinite K with
  | inl hf =>
    let _ := Fintype.ofFinite K
    have hu := slope_ge_output K p 2 (by decide)
    have h₁ := (scale_pow K hp).le.trans (slope_power_lower K hp)
    apply le_trans _ (sub_le_sub (slope_le_ratio K p 2 hm) (le_refl (p:ℝ)))
    by_contra! h
    exact (not_lt_of_ge h₁) (pow_lt_pow_left₀ h (sub_nonneg.mpr hu) Fintype.card_ne_zero)
  | inr hi =>
    rw [scale, Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero, Real.exp_zero,
      le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.mpr hm)]
    have he := rank_basic K hp (show 0 < 2 by decide) m
    rw [show p+2-1=1+p by omega] at he
    exact_mod_cast he

theorem rank_uniform_upper {p m : ℕ} (hp : 0 < p) (hm : 16^p ≤ m) :
    (rank K p 2 m : ℝ) / m - p ≤ 3 * (p:ℝ) ^ (1 / (Nat.card K : ℝ)) + 7 := by
  have hm' : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (16:ℕ))) hm
  rw [← scale_eq_rpow K hp,sub_le_iff_le_add,div_le_iff₀ (Nat.cast_pos.mpr hm')]
  exact (scale_upper K hp hm).trans (le_of_eq (by ring))

theorem rank_sandwich {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    0 ≤ (rank K p q m : ℝ) - (p+q : ℝ)*m ∧
    (rank K p q m : ℝ) - (p+q : ℝ)*m ≤
    q * ((p*q-1:ℕ):ℝ) *
      ((m:ℝ) ^ ((1:ℝ) - 1 / ((p*q-1:ℕ):ℝ)) + (m:ℝ)/(Nat.card K:ℝ)) :=
  ⟨sub_nonneg.mpr (by exact_mod_cast rank_baseline K hp hq hs m),
    rank_remainder_upper K hp hq hs hm⟩

end MMField
