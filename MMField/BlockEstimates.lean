module

public import MMField.BlockPower
public import MMField.Statements

@[expose] public section

/-! Free block size in the lower bound. The upper bound uses the first
degree where the ratio of successive truncated layers drops to x. The
new threshold has no additive slack, since the width may depend on K. -/

noncomputable section
namespace MMField

variable (K : Type*) [Field K] {p q k m : ℕ}

private theorem lower_even [Fintype K] (hp : 0 < p) (hk : 0 < k) (hm : 0 < m) :
    ((p:ℝ) + k * ((p:ℝ)/k) ^ (1 / (Nat.card K : ℝ))) * m ≤
      rank K p (k+k) m := by
  obtain ⟨d,hd,hpow⟩ := rank_block_power K hp hk hm
  let x := ((p:ℝ)/k) ^ (1 / (Nat.card K : ℝ))
  have he : x^(Fintype.card K) = (p:ℝ)/k := by
    unfold x
    rw [Nat.card_eq_fintype_card, one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero
  have hh : (x * (k*m:ℝ))^Fintype.card K ≤ (d:ℝ)^Fintype.card K := by
    rw [mul_pow, he, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hk), mul_comm _ (k:ℝ)]
    exact_mod_cast hpow
  have hx : x * (k*m:ℝ) ≤ d := by
    by_contra! h
    exact (not_lt_of_ge hh) (pow_lt_pow_left₀ h (Nat.cast_nonneg d) Fintype.card_ne_zero)
  rw [hd, Nat.cast_add, Nat.cast_mul, add_mul]
  exact add_le_add le_rfl (by rw [mul_comm (k:ℝ), mul_assoc]; exact hx)

/-- Every 1 ≤ k ≤ q/2 works at every width, with 1/Nat.card K = 0 over
infinite fields. The subtraction q - 2*k is taken in the naturals. -/
theorem rank_block_lower (hp : 0 < p) (hk : 0 < k) (hq : 2*k ≤ q) (m : ℕ) :
    ((p:ℝ) + (q-2*k:ℕ) + k * ((p:ℝ)/k) ^ (1 / (Nat.card K : ℝ))) * m ≤
      rank K p q m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hq' : k+k+(q-2*k) = q := by omega
  have hr := rank_delete K hp (k+k) (q-2*k) m
  rw [hq'] at hr
  have hl : ((p:ℝ) + k * ((p:ℝ)/k) ^ (1 / (Nat.card K : ℝ))) * m ≤
      rank K p (k+k) m := by
    cases finite_or_infinite K with
    | inl hf =>
      let _ := Fintype.ofFinite K
      exact lower_even K hp hk hm
    | inr hi =>
      rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero, Real.rpow_zero, mul_one]
      exact_mod_cast (Nat.mul_le_mul_right m (show p+k ≤ p+(k+k)-1 by omega)).trans
        (rank_basic K hp (by omega) m)
  have hc := (Nat.cast_le (α := ℝ)).mpr hr
  rw [Nat.cast_add, Nat.cast_mul] at hc
  linarith only [hl,hc]

theorem slope_block_lower (hp : 0 < p) (hk : 0 < k) (hq : 2*k ≤ q) :
    (p:ℝ) + (q-2*k:ℕ) + k * ((p:ℝ)/k) ^ (1 / (Nat.card K : ℝ)) ≤ slope K p q :=
  (le_slope_iff K p q _).mpr fun m _ => rank_block_lower K hp hk hq m

namespace Cut

theorem layer_cap (Q h d : ℕ) : (layerSet Q h d).card ≤ Q^(h+1) := by
  let f : (layerSet Q h d) → Fin (h+1) → Fin Q :=
    fun w i => ⟨w.val i, (mem_layer.mp w.property).2 i⟩
  have hi : Function.Injective f := by
    intro w w' he
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hi

theorem first_ratio (Q h : ℕ) (hQ : 2 ≤ Q) {x : ℝ} (hx : 1 ≤ x) :
    ∃ d : ℕ, 0 < (layerSet Q h d).card ∧
      ((layerSet Q h (d+1)).card : ℝ) ≤ x * (layerSet Q h d).card ∧
      ∀ j ≤ d, x^j * (layerSet Q h (d-j)).card ≤ ((layerSet Q h d).card : ℝ) := by
  classical
  let a := fun i => (layerSet Q h i).card
  let P := fun i => (a (i+1) : ℝ) ≤ x * a i
  have hlast : ∃ i, P i := by
    have hz : layerSet Q h ((h+1)*Q+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hd,hb⟩ := mem_layer.mp hw
      have he := (Layers.degree_eq w).trans hd
      rw [Finsupp.degree_eq_sum] at he
      simp only [Layers.exponent_apply] at he
      have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hb i).le
      rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hu
      omega
    refine ⟨(h+1)*Q,?_⟩
    unfold P a
    rw [hz, Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let d := Nat.find hlast
  have hprev (k : ℕ) (hk : k < d) : x * (a k : ℝ) < a (k+1) :=
    lt_of_not_ge (Nat.find_min hlast hk)
  have hd : 0 < a d := by
    by_cases hz : d = 0
    · simp [a,hz,layer_zero (show 0 < Q by omega)]
    have ht := hprev (d-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht
    exact Nat.cast_pos.mp (lt_of_le_of_lt (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ht)
  refine ⟨d,hd,Nat.find_spec hlast,?_⟩
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := hprev (d-(j+1)) (by omega)
    rw [show d-(j+1)+1 = d-j by omega] at ht
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht.le (pow_nonneg (by linarith : 0 ≤ x) _)).trans
      (ih (by omega))

theorem sharp_block (K : Type) [Field K] [Fintype K] (hp : 0 < p) (hq : 0 < q)
    {x : ℝ} (hx : 1 ≤ x) (hpx : (p:ℝ) = q*x^Fintype.card K) :
    ∃ w : ℕ, 0 < w ∧ w ≤ Fintype.card K ^ (p*q) ∧
      (rank K p q w : ℝ) ≤ (p+q*(2*x+1))*w := by
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp hq).ne'
  let Q := Fintype.card K
  let a := fun i => (layerSet Q h i).card
  have hQ : 2 ≤ Q := Fintype.one_lt_card
  obtain ⟨d,hw,hnext,hprev⟩ := first_ratio Q h hQ hx
  have hc : (p:ℝ) * (extra Q h d).card ≤ q * x * a d := by
    rw [extra]
    split
    · next ht =>
        have hg := hprev (Q-1) (by omega)
        rw [show d-(Q-1) = d+1-Q by omega] at hg
        have hpow : x^Q = x * x^(Q-1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Q)]
        rw [hpx, hpow, ← mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    · rw [Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Nat.cast_nonneg _)
  have h₂ : (extra Q h (d+1)).card ≤ a d :=
    (extra_cost (p := 0) hQ hx (by simp; positivity) hprev).2
  refine ⟨a d,hw,by rw [hh]; exact layer_cap _ _ _,?_⟩
  have ht : (rank K p q (a d) : ℝ) ≤
      p * ((a d : ℝ) + (extra Q h d).card) +
      q * ((a (d+1) : ℝ) + (extra Q h (d+1)).card) := by
    exact_mod_cast rank_two_layers K hh d
  change (a (d+1) : ℝ) ≤ x * a d at hnext
  have hb := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₂) (Nat.cast_nonneg q)
  have ha := mul_le_mul_of_nonneg_left hnext (Nat.cast_nonneg q)
  linarith only [ht,hc,hb,ha]

end Cut

/-- The measured width and cost of a single finite-field block. -/
theorem rank_block_witness [Finite K] (hq : 0 < q) (hp : q ≤ p) :
    ∃ w : ℕ, 0 < w ∧ w ≤ Nat.card K ^ (p*q) ∧
      (rank K p q w : ℝ) ≤
        (p+q*(2*((p:ℝ)/q) ^ (1 / (Nat.card K : ℝ))+1))*w := by
  let _ := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  let _ := e.field
  let x := ((p:ℝ)/q) ^ (1 / (Nat.card K : ℝ))
  have hq' := Nat.cast_pos (α := ℝ) |>.mpr hq
  have hx : 1 ≤ x := Real.one_le_rpow ((one_le_div hq').mpr (Nat.cast_le.mpr hp))
    (by positivity)
  have he : (p:ℝ) = q*x^Fintype.card (Fin (Fintype.card K)) := by
    unfold x
    rw [Fintype.card_fin, Nat.card_eq_fintype_card, one_div,
      Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero,
      mul_div_cancel₀ _ hq'.ne']
  obtain ⟨w,hw,hd,hr⟩ := Cut.sharp_block (Fin (Fintype.card K)) (hq.trans_le hp) hq hx he
  rw [rank_equiv e.ringEquiv] at hr
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hd
  exact ⟨w, hw, hd, hr⟩

theorem slope_block_upper (hq : 0 < q) (hp : q ≤ p) :
    slope K p q ≤ p+q*(2*((p:ℝ)/q) ^ (1 / (Nat.card K : ℝ))+1) := by
  cases finite_or_infinite K with
  | inl hf =>
    obtain ⟨w,hw,_,hr⟩ := rank_block_witness K hq hp
    exact (slope_le_ratio K p q hw).trans ((div_le_iff₀ (Nat.cast_pos.mpr hw)).mpr hr)
  | inr hi =>
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero, Real.rpow_zero]
    exact (slope_le_infinite K (hq.trans_le hp) hq).trans (by linarith [(Nat.cast_nonneg (α := ℝ) q)])

/-- For arbitrary widths one direct residual product suffices. -/
theorem rank_block_upper [Finite K] (hq : 0 < q) (hp : q ≤ p) (m : ℕ) :
    (rank K p q m : ℝ) ≤ (p+q*(2*((p:ℝ)/q) ^ (1 / (Nat.card K : ℝ))+1))*m +
      p*q*(Nat.card K : ℝ)^(p*q) := by
  obtain ⟨w,hw,hd,hr⟩ := rank_block_witness K hq hp
  let k := m / w
  let l := m % w
  have he : k*w+l = m := Nat.div_add_mod' _ _
  have hk : (k:ℝ) * w ≤ m := by exact_mod_cast (show k*w ≤ m by omega)
  have hl : (l:ℝ) ≤ (Nat.card K:ℝ)^(p*q) := by
    exact_mod_cast (Nat.mod_lt m hw).le.trans hd
  have hh : rank K p q m ≤ k*rank K p q w + p*q*l := by
    conv_lhs => rw [← he]
    exact (rank_subadditive K p q (k*w) l).trans
      (Nat.add_le_add (rank_repeat K p q w k) (rank_le_naive K p q l))
  have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at hh'
  refine hh'.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
  refine (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hk (by positivity)
end MMField
