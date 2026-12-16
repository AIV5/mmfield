module

public import MMField.TwoLayers
public import MMField.LayerGrowth
public import MMField.Upper
public import Mathlib.Algebra.Field.TransferInstance
public import GapArithmetic

@[expose] public section

/-! A uniform two-column bound. Choose a width no larger than 8^p
and then use direct multiplication on the last incomplete block. -/

noncomputable section
namespace MMField.Cut

theorem extra_cost {d Q h p : ℕ} (hQ : 2 ≤ Q) {x : ℝ} (hx : 1 ≤ x)
    (hp : (p : ℝ) ≤ x^Q)
    (prev : ∀ j ≤ d, x^j * (layerSet Q h (d-j)).card ≤ ((layerSet Q h d).card : ℝ)) :
    (p:ℝ) * (extra Q h d).card ≤ x * (layerSet Q h d).card ∧
    (extra Q h (d+1)).card ≤ (layerSet Q h d).card := by
  constructor
  · rw [extra]
    split
    · next ht =>
        have hg := prev (Q-1) (by omega)
        rw [show d-(Q-1) = d+1-Q by omega] at hg
        have hpow : x^Q = x * x^(Q-1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Q)]
        apply (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans
        rw [hpow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hg (by linarith)
    · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  · rw [extra]
    split
    · next ht =>
        have hg := prev (Q-2) (by omega)
        rw [show d-(Q-2) = d+1+1-Q by omega] at hg
        exact Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hx)).trans hg)
    · simp

theorem width_bound {p d h : ℕ} (hh : p*2 = h+1) (hd : d ≤ p) :
    (d+h).choose h ≤ 8^p := by
  refine (Nat.choose_le_two_pow _ _).trans ?_
  rw [show 8 = 2^3 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem finite_block (K : Type) [Field K] [Fintype K] {p : ℕ} (hp : 0 < p)
    {x : ℝ} (hx : 1 ≤ x) (hpx : (p:ℝ) ≤ x^(Fintype.card K)) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 8^p ∧ (rank K p 2 w : ℝ) ≤ (p+3*x+6) * w := by
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (show p*2 ≠ 0 by omega)
  let Q := Fintype.card K
  let a := fun i => (layerSet Q h i).card
  have hQ : 2 ≤ Q := Fintype.one_lt_card
  have hr : a (p+1) * (p+1) ≤ a p * (p + 2*p) := by
    rw [show 2*p = h+1 by omega]
    exact weight_total Q h p
  obtain ⟨d,hd,hw,hnext,hprev⟩ := first_small a p (layer_zero (by omega) h) hr x hx
  obtain ⟨h₁,h₂⟩ := extra_cost (h:=h) (d:=d) hQ hx hpx hprev
  change (p:ℝ) * (extra Q h d).card ≤ x * a d at h₁
  have h₂' : ((extra Q h (d+1)).card : ℝ) ≤ a d := Nat.cast_le.mpr h₂
  refine ⟨a d,hw,(layer_bound Q h d).trans (width_bound hh hd),?_⟩
  have ht : (rank K p 2 (a d) : ℝ) ≤
      p * ((a d : ℝ) + (extra Q h d).card) +
      2 * ((a (d+1) : ℝ) + (extra Q h (d+1)).card) := by
    exact_mod_cast rank_two_layers K hh d
  linarith only [ht,h₁,h₂',hnext]

end MMField.Cut

namespace MMField

theorem block_finite (K : Type*) [Field K] [Fintype K] {p : ℕ} (hp : 0 < p)
    {x : ℝ} (hx : 1 ≤ x) (hpx : (p:ℝ) ≤ x^(Fintype.card K)) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 8^p ∧ (rank K p 2 w : ℝ) ≤ (p+3*x+6) * w := by
  let e := (Fintype.equivFin K).symm
  let _ := e.field
  have hc : Fintype.card (Fin (Fintype.card K)) = Fintype.card K := Fintype.card_fin _
  obtain ⟨w,hw,hd,hr⟩ := Cut.finite_block (Fin (Fintype.card K)) hp hx (by rwa [hc])
  rw [rank_equiv e.ringEquiv] at hr
  exact ⟨w,hw,hd,hr⟩

theorem block_infinite (K : Type*) [Field K] [Infinite K] {p : ℕ} (hp : 0 < p)
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 8^p ∧ (rank K p 2 w : ℝ) ≤ (p+3*x+6) * w := by
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (show p*2 ≠ 0 by omega)
  let w := (p+h).choose h
  have hk : ((p+1 : ℕ) : Cardinal) ≤ Cardinal.mk K :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk K)
  have he : rank K p 2 w ≤ (p+6)*w := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p)
    refine (layer_ratio K hh hk).trans ?_
    rw [Nat.mul_right_comm (p+6) w]
    apply Nat.mul_le_mul_right
    nlinarith
  refine ⟨w,Nat.choose_pos (by omega),Cut.width_bound hh le_rfl,?_⟩
  exact (show (rank K p 2 w : ℝ) ≤ (p+6 : ℝ)*w by exact_mod_cast he).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- For widths at least 16^p the residual block contributes at most one
extra scalar product per column of the whole matrix. -/
theorem fill_width (K : Type*) [Field K] {w p m : ℕ} (hm : 16^p ≤ m)
    (hw : 0 < w) (hsize : w ≤ 8^p) {x : ℝ} (hx : 1 ≤ x)
    (h : (rank K p 2 w : ℝ) ≤ (p+3*x+6)*w) :
    (rank K p 2 m : ℝ) ≤ (p+3*x+7)*m := by
  let k := m / w
  let l := m % w
  have he : k*w+l = m := Nat.div_add_mod' _ _
  have hsmall : p*l ≤ m := by
    refine (Nat.mul_le_mul Nat.lt_two_pow_self.le ((Nat.mod_lt m hw).le.trans hsize)).trans ?_
    rw [← Nat.mul_pow]
    exact hm
  have hr : rank K p 2 m ≤ k*rank K p 2 w + p*2*l := by
    conv_lhs => rw [← he]
    exact (rank_subadditive K p 2 (k*w) l).trans
      (Nat.add_le_add (rank_repeat K p 2 w k) (rank_le_naive K p 2 l))
  have hr' : (rank K p 2 m : ℝ) ≤ (k:ℝ)*rank K p 2 w + p*2*(l:ℝ) := by exact_mod_cast hr
  have hl : (p:ℝ)*l ≤ m := by exact_mod_cast hsmall
  have he' : (m:ℝ) = k*(w:ℝ)+l := by exact_mod_cast he.symm
  have hz : (0 : ℝ) ≤ (3*x+6)*l := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)
  linarith only [hr',hk,hl,hz,congrArg (fun z : ℝ => ((p:ℝ)+3*x+6)*z) he']

theorem rank_uniform_finite (K : Type*) [Field K] [Fintype K] {p m : ℕ}
    (hp : 0 < p) (hm : 16^p ≤ m) {x : ℝ} (hx : 1 ≤ x) (hpx : (p:ℝ) ≤ x^(Fintype.card K)) :
    (rank K p 2 m : ℝ) ≤ (p+3*x+7)*m := by
  obtain ⟨_,hw,hd,h⟩ := block_finite K hp hx hpx
  exact fill_width K hm hw hd hx h

theorem rank_uniform_infinite (K : Type*) [Field K] [Infinite K] {p m : ℕ}
    (hp : 0 < p) (hm : 16^p ≤ m) {x : ℝ} (hx : 1 ≤ x) :
    (rank K p 2 m : ℝ) ≤ (p+3*x+7)*m := by
  obtain ⟨_,hw,hd,h⟩ := block_infinite K hp hx
  exact fill_width K hm hw hd hx h

theorem rank_scale_upper (K : Type*) [Field K] {s p m : ℕ}
    (hK : Nat.card K = 0 ∨ s < Nat.card K)
    (hp : 0 < p) (hm : 16^p ≤ m) : ScaleUpper s p m (rank K p 2 m) := by
  intro a b hb hba he
  let x := (a:ℝ) / b
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hx : 1 ≤ x := (one_le_div hb').mpr (Nat.cast_le.mpr hba)
  have hu : (rank K p 2 m : ℝ) ≤ (p+3*x+7)*m := by
    cases finite_or_infinite K with
    | inr h => exact rank_uniform_infinite K hp hm hx
    | inl h =>
      let _ := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card] at hK
      have hq : s+1 ≤ Fintype.card K := hK.resolve_left Fintype.card_ne_zero
      apply rank_uniform_finite K hp hm hx
      refine le_trans ?_ (pow_le_pow_right₀ hx hq)
      unfold x
      rw [div_pow, le_div_iff₀ (pow_pos hb' _)]
      exact_mod_cast he
  have hu' := mul_le_mul_of_nonneg_left hu hb'.le
  have hbx : (b:ℝ)*x = a := mul_div_cancel₀ _ hb'.ne'
  have main : (b:ℝ)*rank K p 2 m ≤ (b*((p:ℝ)+7)+3*a)*m := by
    refine hu'.trans (le_of_eq ?_)
    rw [← mul_assoc, mul_add, mul_add, mul_left_comm (b:ℝ) 3 x, hbx]
    ring
  exact_mod_cast main

end MMField
