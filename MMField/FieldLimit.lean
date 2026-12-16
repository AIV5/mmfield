module

public import MMField.Descent
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! A uniform error bound and convergence as the size of the finite
field grows in a fixed characteristic, including the pair (3,2). -/

noncomputable section
namespace MMField
open Filter
open scoped Topology

namespace Descent

private theorem pow_small (w : ℕ) {z : ℝ} (hz : 0 ≤ z) (hw : 2*w*z ≤ 1) :
    (1+z)^w ≤ 1 + 2*w*z := by
  induction w with
  | zero => simp
  | succ k ih =>
    push_cast at hw ⊢
    have hk : 2*k*z ≤ 1 := by linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih hk) (by positivity : 0 ≤ 1+z)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hk hz]

theorem grid_size {Q w q : ℕ} (hw : 0 < w) (hs : 4*w^2*(q+1) ≤ Q) :
    ∃ n : ℕ, w*(n+q+1) < Q ∧
      (1 + ((q:ℝ)+1)/(n+1))^w ≤ 1 + 4*(w:ℝ)^2*(q+1)/Q := by
  let n := Q/(2*w)
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hs
  have hn : n*(2*w) ≤ Q := Nat.div_mul_le_self _ _
  have hn' : Q < (n+1)*(2*w) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ Q (by positivity)
  have h₀ : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  have h₁ : (0:ℝ) < n+1 := by positivity
  have hs' : 4*(w:ℝ)^2*(q+1) ≤ Q := by exact_mod_cast hs
  refine ⟨n,?_,?_⟩
  · have hsq : w ≤ w^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (q+1) hsq]
  · have hb : 2*w*(((q:ℝ)+1)/(n+1)) ≤ 4*(w:ℝ)^2*(q+1)/Q := by
      have hh : (Q:ℝ) ≤ (n+1)*(2*w:ℝ) := by exact_mod_cast hn'.le
      rw [← mul_div_assoc, div_le_div_iff₀ h₁ h₀]
      convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*w*((q:ℝ)+1)) using 1
      ring
    exact (pow_small w (by positivity) (hb.trans ((div_le_one h₀).mpr hs'))).trans
      (add_le_add_right hb _)

end Descent

variable (K L : Type*) [Field K] [Field L]

/-- Comparison to any infinite field of the same characteristic. The
error term is relative. No map from the finite field to L is required. -/
theorem slope_finite_comparison [Finite K] [Infinite L] (hc : ringChar K = ringChar L)
    {p q : ℕ} (hp : 0 < p)
    (hs : 4*(p+q)^4*(q+1) ≤ Nat.card K) :
    slope L p q ≤ slope K p q ∧
    slope K p q ≤ slope L p q * (1 + 4*((p:ℝ)+q)^4*(q+1)/Nat.card K) := by
  let _ := Fintype.ofFinite K
  rw [← slope_same_char (AlgebraicClosure K) L ((Algebra.ringChar_eq K _).symm.trans hc)]
  let f := algebraMap K (AlgebraicClosure K)
  refine ⟨slope_baseChange f p q, ?_⟩
  obtain ⟨n,hn,hr⟩ := Descent.grid_size (w := (p+q)^2) (q := q)
    (by positivity) (Q := Nat.card K) (by rwa [← pow_mul])
  refine (slope_descent f Finset.univ (n := n) (p := p) (q := q)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hn)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (slope_nonneg _ _ _)
  push_cast at hr
  rwa [← pow_mul] at hr

/-- The order of the finite fields only has to tend to infinity. -/
theorem tendsto_slope_fields {ι : Type*} {l : Filter ι} (F : ι → Type*)
    [∀ i, Field (F i)] [∀ i, Finite (F i)] [Infinite L] {p q : ℕ}
    (hp : 0 < p) (hc : ∀ i, ringChar (F i) = ringChar L)
    (hQ : Tendsto (fun i => Nat.card (F i)) l atTop) :
    Tendsto (fun i => slope (F i) p q) l (𝓝 (slope L p q)) := by
  have ht : Tendsto (fun i => (Nat.card (F i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hQ
  have hz := (tendsto_const_nhds (x := 4*((p:ℝ)+q)^4*(q+1))).div_atTop ht
  have hh := (hz.const_add 1).const_mul (slope L p q)
  rw [add_zero, mul_one] at hh
  have he := (hQ.eventually (eventually_ge_atTop (4*(p+q)^4*(q+1)))).mono
    (fun i hi => slope_finite_comparison (F i) L (hc i) hp hi)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem tendsto_slope_galois (b : ℕ) [Fact b.Prime] {p : ℕ} (hp : 0 < p) (q : ℕ) :
    Tendsto (fun a : ℕ => slope (GaloisField b a) p q) atTop
      (𝓝 (slope (AlgebraicClosure (ZMod b)) p q)) := by
  refine tendsto_slope_fields _ (GaloisField b) hp ?_ ?_
  · intro a
    rw [← Algebra.ringChar_eq (ZMod b) (AlgebraicClosure (ZMod b))]
    exact (Algebra.ringChar_eq (ZMod b) (GaloisField b a)).symm
  · apply (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : b.Prime).one_lt).congr'
    filter_upwards [eventually_gt_atTop 0] with a ha
    exact (GaloisField.card b a ha.ne').symm

end MMField
