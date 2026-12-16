module

public import MMField.DescentBlock
public import MMField.Specialization
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Descent of the limiting rank per column. There is no assumption on
the transcendence degree or on separability. The two fields may live in
different universes. -/

noncomputable section
namespace MMField
open Filter Module
open scoped Topology

variable {K L : Type*} [Field K] [Field L] {p q m n r : ℕ}

theorem HasFormula.descend_slope (f : K →+* L) (h : HasFormula L p q m r)
    (hm : 0 < m) (T : Finset K) (hT : (p+q)^2 * (n+q+1) < T.card) :
    slope K p q * m ≤ r * (1 + ((q:ℝ)+1)/(n+1))^((p+q)^2) := by
  let _ := f.toAlgebra
  obtain ⟨E,_,_,_,hE⟩ := h.specialize K
  have he : 0 < finrank K E := Module.finrank_pos
  have hR := (hE.descend_block T hT).rank_le
  have h' := (le_slope_iff K p q _).mp le_rfl _ (Nat.mul_pos hm
    (Nat.mul_pos he (pow_pos (Nat.succ_pos n) ((p+q)^2))))
  have hh := h'.trans (Nat.cast_le (α := ℝ) |>.mpr hR)
  push_cast at hh
  have h₀ : (0:ℝ) < n+1 := by positivity
  have h₁ : (0:ℝ) < finrank K E := by exact_mod_cast he
  rw [show (1:ℝ) + (q+1)/(n+1) = (n+q+1+1)/(n+1) by field_simp; ring,
    div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos h₀ _), ← mul_le_mul_iff_left₀ h₁]
  convert hh using 1 <;> ring

/-- A quantitative comparison valid already on a finite grid. -/
theorem slope_descent (f : K →+* L) (T : Finset K)
    (hT : (p+q)^2 * (n+q+1) < T.card) :
    slope K p q ≤ slope L p q * (1 + ((q:ℝ)+1)/(n+1))^((p+q)^2) := by
  apply ge_of_tendsto ((tendsto_ratio L p q).mul_const _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hm)]
  exact (optimal L p q m).descend_slope f hm T hT

theorem slope_infinite_extension [Infinite K] (f : K →+* L) (p q : ℕ) :
    slope L p q = slope K p q := by
  apply le_antisymm (slope_baseChange f p q)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => ((q:ℝ)+1)/(n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hh := ((hz.const_add 1).pow ((p+q)^2)).const_mul (slope L p q)
  rw [add_zero, one_pow, mul_one] at hh
  apply ge_of_tendsto hh
  apply Eventually.of_forall
  intro n
  obtain ⟨T,hT⟩ := Infinite.exists_subset_card_eq K ((p+q)^2 * (n+q+1) + 1)
  exact slope_descent f T (by rw [hT]; exact Nat.lt_succ_self _)

section Characteristic
variable (K L : Type*) [Field K] [Field L]

private theorem common_prime_closure (F : Type*) [Field F] [Algebra F K] [Algebra F L]
    [IsAlgClosed K] [IsAlgClosed L] (p q m : ℕ) :
    rank K p q m = rank L p q m := by
  let g : AlgebraicClosure F →ₐ[F] K := IsAlgClosed.lift
  let h : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  exact (rank_closed g.toRingHom p q m).trans (rank_closed h.toRingHom p q m).symm

/-- For algebraically closed fields one has equality at every width. -/
theorem rank_closed_same_char [IsAlgClosed K] [IsAlgClosed L]
    (hc : ringChar K = ringChar L) (p q m : ℕ) : rank K p q m = rank L p q m := by
  have hL : CharP L (ringChar K) := hc.symm ▸ ringChar.charP L
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra _ _
    let _ : Algebra (ZMod (ringChar K)) L := ZMod.algebra _ _
    exact common_prime_closure K L (ZMod (ringChar K)) p q m
  · have : CharP K 0 := hp ▸ ringChar.charP K
    have : CharP L 0 := hp ▸ hL
    have : CharZero K := CharP.charP_to_charZero K
    have : CharZero L := CharP.charP_to_charZero L
    exact common_prime_closure K L ℚ p q m

theorem slope_closed_same_char [IsAlgClosed K] [IsAlgClosed L]
    (hc : ringChar K = ringChar L) (p q : ℕ) : slope K p q = slope L p q := by
  rw [slope_eq_sInf, slope_eq_sInf, funext (rank_closed_same_char K L hc p q)]

/-- This includes the exceptional format, in both orientations. -/
theorem slope_same_char [Infinite K] [Infinite L]
    (hc : ringChar K = ringChar L) (p q : ℕ) : slope K p q = slope L p q := by
  rw [← slope_infinite_extension (algebraMap K (AlgebraicClosure K)),
    ← slope_infinite_extension (algebraMap L (AlgebraicClosure L))]
  exact slope_closed_same_char _ _ ((Algebra.ringChar_eq K _).symm.trans
    (hc.trans (Algebra.ringChar_eq L _))) p q

end Characteristic
end MMField
