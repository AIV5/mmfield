module

public import MMField.Quotient
public import MMField.Upper
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The coefficient of the linear term for every nonexceptional pair.
The lower bound holds already at each finite width, over every field. -/
noncomputable section
namespace MMField

open Module

variable (K : Type*) [Field K]

theorem baseline_many {p q : ℕ} (hp : 4 ≤ p) (hq : 2 ≤ q) (m : ℕ) :
    (p+q)*m ≤ rank K p q m := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let L := AlgebraicClosure K
  obtain ⟨S⟩ := ((optimal K (p+1) (k+1) m).baseChange (algebraMap K L)).scheme
  obtain ⟨N⟩ := S.normalize (Fin.castLEEmb (show 3 ≤ p by omega))
  have hl := N.core.three ⟨0,by omega⟩
  have he := N.dim
  have hv : finrank L (Vec L m) = m := by simp [Vec]
  rw [hv] at hl
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at he ⊢
  omega

theorem baseline_three (m : ℕ) : 6*m ≤ rank K 3 3 m := by
  let L := AlgebraicClosure K
  obtain ⟨S⟩ := ((optimal K (2+1) (2+1) m).baseChange (algebraMap K L)).scheme
  obtain ⟨N⟩ := S.normalize (Function.Embedding.refl (Fin 2))
  have hl := N.core.two
  have he := N.dim
  have hv : finrank L (Vec L m) = m := by simp [Vec]
  rw [hv] at hl
  change 6 * m ≤ rank K (2+1) (2+1) m
  omega

theorem rank_baseline {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (m : ℕ) :
    (p+q)*m ≤ rank K p q m := by
  by_cases h : 4 ≤ p
  · exact baseline_many K h hq m
  by_cases h' : 4 ≤ q
  · rw [rank_swap_first, Nat.add_comm]
    exact baseline_many K h' hp m
  have ep : p = 3 := by omega
  have eq : q = 3 := by omega
  subst p q
  exact baseline_three K m

theorem slope_ge_baseline {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    (p:ℝ) + q ≤ slope K p q := by
  rw [le_slope_iff]
  intro m _
  exact_mod_cast rank_baseline K hp hq hs m

theorem slope_infinite [Infinite K] {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    slope K p q = (p:ℝ) + q :=
  le_antisymm (slope_le_infinite K (by omega) (by omega)) (slope_ge_baseline K hp hq hs)

theorem lower_two (m : ℕ) : 7*m ≤ 2 * rank K 2 2 m := by
  let L := AlgebraicClosure K
  obtain ⟨S⟩ := ((optimal K (1+1) (1+1) m).baseChange (algebraMap K L)).scheme
  obtain ⟨N⟩ := S.normalize (Function.Embedding.refl (Fin 1))
  have hl := N.core.one
  have he := N.dim
  have hv : finrank L (Vec L m) = m := by simp [Vec]
  rw [hv] at hl
  change 7 * m ≤ 2 * rank K (1+1) (1+1) m
  omega

/-- Strassen's seven products, using only coefficients 0, 1 and -1. -/
theorem strassen : HasFormula K 2 2 2 7 := by
  let a : Fin 2 → Fin 2 → (Mat K 2 2 →ₗ[K] K) := Matrix.entryLinearMap K K
  let e : Fin 2 → Fin 2 → Mat K 2 2 := fun i j => Matrix.single i j 1
  refine ⟨![a 0 0 + a 1 1, a 1 0 + a 1 1, a 0 0, a 1 1, a 0 0 + a 0 1,
          a 1 0 - a 0 0, a 0 1 - a 1 1],
    ![a 0 0 + a 1 1, a 0 0, a 0 1 - a 1 1, a 1 0 - a 0 0, a 1 1,
          a 0 0 + a 0 1, a 1 0 + a 1 1],
    ![e 0 0 + e 1 1, e 1 0 - e 1 1, e 0 1 + e 1 1, e 0 0 + e 1 0,
          e 0 1 - e 0 0, e 1 1, e 0 0],?_⟩
  intro A B
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, Matrix.mul_apply, a, e] <;> ring

theorem rank_two (m : ℕ) : rank K 2 2 m = (7*m+1)/2 := by
  have hlo := lower_two K m
  have hr := rank_repeat K 2 2 2 (m/2)
  have he := hr.trans (Nat.mul_le_mul_left _ (strassen K).rank_le)
  have hh := rank_subadditive K 2 2 (m/2*2) (m%2)
  rw [Nat.div_add_mod'] at hh
  have ha := rank_le_naive K 2 2 (m%2)
  omega

theorem slope_two : slope K 2 2 = 7/2 := by
  apply le_antisymm
  · have h := slope_le_ratio K 2 2 (m:=2) (by decide)
    rw [rank_two] at h
    norm_num at h ⊢
    exact h
  · rw [le_slope_iff]
    intro m _
    have hl : (7:ℝ)*m ≤ 2*(rank K 2 2 m : ℝ) := by exact_mod_cast lower_two K m
    linarith

end MMField
