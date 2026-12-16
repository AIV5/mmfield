module

public import MMField.Expansion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
The uniform lower bound over every finite field. We analyze the coefficients
of a given algorithm in an infinite extension. Frobenius fixes the original
coefficients but moves the parameter of a rank-one test matrix.
-/

noncomputable section
namespace MMField

variable {K L : Type*} [Field K] [Field L] {p m r : ℕ}

namespace Pencil

def test (t : L) (i : Fin p) : Mat L p 2 :=
  Matrix.single i 0 1 + t • Matrix.single i 1 1

def input (t : L) : Vec L m →ₗ[L] Mat L 2 m where
  toFun z := Matrix.of fun j l => if j = 0 then -t * z l else z l
  map_add' x y := by
    ext j l
    by_cases h : j = 0 <;> simp [h, mul_add]
  map_smul' c x := by
    ext j l
    by_cases h : j = 0 <;> simp [h, mul_left_comm]

theorem input_injective (t : L) :
    Function.Injective (input (m := m) t) := by
  intro x y he
  funext l
  simpa [input] using congrArg (fun M => M 1 l) he

theorem test_input (s t : L) (i : Fin p) (z : Vec L m) (j l) :
    (test s i * input t z) j l = if i = j then (s-t) * z l else 0 := by
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply, Fin.sum_univ_two, test, input, Matrix.single_apply, add_mul, sub_eq_add_neg, add_comm]
  · simp [Matrix.mul_apply, test, input, h]

theorem vanish (t : L) (i : Fin p) (z : Vec L m) : test t i * input t z = 0 := by
  ext j l
  simp [test_input]

theorem separate (s t : L) (hst : s ≠ t) (z : Fin p → Vec L m)
    (h : ∑ i, test s i * input t (z i) = 0) : ∀ i, z i = 0 := by
  intro i
  funext l
  have he := congrArg (fun M => M i l) h
  simp only [Matrix.sum_apply, test_input, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hst)

/-- A scheme with the orbit property already gives the growth inequality. -/
theorem power_lower (S : Scheme L p 2 m r) {s : ℕ} (hp : 0 < p) (hm : 0 < m)
    (t u : L) (hne : u ≠ t) (orbit : ∀ i, (S.α (test t i))^s = S.α (test u i)) :
    PowerLower s p m r := by
  refine power_lower_of_diagonals S.W (fun i => S.α (test t i)) (S.β.comp (input t))
    (S.W_surjective (by decide)) ((S.β_injective hp).comp (input_injective t)) hm ?_ ?_
  · intro i z
    rw [LinearMap.comp_apply, S.eval, vanish]
  · intro z hz
    simp only [map_sum, LinearMap.comp_apply, orbit, S.eval] at hz
    exact separate u t hne z hz

variable [Fintype K] [Algebra K L]

theorem orbit_scalar (U : Mat K p 2) (t : L) (i : Fin p) :
    (form (U.map (algebraMap K L)) (test t i)) ^ Fintype.card K =
      form (U.map (algebraMap K L)) (test (t ^ Fintype.card K) i) := by
  let f := FiniteField.frobeniusAlgHom K L
  change f _ = form _ _
  simp only [test, map_add, map_smul, form_single, Matrix.map_apply, smul_eq_mul, mul_one]
  rw [map_mul, AlgHom.commutes, AlgHom.commutes]
  rfl

theorem exists_moved (L : Type*) [Field L] [Infinite L] {s : ℕ} (hs : 1 < s) :
    ∃ t : L, t^s ≠ t := by
  by_contra! h
  apply FiniteField.X_pow_card_sub_X_ne_zero L hs
  apply Polynomial.funext
  intro z
  simp [h]

end Pencil

theorem HasFormula.powerLower [Fintype K] (h : HasFormula K p 2 m r)
    (hp : 0 < p) (hm : 0 < m) : PowerLower (Fintype.card K) p m r := by
  let E := AlgebraicClosure K
  let f := algebraMap K E
  obtain ⟨U,V,W,hw⟩ := h.coefficients
  let U' := fun i => (U i).map f
  let V' := fun i => (V i).map f
  let W' := fun i => (W i).map f
  have he : Equations U' V' W' := by
    intro i j k l u v
    simpa [U', V', W', map_sum, map_mul, apply_ite f] using congrArg f (hw i j k l u v)
  let S : Scheme E p 2 m r :=
    ⟨LinearMap.pi (fun i => form (U' i)), LinearMap.pi (fun i => form (V' i)),
      decode W', fun A B => (he.eval A B).symm⟩
  obtain ⟨t, ht⟩ := Pencil.exists_moved E (Fintype.one_lt_card (α := K))
  refine Pencil.power_lower S hp hm t _ ht ?_
  intro i
  funext a
  exact Pencil.orbit_scalar (U a) t i

theorem rank_power_lower (K : Type*) [Field K] [Fintype K]
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    ∃ a : ℕ, rank K p 2 m = p*m + a ∧ p * m ^ Fintype.card K ≤ a ^ Fintype.card K :=
  (optimal K p 2 m).powerLower hp hm

end MMField
