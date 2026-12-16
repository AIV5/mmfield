module

public import MMField.Interpolation
public import MMField.Coefficients
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-! Interpolation and the product rule for ordinary multivariate polynomials.
All operations after the two collections of scalar products are linear.
No division by the homogeneous degree is involved. -/

noncomputable section
namespace MMField

variable {K σ : Type*} [Field K] {p q m n d : ℕ}

theorem coefficients_of_fintype {ι : Type*} [Fintype ι] (hc : Fintype.card ι = n)
    (U : ι → Mat K p q) (V : ι → Mat K q m) (W : ι → Mat K p m)
    (h : ∀ i j k l u v, ∑ t, U t i j * V t k l * W t u v =
      if i = u ∧ j = k ∧ l = v then 1 else 0) : HasFormula K p q m n := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  apply Coefficients.formula
  refine ⟨U ∘ e, V ∘ e, W ∘ e, ?_⟩
  intro i j k l u v
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (h i j k l u v)

/-- Common final assembly for interpolation, including rectangular
sampling maps. The hypotheses give individual coefficient identities. -/
theorem assemble (a : Fin n → Mat K p q) (b : Fin n → Fin m → K)
    (c : Fin n → Fin p → Fin q → Fin m → K)
    (a' : Fin d → Mat K p q) (b' : Fin d → Fin p → Fin q → Fin m → K)
    (c' : Fin d → Fin m → K)
    (h : ∀ i j k l u v, (∑ s, a s i j * b s l * c s u k v) -
                         (∑ t, a' t i j * b' t u k l * c' t v) =
                         if i = u ∧ j = k ∧ l = v then 1 else 0) :
    HasFormula K p q m (p*d+q*n) := by
  refine coefficients_of_fintype (ι := (Fin p × Fin d) ⊕ (Fin q × Fin n)) (by simp)
    (Sum.elim (fun t => -a' t.2) (fun s => a s.2))
    (Sum.elim (fun t => Matrix.of fun k l => b' t.2 t.1 k l)
      (fun s => Matrix.of fun k l => if s.1 = k then b s.2 l else 0))
    (Sum.elim (fun t => Matrix.of fun u v => if t.1 = u then c' t.2 v else 0)
      (fun s => Matrix.of fun u v => c s.2 u s.1 v)) ?_
  intro i j k l u v
  rw [← h i j k l u v, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [mul_ite, ite_mul, Finset.sum_ite_irrel, sub_eq_neg_add]

open MvPolynomial

/-- Linear functional taking a partial derivative at a fixed point. -/
def jet (i : σ) (x : σ → K) : MvPolynomial σ K →ₗ[K] K :=
  (aeval x : MvPolynomial σ K →ₐ[K] K).toLinearMap.comp (pderiv i).toLinearMap

theorem jet_apply (i : σ) (x : σ → K) (P : MvPolynomial σ K) :
    jet i x P = eval x (pderiv i P) := by
  change aeval x _ = _
  rw [aeval_eq_eval]
  rfl

theorem interpolation_algorithm {U V : Submodule K (MvPolynomial σ K)}
    (e : Fin p × Fin q ↪ σ) (S : Interpolation U m) (T : Interpolation V n)
    (hmul : ∀ a, ∀ P ∈ U, X a * P ∈ V) :
    HasFormula K p q m (p*m + q*n) := by
  classical
  refine assemble (fun s => Matrix.of fun i j => T.pt s (e (i,j)))
    (fun s l => eval (T.pt s) (S.pol l))
    (fun s u k v => jet (e (u,k)) (S.pt v) (T.pol s))
    (fun t => Matrix.of fun i j => S.pt t (e (i,j)))
    (fun t u k l => jet (e (u,k)) (S.pt t) (S.pol l))
    (fun t v => if t = v then 1 else 0) ?_
  intro i j k l u v
  have he := congrArg (jet (e (u,k)) (S.pt v))
    (T.expand _ (hmul (e (i,j)) (S.pol l) (S.mem l)))
  simp only [map_sum, map_smul, smul_eq_mul, map_mul, eval_X] at he
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← he, jet_apply, jet_apply, pderiv_mul, map_add, map_mul, map_mul,
      eval_X, add_sub_cancel_right, S.delta, pderiv_X, Pi.single_apply]
  by_cases a : i = u <;> by_cases b : j = k <;> simp [a, b]

end MMField
