module

public import MMField.Grid
public import MMField.Interpolation

@[expose] public section

/-! Polynomial blocks with a bound on the exponent of each variable.
Their exact dimension gives a simple cost ratio. -/

noncomputable section
namespace MMField.Descent
open MvPolynomial Matrix Module

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E] {p q m n : ℕ}

theorem box_dim (E σ : Type*) [Field E] [Fintype σ] (n : ℕ) :
    Module.Finite E (restrictDegree σ E n) ∧
    finrank E (restrictDegree σ E n) = (n+1)^Fintype.card σ := by
  classical
  let s := {d : σ →₀ ℕ | ∀ i, d i ≤ n}
  let e : s ≃ (σ → Fin (n+1)) :=
    (Equiv.subtypeEquiv Finsupp.equivFunOnFinite (p := fun d => ∀ i, d i ≤ n)
      (q := fun d => ∀ i, d i < n+1) (fun d => forall_congr' fun i => Nat.lt_succ_iff.symm)).trans
      ((@Equiv.subtypePiEquivPi σ (fun _ => ℕ) fun _ k => k < n+1).trans
        (Equiv.arrowCongr (Equiv.refl σ) Fin.equivSubtype.symm))
  let _ : Fintype s := Fintype.ofEquiv _ e.symm
  let b : (restrictDegree σ E n) ≃ₗ[E] (s →₀ E) :=
    AddMonoidAlgebra.supportedEquivFinsupp s
  refine ⟨b.symm.finiteDimensional, ?_⟩
  rw [b.finrank_eq, finrank_finsupp_self, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_fin]

theorem box_dim_base (K E σ : Type*) [Field K] [Field E] [Algebra K E]
    [Module.Finite K E] [Fintype σ] (n : ℕ) :
    Module.Finite K (restrictDegree σ E n) ∧
    finrank K (restrictDegree σ E n) = finrank K E * (n+1)^Fintype.card σ := by
  obtain ⟨h,h'⟩ := box_dim E σ n
  exact ⟨Module.Finite.trans E _, by rw [← finrank_mul_finrank K E, h']⟩

private theorem det_degree {a : ℕ} (A : Mat (MvPolynomial σ E) a a)
    (h : ∀ i j, (A i j).totalDegree ≤ 1) : A.det.totalDegree ≤ a := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro t _
  refine (totalDegree_mul _ _).trans ?_
  have hc : (↑(↑(Equiv.Perm.sign t) : ℤ) : MvPolynomial σ E).totalDegree = 0 := by
    simpa using totalDegree_C (σ := σ) (↑(↑(Equiv.Perm.sign t) : ℤ) : E)
  rw [hc, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum
    (fun i _ => h (t i) i)).trans (by simp))

theorem adj_degree (i j : Fin q) : ((S E p q).adjugate i j).totalDegree ≤ q-1 := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    rw [adjugate_fin_succ_eq_det_submatrix]
    refine (totalDegree_mul _ _).trans ?_
    have h : ((-1 : Poly E p (q+1)) ^ (j.val+i.val)).totalDegree ≤ 0 :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_neg])
    rw [Nat.succ_sub_one]
    exact (Nat.add_le_add h (det_degree _ (by intro a b; simp [S]))).trans (by simp)

theorem generic_degree (U : Mat E p q) (i j) :
    (generic U i j).totalDegree ≤ 2 := by
  rw [generic, Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro b _
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_)
  · rw [Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro a _
    exact (totalDegree_mul _ _).trans (by simp [P])
  · simp [S]

def second (p : ℕ) (V : Mat E q m) :=
  (S E p q).adjugate * V.map (C (σ := Vars p q))

theorem second_degree (p : ℕ) (V : Mat E q m) (k l) :
    (second p V k l).totalDegree ≤ q-1 := by
  rw [second, Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro b _
  refine (totalDegree_mul _ _).trans ?_
  simpa using adj_degree (E := E) (p := p) k b

theorem product_mem (U : Mat E p q) (V : Mat E q m) (i j k l)
    {x : Poly E p q} (hx : x ∈ restrictDegree _ E n) :
    generic U i j * (second p V k l * x) ∈ restrictDegree _ E (n+q+1) := by
  rw [← mul_assoc, mem_restrictDegree]
  intro d hd a
  refine degreeOf_le_iff.mp ((degreeOf_mul_le a _ x).trans ?_) d hd
  have ht := (degreeOf_le_totalDegree _ a).trans ((totalDegree_mul _ _).trans
    (Nat.add_le_add (generic_degree U i j) (second_degree p V k l)))
  have he : degreeOf a x ≤ n := degreeOf_le_iff.mpr fun w hw =>
    (mem_restrictDegree _ _ _).mp hx w hw a
  have := j.isLt
  exact (Nat.add_le_add ht he).trans (by omega)

end MMField.Descent
