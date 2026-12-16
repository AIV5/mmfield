module

public import MMField.Generic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-! A different interpolation grid may be used for each summand.
The change of variables is over E, but all first-factor entries on that
grid belong to the image of K. We allow finite grids as well. -/

noncomputable section
namespace MMField.Descent
open MvPolynomial Matrix

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E] {p q n : ℕ}

theorem degree_substitution [Fintype σ] (f : σ → MvPolynomial σ E)
    (hf : ∀ i, (f i).totalDegree ≤ 1) {x : MvPolynomial σ E}
    (hx : x ∈ restrictDegree σ E n) :
    (bind₁ f x).totalDegree ≤ Fintype.card σ * n := by
  rw [x.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ d.support, n := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul ((mem_restrictDegree _ _ _).mp hx d hd i) (hf i)).trans
          (by simp))
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)

theorem grid [Fintype σ] (T : Finset K) (hT : Fintype.card σ * n < T.card)
    (f : σ → MvPolynomial σ E) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (hi : ∃ g : σ → MvPolynomial σ E, (fun i => bind₁ g (f i)) = X)
    {x : MvPolynomial σ E} (hx : x ∈ restrictDegree σ E n)
    (h : ∀ z : σ → E, (∀ i, z i ∈ (algebraMap K E).range) →
      eval (fun i => eval z (f i)) x = 0) : x = 0 := by
  classical
  let e : K ↪ E := ⟨algebraMap K E, (algebraMap K E).injective⟩
  have he : bind₁ f x = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ => T.map e) ?_ ?_
    · intro i
      rw [Finset.card_map]
      exact ((degreeOf_le_totalDegree _ i).trans (degree_substitution f hf hx)).trans_lt hT
    · intro z hz
      rw [eval, eval₂Hom_bind₁]
      apply h z
      intro i
      obtain ⟨k,_,hk⟩ := Finset.mem_map.mp (hz i)
      exact ⟨k,hk⟩
  obtain ⟨g,hg⟩ := hi
  have H := congrArg (bind₁ g) he
  rw [bind₁_bind₁, hg, bind₁_X_left, map_zero] at H
  exact H

abbrev Square (E : Type*) (p q : ℕ) := Matrix (Index p q) (Index p q) E

def shift (A B : Square E p q) : Vars p q → Poly E p q :=
  pair (left X * A.map (C (σ := Vars p q))) (B.map (C (σ := Vars p q)) * right X)

theorem shift_degree (A B : Square E p q) (i : Vars p q) :
    (shift A B i).totalDegree ≤ 1 := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp only [shift, pair, Sum.elim_inl, Sum.elim_inr, Function.uncurry,
      Matrix.mul_apply] <;> apply totalDegree_finsetSum_le <;>
    intro a _ <;> refine (totalDegree_mul _ _).trans ?_ <;>
    simp [left, right]

theorem shift_inverse (A B : Square E p q) (ha : IsUnit A) (hb : IsUnit B) :
    ∃ g : Vars p q → Poly E p q, (fun i => bind₁ g (shift A B i)) = X := by
  let f := (C : E →+* Poly E p q).mapMatrix (m := Index p q)
  obtain ⟨a,ha⟩ := ha.map f
  obtain ⟨b,hb⟩ := hb.map f
  let g : Vars p q → Poly E p q := pair (left X * (a⁻¹).val) ((b⁻¹).val * right X)
  refine ⟨g, ?_⟩
  have h : (fun i => bind₁ g (shift A B i)) =
      pair (left g * f A) (f B * right g) := by
    funext i
    rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;>
      simp [shift, pair, Function.uncurry, Matrix.mul_apply, left, right, f]
  rw [h, ← ha, ← hb]
  unfold g
  rw [left_pair, right_pair, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, pair_left_right]

def padded (U : Mat E p q) : Square E p q := Matrix.fromBlocks 0 U 0 0

theorem eval_shift (A B : Square E p q) (U : Mat E p q) (z : Vars p q → E)
    (i j) : eval (fun s => eval z (shift A B s)) (generic U i j) =
      (left z * (A * padded U * B) * right z) i j := by
  have aux (L : Matrix (Fin p) (Index p q) E) (H : Matrix (Index p q) (Fin q) E) :
      eval (pair L H) (generic U i j) = (L * padded U * H) i j := by
    simp [generic, P, S, Matrix.mul_apply, Fintype.sum_sum_type, pair, Function.uncurry,
      padded, Index]
  have h : (fun s => eval z (shift A B s)) = pair (left z * A) (B * right z) := by
    funext s
    rcases s with ⟨a,b⟩ | ⟨a,b⟩ <;>
      simp [shift, pair, Function.uncurry, Matrix.mul_apply, left, right]
  rw [h, aux]
  simp only [Matrix.mul_assoc]

def Good (K : Type*) [Field K] [Algebra K E] (U : Mat E p q) (z : Vars p q → E) :=
  ∀ i j, eval z (generic U i j) ∈ (algebraMap K E).range

theorem separates (T : Finset K) (hT : Fintype.card (Vars p q) * n < T.card)
    (U : Mat E p q) {x : Poly E p q} (hx : x ∈ restrictDegree _ E n)
    (h : ∀ z, Good K U z → eval z x = 0) : x = 0 := by
  obtain ⟨A,B,e,ha,hb,hdiag⟩ := Matrix.exists_rank_normal_form (padded U)
  refine grid T hT (shift A B) (shift_degree A B) (shift_inverse A B ha hb) hx ?_
  intro z hz
  apply h
  intro i j
  rw [eval_shift, hdiag, Matrix.mul_apply]
  apply Subring.sum_mem
  intro a _
  apply Subring.mul_mem _ _ (hz (.inr (a,j)))
  rw [Matrix.mul_apply]
  apply Subring.sum_mem
  intro b _
  apply Subring.mul_mem _ (hz (.inl (i,b)))
  rw [Matrix.submatrix_apply]
  cases e b <;> cases e a <;> simp [Matrix.one_apply]
  split <;> simp

end MMField.Descent
