module

public import MMField.Coefficients
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! Generic changes of coordinates in the two short dimensions. Applying
both adjugates leaves a single nonzero polynomial factor on the output. -/

noncomputable section
namespace MMField.Descent
open MvPolynomial Matrix

variable {E R : Type*} [Field E] [CommRing R] {p q m r : ℕ}

private theorem first (f : E →+* R)
    {U : Fin r → Mat E p q} {V : Fin r → Mat E q m} {W : Fin r → Mat E p m}
    (h : Equations U V W) (A : Mat R p p) (B : Mat R q q)
    (i j k l u v) :
    ∑ t, (A * (U t).map f * B) i j * f (V t k l) * f (W t u v) =
      if l = v then A i u * B k j else 0 := by
  calc
    _ = ∑ b, ∑ a, A i a * B b j * f (∑ t, U t a b * V t k l * W t u v) := by
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      ac_rfl
    _ = _ := by
      unfold Equations at h
      simp_rw [h]
      by_cases hl : l = v <;> simp [apply_ite f, hl, ite_and, mul_ite]

theorem transform (f : E →+* R)
    {U : Fin r → Mat E p q} {V : Fin r → Mat E q m} {W : Fin r → Mat E p m}
    (h : Equations U V W) (A : Mat R p p) (B : Mat R q q)
    (i j k l u v) :
    ∑ t, (A * (U t).map f * B) i j * (B.adjugate * (V t).map f) k l *
      (A.adjugate.transpose * (W t).map f) u v =
        if i = u ∧ j = k ∧ l = v then A.det * B.det else 0 := by
  let D := fun t => (A * (U t).map f * B) i j
  calc
    _ = ∑ a, ∑ b, A.adjugate a u * B.adjugate k b *
        (∑ t, D t * f (V t b l) * f (W t a v)) := by
      change ∑ t, D t * _ * _ = _
      simp only [Matrix.mul_apply, Matrix.map_apply, transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro t _
      ac_rfl
    _ = if l = v then (A * A.adjugate) i u * (B.adjugate * B) k j else 0 := by
      unfold D
      simp_rw [first f h]
      by_cases hl : l = v
      · simp only [hl, ite_true, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ac_rfl
      · simp [hl]
    _ = _ := by
      rw [mul_adjugate, adjugate_mul]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> simp_all

/-- Extra coordinates let us use a square rank normal form for a rectangular U. -/
abbrev Index (p q : ℕ) := Fin p ⊕ Fin q
abbrev Vars (p q : ℕ) := (Fin p × Index p q) ⊕ (Index p q × Fin q)
abbrev Poly (E : Type*) [Field E] (p q : ℕ) := MvPolynomial (Vars p q) E

def left {R : Type*} (z : Vars p q → R) : Matrix (Fin p) (Index p q) R :=
  Matrix.of fun i j => z (.inl (i,j))
def right {R : Type*} (z : Vars p q → R) : Matrix (Index p q) (Fin q) R :=
  Matrix.of fun i j => z (.inr (i,j))
def pair {R : Type*} (A : Matrix (Fin p) (Index p q) R) (B : Matrix (Index p q) (Fin q) R) :
    Vars p q → R := Sum.elim (Function.uncurry A) (Function.uncurry B)

omit [CommRing R] in
theorem left_pair (A : Matrix (Fin p) (Index p q) R) (B : Matrix (Index p q) (Fin q) R) :
    left (pair A B) = A := rfl
omit [CommRing R] in
theorem right_pair (A : Matrix (Fin p) (Index p q) R) (B : Matrix (Index p q) (Fin q) R) :
    right (pair A B) = B := rfl
omit [CommRing R] in
theorem pair_left_right (z : Vars p q → R) : pair (left z) (right z) = z := by
  funext t
  cases t <;> rfl

def P (E : Type*) [Field E] (p q : ℕ) : Mat (Poly E p q) p p :=
  Matrix.of fun i j => X (.inl (i,.inl j))
def S (E : Type*) [Field E] (p q : ℕ) : Mat (Poly E p q) q q :=
  Matrix.of fun i j => X (.inr (.inr i,j))
def generic (U : Mat E p q) := P E p q * U.map (C (σ := Vars p q)) * S E p q

theorem det_ne_zero (E : Type*) [Field E] (p q : ℕ) :
    (P E p q).det * (S E p q).det ≠ 0 := by
  let z : Vars p q → E := pair (Matrix.of fun i => Sum.elim ((1 : Mat E p p) i) (fun _ => 0))
    (Matrix.of (Sum.elim (fun _ _ => 0) (1 : Mat E q q)))
  have hl : (eval z).mapMatrix (P E p q) = 1 := by
    ext i j
    simp [P, z, pair, Function.uncurry]
  have hr : (eval z).mapMatrix (S E p q) = 1 := by
    ext i j
    simp [S, z, pair, Function.uncurry]
    rfl
  intro h
  have hh := congrArg (eval z) h
  rw [map_mul, RingHom.map_det, RingHom.map_det, hl, hr, det_one, det_one,
    one_mul, map_zero] at hh
  exact one_ne_zero hh

end MMField.Descent
