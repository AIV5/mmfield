module

public import Mathlib.LinearAlgebra.Matrix.Bilinear

@[expose] public section

/-!
Basic interface for exact bilinear complexity. All three dimensions and the
length may vanish. Scalar products used in the final linear reconstruction
are free. All coefficient maps are linear over the stated base field.
-/

noncomputable section
namespace MMField

abbrev Mat (K : Type*) (p q : ℕ) := Matrix (Fin p) (Fin q) K

def HasFormula (K : Type*) [Field K] (p q m r : ℕ) : Prop :=
  ∃ (a : Fin r → (Mat K p q →ₗ[K] K))
    (b : Fin r → (Mat K q m →ₗ[K] K))
    (W : Fin r → Mat K p m),
    ∀ A B, A * B = ∑ i, (a i A * b i B) • W i

variable {K : Type*} [Field K] {p q m n r t : ℕ}

theorem formula_of_fintype {ι : Type*} [Fintype ι] (hc : Fintype.card ι = r)
    (a : ι → (Mat K p q →ₗ[K] K)) (b : ι → (Mat K q m →ₗ[K] K))
    (W : ι → Mat K p m)
    (h : ∀ A B, A * B = ∑ i, (a i A * b i B) • W i) :
    HasFormula K p q m r := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, b ∘ e, W ∘ e, fun A B => (h A B).trans ?_⟩
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem HasFormula.pad (h : HasFormula K p q m r) (le : r ≤ t) :
    HasFormula K p q m t := by
  obtain ⟨a, b, W, h⟩ := h
  refine formula_of_fintype (ι := Fin r ⊕ Fin (t-r)) (by simp [Nat.add_sub_of_le le])
    (Sum.elim a 0) (Sum.elim b 0) (Sum.elim W 0) ?_
  intro A B
  rw [Fintype.sum_sum_type]
  simpa using h A B

theorem naive (K : Type*) [Field K] (p q m : ℕ) : HasFormula K p q m (p*q*m) := by
  refine formula_of_fintype (ι := Fin q × Fin p × Fin m)
    (by simp [Nat.mul_left_comm, Nat.mul_comm])
    (fun z => Matrix.entryLinearMap K K z.2.1 z.1)
    (fun z => Matrix.entryLinearMap K K z.1 z.2.2)
    (fun z => Matrix.single z.2.1 z.2.2 1) ?_
  intro A B
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.single_apply,
    ite_and, Finset.sum_ite_irrel]

theorem formula_exists (K : Type*) [Field K] (p q m : ℕ) : ∃ r, HasFormula K p q m r :=
  ⟨_, naive K p q m⟩

open Classical in
def rank (K : Type*) [Field K] (p q m : ℕ) : ℕ :=
  Nat.find (formula_exists K p q m)

theorem optimal (K : Type*) [Field K] (p q m : ℕ) :
    HasFormula K p q m (rank K p q m) := by
  classical
  exact Nat.find_spec (formula_exists K p q m)

theorem HasFormula.rank_le (h : HasFormula K p q m r) : rank K p q m ≤ r := by
  classical
  exact Nat.find_min' (formula_exists K p q m) h

theorem hasFormula_iff : HasFormula K p q m r ↔ rank K p q m ≤ r :=
  ⟨HasFormula.rank_le, fun h => (optimal K p q m).pad h⟩

theorem rank_le_naive (K : Type*) [Field K] (p q m : ℕ) : rank K p q m ≤ p*q*m :=
  (naive K p q m).rank_le

@[simp] theorem rank_zero_left (K : Type*) [Field K] (q m : ℕ) : rank K 0 q m = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using rank_le_naive K 0 q m)

@[simp] theorem rank_zero_inner (K : Type*) [Field K] (p m : ℕ) : rank K p 0 m = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using rank_le_naive K p 0 m)

@[simp] theorem rank_zero_right (K : Type*) [Field K] (p q : ℕ) : rank K p q 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using rank_le_naive K p q 0)

end MMField
