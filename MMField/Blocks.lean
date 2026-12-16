module

public import MMField.Basic

@[expose] public section

/-! Block decomposition and restriction in the width coordinate. -/

noncomputable section
namespace MMField

variable {K : Type*} [Field K] {p q m n r t : ℕ}

def cols (f : Fin m → Fin n) : Mat K q n →ₗ[K] Mat K q m where
  toFun B := Matrix.of fun i j => B i (f j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cols_apply (f : Fin m → Fin n) (B : Mat K q n) (i j) :
    cols f B i j = B i (f j) := rfl

def join (C : Mat K p m) (D : Mat K p n) : Mat K p (m+n) :=
  Matrix.of fun i => Fin.append (C i) (D i)

omit [Field K] in
@[simp] theorem join_left (C : Mat K p m) (D : Mat K p n) (i j) :
    join C D i (Fin.castAdd n j) = C i j := Fin.append_left _ _ _

omit [Field K] in
@[simp] theorem join_right (C : Mat K p m) (D : Mat K p n) (i j) :
    join C D i (Fin.natAdd m j) = D i j := Fin.append_right _ _ _

theorem HasFormula.blocks (hm : HasFormula K p q m r) (hn : HasFormula K p q n t) :
    HasFormula K p q (m+n) (r+t) := by
  obtain ⟨a, b, C, h⟩ := hm
  obtain ⟨a', b', D, h'⟩ := hn
  let l : Mat K q (m+n) →ₗ[K] Mat K q m := cols (Fin.castAdd n)
  let d : Mat K q (m+n) →ₗ[K] Mat K q n := cols (Fin.natAdd m)
  refine formula_of_fintype (ι := Fin r ⊕ Fin t) (by simp) (Sum.elim a a')
    (Sum.elim (fun i => (b i).comp l) (fun i => (b' i).comp d))
    (Sum.elim (fun i => join (C i) (0 : Mat K p n))
      (fun i => join (0 : Mat K p m) (D i))) ?_
  intro A B
  rw [Fintype.sum_sum_type]
  ext i j
  cases j using Fin.addCases with
  | left j =>
    simpa [Matrix.mul_apply, Matrix.sum_apply, l] using
      congrArg (fun M => M i j) (h A (l B))
  | right j =>
    simpa [Matrix.mul_apply, Matrix.sum_apply, d] using
      congrArg (fun M => M i j) (h' A (d B))

theorem rank_subadditive (K : Type*) [Field K] (p q m n : ℕ) :
    rank K p q (m+n) ≤ rank K p q m + rank K p q n :=
  ((optimal K p q m).blocks (optimal K p q n)).rank_le

theorem HasFormula.restrict (h : HasFormula K p q (m+n) r) :
    HasFormula K p q m r := by
  obtain ⟨a, b, C, h⟩ := h
  let z : Mat K q m →ₗ[K] Mat K q (m+n) :=
    { toFun := fun B => join B 0
      map_add' := by
        intro B D
        ext i j
        cases j using Fin.addCases <;> simp
      map_smul' := by
        intro x B
        ext i j
        cases j using Fin.addCases <;> simp }
  refine ⟨a, fun i => (b i).comp z, fun i => cols (Fin.castAdd n) (C i), ?_⟩
  intro A B
  have hz : ∀ i j, z B i (Fin.castAdd n j) = B i j := fun i j => join_left B 0 i j
  ext i j
  simpa [Matrix.mul_apply, Matrix.sum_apply, hz] using
    congrArg (fun M => M i (Fin.castAdd n j)) (h A (z B))

theorem rank_mono_width (K : Type*) [Field K] (p q : ℕ) : Monotone (rank K p q) := by
  intro m n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (optimal K p q (m+k)).restrict.rank_le

theorem rank_repeat (K : Type*) [Field K] (p q m n : ℕ) :
    rank K p q (n*m) ≤ n * rank K p q m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rank_subadditive K p q (n*m) m).trans (Nat.add_le_add_right ih _)

end MMField
