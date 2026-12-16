module

public import MMField.Basic

@[expose] public section

/-!
Coordinate criterion for a formula. Testing the input matrix units gives
scalar equations over the original field. These equations make arbitrary
changes of base field and permutations of the tensor factors transparent.
-/

noncomputable section
namespace MMField

variable {K L : Type*} [Field K] [Field L] {p q m r : ℕ}

def form (U : Mat K p q) : Mat K p q →ₗ[K] K :=
  ∑ i, ∑ j, U i j • Matrix.entryLinearMap K K i j

@[simp] theorem form_single (U : Mat K p q) (i j) (x : K) :
    form U (Matrix.single i j x) = U i j * x := by
  simp [form, LinearMap.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_irrel]

def Equations (U : Fin r → Mat K p q) (V : Fin r → Mat K q m)
    (W : Fin r → Mat K p m) : Prop :=
  ∀ i j k l u v,
    ∑ t, U t i j * V t k l * W t u v =
      if i = u ∧ j = k ∧ l = v then 1 else 0

def Coefficients (K : Type*) [Field K] (p q m r : ℕ) : Prop :=
  ∃ (U : Fin r → Mat K p q) (V : Fin r → Mat K q m) (W : Fin r → Mat K p m),
    Equations U V W

theorem unit_product (i : Fin p) (j k : Fin q) (l : Fin m) (u v) :
    ((Matrix.single i j (1 : K)) * Matrix.single k l (1 : K)) u v =
      if i = u ∧ j = k ∧ l = v then (1 : K) else 0 := by
  by_cases hj : j = k
  · subst k
    simp [Matrix.single_mul_single_same, Matrix.single_apply]
  · simp [Matrix.single_mul_single_of_ne _ _ _ _ hj, hj]

theorem HasFormula.coefficients (h : HasFormula K p q m r) : Coefficients K p q m r := by
  obtain ⟨a, b, W, h⟩ := h
  refine ⟨fun t => Matrix.of fun i j => a t (Matrix.single i j 1),
          fun t => Matrix.of fun k l => b t (Matrix.single k l (1 : K)), W, ?_⟩
  intro i j k l u v
  have H := congrArg (fun M => M u v) (h (Matrix.single i j 1) (Matrix.single k l (1 : K)))
  simpa only [Matrix.of_apply, unit_product, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using H.symm

theorem Equations.eval {U : Fin r → Mat K p q} {V : Fin r → Mat K q m}
    {W : Fin r → Mat K p m} (h : Equations U V W) (A : Mat K p q) (B : Mat K q m) :
    A * B = ∑ t, (form (U t) A * form (V t) B) • W t := by
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A D hA hD =>
    rw [Matrix.add_mul, hA, hD]
    simp only [map_add, add_mul, add_smul, Finset.sum_add_distrib]
  | h_std_basis i j x =>
    induction B using Matrix.induction_on' with
    | h_zero => simp
    | h_add B D hB hD =>
      rw [Matrix.mul_add, hB, hD]
      simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
    | h_std_basis k l y =>
      have e : (Matrix.single i j (1 : K)) * Matrix.single k l (1 : K) =
          ∑ t, (U t i j * V t k l) • W t := by
        ext u v
        simpa only [unit_product, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          using (h i j k l u v).symm
      have ex : Matrix.single i j x = x • Matrix.single i j (1 : K) := by
        simp [Matrix.smul_single]
      have ey : Matrix.single k l y = y • Matrix.single k l (1 : K) := by
        simp [Matrix.smul_single]
      simp only [form_single]
      rw [ex, ey, Matrix.smul_mul, Matrix.mul_smul, e]
      simp only [Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      ac_rfl

theorem Coefficients.formula (h : Coefficients K p q m r) : HasFormula K p q m r := by
  obtain ⟨U, V, W, h⟩ := h
  exact ⟨fun t => form (U t), fun t => form (V t), W, h.eval⟩

theorem coefficients_iff : Coefficients K p q m r ↔ HasFormula K p q m r :=
  ⟨Coefficients.formula, HasFormula.coefficients⟩

theorem HasFormula.baseChange (f : K →+* L) (h : HasFormula K p q m r) :
    HasFormula L p q m r := by
  obtain ⟨U,V,W,h⟩ := h.coefficients
  apply Coefficients.formula
  refine ⟨fun t => (U t).map f, fun t => (V t).map f, fun t => (W t).map f, ?_⟩
  intro i j k l u v
  simpa [map_sum, map_mul, apply_ite f] using congrArg f (h i j k l u v)

theorem rank_baseChange (f : K →+* L) (p q m : ℕ) : rank L p q m ≤ rank K p q m :=
  ((optimal K p q m).baseChange f).rank_le

theorem rank_equiv (e : K ≃+* L) (p q m : ℕ) : rank K p q m = rank L p q m :=
  le_antisymm (rank_baseChange e.symm.toRingHom p q m) (rank_baseChange e.toRingHom p q m)

theorem HasFormula.swap_outer (h : HasFormula K p q m r) : HasFormula K m q p r := by
  obtain ⟨U,V,W,h⟩ := h.coefficients
  apply Coefficients.formula
  refine ⟨fun t => (V t).transpose, fun t => (U t).transpose, fun t => (W t).transpose, ?_⟩
  intro i j k l u v
  simpa [mul_comm, mul_left_comm, mul_assoc, eq_comm, and_comm, and_left_comm, and_assoc]
    using h l k j i v u

theorem HasFormula.swap_first (h : HasFormula K p q m r) : HasFormula K q p m r := by
  obtain ⟨U,V,W,h⟩ := h.coefficients
  apply Coefficients.formula
  refine ⟨fun t => (U t).transpose, W, V, ?_⟩
  intro i j k l u v
  simpa [mul_comm, mul_left_comm, mul_assoc, eq_comm, and_comm, and_left_comm, and_assoc]
    using h j i u v k l

variable (K) in
theorem rank_swap_outer (p q m : ℕ) : rank K p q m = rank K m q p :=
  le_antisymm (optimal K m q p).swap_outer.rank_le (optimal K p q m).swap_outer.rank_le

variable (K) in
theorem rank_swap_first (p q m : ℕ) : rank K p q m = rank K q p m :=
  le_antisymm (optimal K q p m).swap_first.rank_le (optimal K p q m).swap_first.rank_le

variable (K) in
theorem rank_swap_last (p q m : ℕ) : rank K p q m = rank K p m q := by
  rw [rank_swap_first, rank_swap_outer, rank_swap_first K m]

end MMField
