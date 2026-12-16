module

public import MMField.Coefficients
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Encoding into coordinatewise products, with no basis assumptions about
the linear forms of the algorithm. -/

noncomputable section
namespace MMField

abbrev Vec (K : Type*) (r : ℕ) := Fin r → K

structure Scheme (K : Type*) [Field K] (p q m r : ℕ) where
  α : Mat K p q →ₗ[K] Vec K r
  β : Mat K q m →ₗ[K] Vec K r
  W : Vec K r →ₗ[K] Mat K p m
  eval : ∀ A B, W (α A * β B) = A * B

variable {K : Type*} [Field K] {p q m r : ℕ}

def decode (C : Fin r → Mat K p m) : Vec K r →ₗ[K] Mat K p m where
  toFun x := ∑ i, x i • C i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem HasFormula.scheme (h : HasFormula K p q m r) : Nonempty (Scheme K p q m r) := by
  obtain ⟨a,b,C,h⟩ := h
  exact ⟨⟨LinearMap.pi a, LinearMap.pi b, decode C, fun A B => (h A B).symm⟩⟩

namespace Scheme
variable (S : Scheme K p q m r)
include S

theorem formula : HasFormula K p q m r := by
  refine ⟨fun i => (LinearMap.proj i).comp S.α, fun i => (LinearMap.proj i).comp S.β,
    fun i => S.W (Pi.single i 1), ?_⟩
  intro A B
  rw [← S.eval]
  simp only [← map_smul, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem β_injective (hp : 0 < p) : Function.Injective S.β := by
  intro B D he
  let i : Fin p := ⟨0,hp⟩
  ext j l
  have H := (S.eval (Matrix.single i j 1) B).symm.trans
    ((congrArg (fun z => S.W (S.α (Matrix.single i j 1) * z)) he).trans
      (S.eval (Matrix.single i j 1) D))
  simpa only [Matrix.single_mul_apply_same, one_mul] using congrArg (fun M => M i l) H

theorem W_surjective (hq : 0 < q) : Function.Surjective S.W := by
  intro M
  induction M using Matrix.induction_on' with
  | h_zero => exact ⟨0, map_zero S.W⟩
  | h_add M N hM hN =>
    obtain ⟨x, rfl⟩ := hM
    obtain ⟨y, rfl⟩ := hN
    exact ⟨x+y, map_add S.W _ _⟩
  | h_std_basis i l x =>
    let j : Fin q := ⟨0,hq⟩
    refine ⟨S.α (Matrix.single i j x) * S.β (Matrix.single j l 1), ?_⟩
    rw [S.eval, Matrix.single_mul_single_same, mul_one]

theorem input_le (hp : 0 < p) : q*m ≤ r := by
  simpa [Mat, Vec, Module.finrank_matrix, Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (S.β_injective hp)

theorem output_le (hq : 0 < q) : p*m ≤ r := by
  simpa [Mat, Vec, Module.finrank_matrix, Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_surjective (S.W_surjective hq)

end Scheme

theorem scheme_iff : Nonempty (Scheme K p q m r) ↔ HasFormula K p q m r :=
  ⟨fun ⟨S⟩ => S.formula, HasFormula.scheme⟩

theorem rank_output (K : Type*) [Field K] (p : ℕ) {q : ℕ} (m : ℕ) (hq : 0 < q) :
    p*m ≤ rank K p q m := by
  obtain ⟨S⟩ := (optimal K p q m).scheme
  exact S.output_le hq

theorem rank_lower (K : Type*) [Field K] {p q m : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) :
    max (p*q) (max (p*m) (q*m)) ≤ rank K p q m := by
  refine max_le ?_ (max_le (rank_output K p m hq) ?_)
  · rw [rank_swap_last]
    exact rank_output K p q hm
  · rw [rank_swap_first]
    exact rank_output K q m hp

@[simp] theorem rank_outer (K : Type*) [Field K] (p m : ℕ) :
    rank K p 1 m = p*m := by
  exact Nat.le_antisymm (by simpa using rank_le_naive K p 1 m)
    (rank_output K p m Nat.one_pos)

@[simp] theorem rank_one_column (K : Type*) [Field K] (p q : ℕ) :
    rank K p q 1 = p*q := by rw [rank_swap_last, rank_outer]

@[simp] theorem rank_one_row (K : Type*) [Field K] (q m : ℕ) :
    rank K 1 q m = q*m := by rw [rank_swap_first, rank_outer]

end MMField
