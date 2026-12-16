module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
A finite-dimensional form of the minimal growth argument of Petridis.
The operators are elements of a commutative algebra, acting by multiplication.
Dimension estimates are in natural numbers, with rational numbers only used
to select a subspace of minimum expansion.
-/

noncomputable section
namespace MMField.Growth

open Module Submodule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem rank_restrict {F : Type*} [AddCommGroup F] [Module K F]
    (T : E →ₗ[K] F) (V : Submodule K E) :
    finrank K (V.map T) + finrank K (V ⊓ LinearMap.ker T : Submodule K E) = finrank K V := by
  have h := (T.comp V.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp] at h
  have e := (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : V ⊓ LinearMap.ker T ≤ V)).finrank_eq
  have hu : V.comap V.subtype = ⊤ := by ext x; simp
  rw [comap_inf, hu, top_inf_eq] at e
  rw [← e]
  exact h

theorem gain (T : E →ₗ[K] E) (D V : Submodule K E) :
    finrank K (D ⊔ V.map T : Submodule K E) +
      finrank K (V ⊓ D.comap T : Submodule K E) = finrank K D + finrank K V := by
  have he : (V ⊓ D.comap T : Submodule K E).map T = D ⊓ V.map T := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy,hD⟩, rfl⟩
      exact ⟨hD,y,hy,rfl⟩
    · rintro ⟨hd,y,hy,rfl⟩
      exact ⟨y,⟨hy,hd⟩,rfl⟩
  have hk : LinearMap.ker T ≤ D.comap T := by
    intro x hx
    rw [mem_comap, LinearMap.mem_ker.mp hx]
    exact D.zero_mem
  have h₁ := rank_restrict T (V ⊓ D.comap T)
  rw [he, inf_assoc, inf_eq_right.mpr hk] at h₁
  have h₂ := rank_restrict T V
  have h₃ := D.finrank_sup_add_finrank_inf_eq (V.map T)
  omega

end MMField.Growth

namespace MMField.Growth

open Module Submodule

variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [FiniteDimensional K E]

theorem growth_step (A V : Submodule K E)
    (hmin : ∀ X ≤ V, finrank K (A*V) * finrank K X ≤ finrank K (A*X) * finrank K V)
    (C : Submodule K E) :
    finrank K (C*(A*V)) * finrank K V ≤ finrank K (A*V) * finrank K (C*V) := by
  have hfg : C.FG := Module.Finite.iff_fg.mp inferInstance
  induction C, hfg using Submodule.fg_sup_span_induction with
  | bot => rw [Submodule.bot_mul, Submodule.bot_mul]; simp
  | sup C x _ ih =>
    let T := LinearMap.mulLeft K x
    have e (D : Submodule K E) : (K ∙ x) * D = D.map T := by
      ext y
      exact Submodule.mem_span_singleton_mul
    let X := V ⊓ (C*V).comap T
    let Y := (A*V) ⊓ (C*(A*V)).comap T
    have hXY : A * X ≤ Y := by
      refine Submodule.mul_le.mpr ?_
      intro a ha v hv
      refine ⟨mul_mem_mul ha hv.1, ?_⟩
      change T (a*v) ∈ C*(A*V)
      rw [show T (a*v) = a * T v from mul_left_comm _ _ _, mul_left_comm C A V]
      exact mul_mem_mul ha hv.2
    have h := (hmin X inf_le_left).trans
      (Nat.mul_le_mul_right _ (finrank_mono hXY))
    have hg := congrArg (fun z : ℕ => z * finrank K V) (gain T (C*(A*V)) (A*V))
    have hg' := congrArg (fun z : ℕ => finrank K (A*V) * z) (gain T (C*V) V)
    rw [Submodule.sup_mul, Submodule.sup_mul, e, e]
    dsimp only [X,Y] at h
    simp only [Nat.add_mul, Nat.mul_add] at hg hg'
    omega

/-- Only bounded integers occur as numerators and denominators. -/
theorem min_pair {ι : Type*} (P : ι → Prop) (a b : ι → ℕ) (n : ℕ)
    (bound : ∀ i, a i ≤ n ∧ b i ≤ n) (i : ι) (hi : P i) (hp : 0 < b i) :
    ∃ j, P j ∧ 0 < b j ∧ ∀ k, P k → a j * b k ≤ a k * b j := by
  let S : Set (ℕ × ℕ) := {z | ∃ j, P j ∧ 0 < b j ∧ (a j, b j) = z}
  have hs : S.Finite := by
    refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_
    rintro z ⟨j, _, _, rfl⟩
    exact bound j
  have hn : S.Nonempty := ⟨_, i, hi, hp, rfl⟩
  obtain ⟨z, ⟨j,hj,hpos,rfl⟩, h⟩ :=
    Set.exists_min_image S (fun z => (z.1 : ℚ) / z.2) hs hn
  refine ⟨j, hj, hpos, ?_⟩
  intro k hk
  by_cases h0 : b k = 0
  · simp [h0]
  have hK : 0 < b k := Nat.pos_of_ne_zero h0
  have he : (a j : ℚ) / b j ≤ (a k : ℚ) / b k := h _ ⟨k, hk, hK, rfl⟩
  have ht := (div_le_div_iff₀ (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hK)).mp he
  exact_mod_cast ht

theorem minimum (A U : Submodule K E) (hu : 0 < finrank K U) :
    ∃ V ≤ U, 0 < finrank K V ∧
      ∀ X ≤ U, finrank K (A*V) * finrank K X ≤ finrank K (A*X) * finrank K V :=
  min_pair (fun X => X ≤ U) (fun X => finrank K (A*X)) (fun X => finrank K X)
    (finrank K E) (fun X => ⟨(A*X).finrank_le, X.finrank_le⟩) U le_rfl hu

/-- Linear minimal growth, in a denominator-free form. The same subspace
works simultaneously for all powers of the operator space. -/
theorem petridis (A U : Submodule K E) (hu : 0 < finrank K U) :
    ∃ V ≤ U, 0 < finrank K V ∧ ∀ j : ℕ,
      finrank K (A^j * V) * (finrank K U)^j ≤ (finrank K (A*U))^j * finrank K V := by
  obtain ⟨V,hV,hv,h⟩ := minimum A U hu
  refine ⟨V,hV,hv,?_⟩
  intro j
  induction j with
  | zero => rw [pow_zero, one_mul]; simp
  | succ j ih =>
    have step := growth_step A V (fun X hX => h X (hX.trans hV)) (A^j)
    have h₁ := Nat.mul_le_mul_right (finrank K U) step
    have h₂ := Nat.mul_le_mul_right (finrank K (A^j * V)) (h U le_rfl)
    rw [Nat.mul_right_comm (finrank K (A*V))] at h₁
    have h₃ := h₁.trans h₂
    rw [Nat.mul_right_comm, Nat.mul_right_comm (finrank K (A*U))] at h₃
    have h₄ := Nat.le_of_mul_le_mul_right h₃ hv
    rw [pow_succ, mul_assoc (A^j), pow_succ', pow_succ', ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h₄).trans (by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih)

/-- A uniform expansion at a single power forces first-step expansion. -/
theorem power_lower (A U : Submodule K E) (hu : 0 < finrank K U) (j p : ℕ)
    (expand : ∀ V ≤ U, 0 < finrank K V → p * finrank K V ≤ finrank K (A^j * V)) :
    p * (finrank K U)^j ≤ (finrank K (A*U))^j := by
  obtain ⟨V,hV,hv,h⟩ := petridis A U hu
  have h' := (Nat.mul_le_mul_right _ (expand V hV hv)).trans (h j)
  rw [Nat.mul_right_comm] at h'
  exact Nat.le_of_mul_le_mul_right h' hv

end MMField.Growth
