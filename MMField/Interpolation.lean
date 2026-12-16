module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! Extracting exactly dim V sample points from a separating family.
No enumeration of the base field is required. -/

noncomputable section
namespace MMField

open Module Submodule
variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem samples (f : ι → (E →ₗ[K] K))
    (sep : ∀ x, (∀ i, f i x = 0) → x = 0) {n : ℕ} (dim : finrank K E = n) :
    ∃ t : Fin n → ι, Function.Bijective (fun x : E => fun i => f (t i) x) := by
  classical
  have full : span K (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    exact hx (sep x fun i => h _ (Set.mem_range_self i))
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent K (Set.range f)
  rw [full] at hspan
  let _ : Fintype B := @Fintype.ofFinite B hli.finite
  have hr : Set.range (Subtype.val : B → (E →ₗ[K] K)) = B := by
    ext x; exact ⟨fun ⟨b,hb⟩ => hb ▸ b.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have hc : Fintype.card B = n := by
    rw [← finrank_span_eq_card hli, hr, hspan, finrank_top]
    exact Subspace.dual_finrank_eq.trans dim
  let e := (Fintype.equivFinOfCardEq hc).symm
  have he : ∀ b : B, ∃ i, f i = b.val := fun b => hB b.property
  choose t ht using he
  let T : E →ₗ[K] (Fin n → K) := LinearMap.pi fun i => f (t (e i))
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz : span K B ≤ LinearMap.ker (Dual.eval K E x) := by
      apply span_le.mpr
      intro b hb
      obtain ⟨i,hi⟩ := e.surjective (⟨b,hb⟩ : B)
      change b x = 0
      have hxi : f (t (e i)) x = 0 := congrFun hx i
      rwa [ht, hi] at hxi
    rw [hspan] at hz
    exact sep x fun i => LinearMap.mem_ker.mp (hz (mem_top (x := f i)))
  have heq : finrank K E = finrank K (Fin n → K) := by simp [dim]
  exact ⟨t ∘ e, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi⟩

open MvPolynomial
variable {σ : Type*}

structure Interpolation (V : Submodule K (MvPolynomial σ K)) (n : ℕ) where
  pt : Fin n → (σ → K)
  pol : Fin n → MvPolynomial σ K
  mem : ∀ i, pol i ∈ V
  delta : ∀ i j, eval (pt j) (pol i) = if i = j then 1 else 0
  expand : ∀ P ∈ V, P = ∑ i, eval (pt i) P • pol i

theorem interpolate (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V]
    {n : ℕ} (hd : finrank K V = n)
    (sep : ∀ P ∈ V, (∀ x, eval x P = 0) → P = 0) :
    Nonempty (Interpolation V n) := by
  let f : (σ → K) → (V →ₗ[K] K) :=
    fun z => ((aeval z : MvPolynomial σ K →ₐ[K] K).toLinearMap).comp V.subtype
  have hf (x : V) (z : σ → K) : f z x = eval z (x : MvPolynomial σ K) := by
    change aeval z _ = _
    rw [aeval_eq_eval]
    rfl
  have hs : ∀ x, (∀ z, f z x = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    exact sep x x.property fun z => (hf x z).symm.trans (hx z)
  obtain ⟨pt,h₁,h₂⟩ := samples f hs hd
  have he : ∀ i : Fin n, ∃ x : V, ∀ j, f (pt j) x = if i = j then 1 else 0 := by
    intro i
    obtain ⟨x,hx⟩ := h₂ (fun j => if i = j then 1 else 0)
    exact ⟨x, fun j => congrFun hx j⟩
  choose w hw using he
  refine ⟨⟨pt, fun i => w i, fun i => (w i).property, ?_, ?_⟩⟩
  · intro i j
    rw [← hf, hw]
  · intro P hP
    let x : V := ⟨P,hP⟩
    have hx : x = ∑ i, (f (pt i) x) • w i := by
      apply h₁
      funext j
      simp [map_sum, hw]
    have h := congrArg V.subtype hx
    rw [map_sum] at h
    simp only [map_smul, hf, coe_subtype] at h
    exact h

theorem homogeneous_interpolation (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V]
    {n D : ℕ} (hd : finrank K V = n) (hv : V ≤ homogeneousSubmodule σ K D)
    (hk : (D : Cardinal) ≤ Cardinal.mk K) : Nonempty (Interpolation V n) := by
  apply interpolate V hd
  intro P hp he
  exact IsHomogeneous.eq_zero_of_forall_eval_eq_zero_of_le_card (hv hp) he hk

end MMField
