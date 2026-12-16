module

public import MMField.Boxes

@[expose] public section

/-! Interpolation over the base field and linear decoding. We count
one K-product for each sampled coordinate, even when E is not K. -/

noncomputable section
namespace MMField.Descent
open MvPolynomial Module

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {p q n N : ℕ}

theorem expand_samples {V ι : Type*} [AddCommGroup V] [Module K V]
    (M : Submodule K V) [Module.Finite K M] (hd : finrank K M = N)
    (f : ι → V →ₗ[K] K) (h : ∀ x ∈ M, (∀ i, f i x = 0) → x = 0) :
    ∃ (t : Fin N → ι) (D : Fin N → V),
      ∀ x ∈ M, ∑ i, f (t i) x • D i = x := by
  let g := fun i => (f i).comp M.subtype
  have hs : ∀ x, (∀ i, g i x = 0) → x = 0 :=
    fun x hx => Subtype.ext (h x x.property hx)
  obtain ⟨t,hi,hu⟩ := samples g hs hd
  have he : ∀ i : Fin N, ∃ d : M, ∀ j, g (t j) d = if i = j then 1 else 0 := by
    intro i
    obtain ⟨x,hx⟩ := hu (fun j => if i = j then 1 else 0)
    exact ⟨x, fun j => congrFun hx j⟩
  choose d hd' using he
  refine ⟨t,fun i => (d i).val, ?_⟩
  intro x hx
  let y : M := ⟨x,hx⟩
  have h' : ∑ i, g (t i) y • d i = y := by
    apply hi
    funext j
    simp [map_sum, hd']
  have hh := congrArg M.subtype h'
  rw [map_sum] at hh
  simp only [map_smul] at hh
  exact hh

/-- At each selected point we also select one K-linear functional on E.
The first coefficient can be pulled through it because it belongs to K. -/
theorem resample [Module.Finite K E] (T : Finset K)
    (hT : Fintype.card (Vars p q) * n < T.card)
    (hd : finrank K (restrictDegree (Vars p q) E n) = N) (U : Mat E p q) :
    ∃ (a : Fin N → Mat K p q) (b : Fin N → Poly E p q →ₗ[K] K)
      (D : Fin N → Poly E p q),
      ∀ i j x, generic U i j * x ∈ restrictDegree _ E n →
        ∑ s, (a s i j * b s x) • D s = generic U i j * x := by
  let M := (restrictDegree (Vars p q) E n).restrictScalars K
  have : Module.Finite K M := (box_dim_base K E (Vars p q) n).1
  let Z := {z : Vars p q → E // Good K U z} × (E →ₗ[K] K)
  let f : Z → Poly E p q →ₗ[K] K := fun t =>
    t.2.comp ((aeval t.1.val : Poly E p q →ₐ[E] E).toLinearMap.restrictScalars K)
  have hf (t : Z) (x) : f t x = t.2 (eval t.1.val x) := by
    change t.2 (aeval t.1.val x) = _
    rw [aeval_eq_eval]
  have hs : ∀ x ∈ M, (∀ t, f t x = 0) → x = 0 := by
    intro x hx ht
    apply separates T hT U hx
    intro z hz
    by_contra he
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero K he
    exact hφ ((hf (⟨z,hz⟩,φ) x).symm.trans (ht _))
  obtain ⟨t,D,hD⟩ := expand_samples M hd f hs
  have hc : ∀ s i j, ∃ k : K, algebraMap K E k =
      eval (t s).1.val (generic U i j) := fun s i j => (t s).1.property i j
  choose a ha using hc
  refine ⟨fun s => Matrix.of (a s), fun s => f (t s), D, ?_⟩
  intro i j x hx
  refine Eq.trans ?_ (hD _ hx)
  apply Finset.sum_congr rfl
  intro s _
  rw [hf, hf, map_mul, ← ha, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

theorem decode (K : Type*) [Field K] [Algebra K E] [Module.Finite K E]
    {c : Poly E p q} (hc : c ≠ 0)
    (hd : finrank K (restrictDegree (Vars p q) E n) = N) :
    ∃ (u : Fin N → Poly E p q) (d : Fin N → Poly E p q →ₗ[K] K),
      (∀ i, u i ∈ restrictDegree _ E n) ∧
      ∀ i j, d j (c * u i) = if i = j then 1 else 0 := by
  subst N
  let M := (restrictDegree (Vars p q) E n).restrictScalars K
  have : Module.Finite K M := (box_dim_base K E (Vars p q) n).1
  let b := finBasis K M
  let f : M →ₗ[K] Poly E p q := (LinearMap.mulLeft K c).comp M.subtype
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (mul_left_cancel₀ hc h)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨fun i => (b i).val, fun j => (b.coord j).comp g, fun i => (b i).property, ?_⟩
  intro i j
  change b.coord j ((g.comp f) (b i)) = _
  rw [hg, LinearMap.id_apply]
  have he (l v : Fin (finrank K M)) : b.coord v (b l) = if l = v then 1 else 0 := by
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact he i j

end MMField.Descent
