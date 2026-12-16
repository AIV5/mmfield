module

public import MMField.PencilShift

@[expose] public section

/-! Specialization of a pencil modulo the image of another pencil.
The proof only uses minors at zero. -/
noncomputable section
namespace MMField
open LinearMap Module Submodule Filter

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {m r b : ℕ}

namespace Jets.Spec

theorem rank [Infinite K] (A : K → V →ₗ[K] Vec K r) (B : V →ₗ[K] Vec K r)
    (h : ∀ x t, Spec (fun s => A s x t) (B x t))
    (ha : ∀ᶠ s in cofinite, finrank K (LinearMap.range (A s)) ≤ b) :
    finrank K (LinearMap.range B) ≤ b := by
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  let e := (finBasis K (LinearMap.range B)).equivFun.symm
  let f := g.comp e.toLinearMap
  have he (x) : B (f x) = (e x).val := congrArg Subtype.val (DFunLike.congr_fun hg (e x))
  have hi : Function.Injective (B.comp f) := by
    intro x y heq
    exact e.injective (Subtype.ext ((he x).symm.trans (heq.trans (he y))))
  have hh := injective (fun s => (A s).comp f) (B.comp f) (fun v i => h (f v) i) hi
  obtain ⟨s,hs,hs'⟩ := (ha.and hh).exists
  have ht := (finrank_mono (LinearMap.range_comp_le_range f (A s))).trans hs
  rw [LinearMap.finrank_range_of_inj hs'] at ht
  simpa only [finrank_pi,Fintype.card_fin] using ht

end Jets.Spec

theorem OnLarge.sup_bound (X A : V →ₗ[K] Vec K r)
    (h : OnLarge K b (fun x => A x ∈ LinearMap.range X)) :
    finrank K (LinearMap.range (X.coprod A)) ≤ finrank K V+b := by
  obtain ⟨U,hu,hU⟩ := h
  have he : U.map A ≤ LinearMap.range X ⊓ LinearMap.range A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hU x hx,LinearMap.mem_range_self _ _⟩
  have hh := finrank_mono he
  have ha := A.finrank_range_add_finrank_ker
  have hb := Growth.rank_restrict A U
  have hc := finrank_mono (inf_le_right : U ⊓ ker A ≤ ker A)
  have hd := X.finrank_range_le
  have hf := (LinearMap.range X).finrank_sup_add_finrank_inf_eq (LinearMap.range A)
  rw [range_coprod]
  omega

theorem OnLarge.specialize [Infinite K]
    (X A : K → V →ₗ[K] Vec K r) (Y B : V →ₗ[K] Vec K r) (hi : Function.Injective Y)
    (hx : ∀ x t, Jets.Spec (fun s => X s x t) (Y x t))
    (ha : ∀ x t, Jets.Spec (fun s => A s x t) (B x t))
    (h : ∀ᶠ s in cofinite, OnLarge K b (fun x => A s x ∈ LinearMap.range (X s))) :
    OnLarge K b (fun x => B x ∈ LinearMap.range Y) := by
  have he : finrank K (LinearMap.range (Y.coprod B)) ≤ finrank K V+b :=
    Jets.Spec.rank (fun s => (X s).coprod (A s)) (Y.coprod B)
      (fun x t => (hx x.1 t).add (ha x.2 t)) (h.mono fun s hs => OnLarge.sup_bound _ _ hs)
  rw [range_coprod,← LinearMap.finrank_range_of_inj hi] at he
  exact OnLarge.into B le_sup_right le_sup_left he

end MMField
