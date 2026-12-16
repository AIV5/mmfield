module

public import MMField.JetTest

@[expose] public section

/-! Expansion forced by a detector. Choosing pivot coordinates only
uses injectivity of the first projection on the given subspace. -/

noncomputable section
namespace MMField.Jets

open Module MvPolynomial Filter
variable {K ι σ ν : Type*} [Field K] [Fintype σ] {s n t : ℕ}

structure Faithful (U : Submodule K (Space K ι σ ν)) : Prop where
  first : ∀ x ∈ U, x.1 = 0 → x = 0
  joint : ∀ x : σ → Space K ι σ ν, (∀ i, x i ∈ U) →
    (∀ a, ∑ i, (x i).2.2 i a = 0) → ∀ i, x i = 0

theorem Faithful.mono {U W : Submodule K (Space K ι σ ν)}
    (h : Faithful U) (le : W ≤ U) : Faithful W :=
  ⟨fun x hx => h.first x (le hx),fun x hx => h.joint x (fun i => le (hx i))⟩

theorem Faithful.pivot {U : Submodule K (Space K ι σ ν)} [FiniteDimensional K U]
    (h : Faithful U) (hd : finrank K U = s) :
    ∃ (e : Fin s → ι) (F : (Fin s → K) →ₗ[K] Space K ι σ ν),
      LinearMap.range F = U ∧ (∀ x, pick K σ ν e (F x) = x) ∧ independent (corrections F) := by
  let f := fun i => (LinearMap.proj i).comp
    ((LinearMap.fst K (ι → K) ((ν → K) × (σ → ν → K))).comp U.subtype)
  have he : ∀ x, (∀ i, f i x = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    apply h.first x x.property
    exact funext hx
  obtain ⟨e,he⟩ := samples f he hd
  let B := LinearEquiv.ofBijective ((pick K σ ν e).comp U.subtype) he
  let F := U.subtype.comp B.symm.toLinearMap
  have hp (x) : pick K σ ν e (F x) = x := B.apply_symm_apply x
  refine ⟨e,F,?_,hp,?_⟩
  · unfold F
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr B.symm.surjective,
      Submodule.map_top,U.range_subtype]
  · intro x hx
    have hh := h.joint (fun i => F (x i)) (fun i => (B.symm (x i)).property) hx
    funext i
    exact (hp _).symm.trans ((congrArg (pick K σ ν e) (hh i)).trans (map_zero _))

theorem test_dimension [Fintype ι] [Fintype ν]
    (z : ι → σ → K) (c : ν → ι) (e : Fin s → ι)
    (F : (Fin s → K) →ₗ[K] Space K ι σ ν)
    (hp : ∀ x, pick K σ ν e (F x) = x)
    (A B : MvPolynomial σ K) (g : ι → K) (f : σ → ι → K)
    (hA : A.totalDegree ≤ t) (hB : B.totalDegree ≤ t)
    (he : ∀ a, value (z a) B ≠ 0 ∧ value (z a) B * g a = value (z a) A ∧
        ∀ i, value (z a) B * f i a =
          deriv (z a) i A - deriv (z a) i B * g a)
    (hi : Function.Injective (test c e F g f)) :
    s ≤ (Fintype.card σ+1) *
      finrank K ↥((expandSpace z c)^[t] (LinearMap.range F) ⊓ LinearMap.ker (pick K σ ν e)) := by
  let E := (expandSpace z c)^[t] (LinearMap.range F) ⊓ LinearMap.ker (pick K σ ν e)
  let d := fun a => value (z (c a)) B
  let T := (LinearMap.mulLeft K d).comp (test c e F g f)
  have hinj : Function.Injective T := by
    intro x y heq
    apply hi
    funext a
    exact mul_left_cancel₀ (he (c a)).1 (congrFun heq a)
  have hle : LinearMap.range T ≤ LinearMap.range (collect E) := by
    rintro _ ⟨x,rfl⟩
    exact test_mem z c e F hp A B g f hA hB he x
  have hh := (Submodule.finrank_mono hle).trans (collect E).finrank_range_le
  rw [LinearMap.finrank_range_of_inj hinj,finrank_prod] at hh
  simpa [finrank_pi_fintype,Nat.add_mul,add_comm,E] using hh

theorem expansion [Fintype ι] [Fintype ν] [IsAlgClosed K] (z : ι → σ → K) (c : ν → ι)
    (hsize : Fintype.card ι < (n+1)^Fintype.card σ)
    (U : Submodule K (Space K ι σ ν)) (hu : Faithful U) :
    (Fintype.card σ+2)*finrank K U ≤ (Fintype.card σ+1)*
      finrank K ((expandSpace z c)^[Fintype.card σ*n] U) := by
  obtain ⟨e,F,hF,hp,hz⟩ := hu.pivot rfl
  obtain ⟨A,B,g,f,w,hA,hB,he,hg,hf,hw⟩ := detector z hsize
  have hi := Spec.injective (fun u => test c e F (g u) (f u)) (test c e F 0 w)
    (test_spec c e F hg hf) (test_injective c e F hz hw)
  obtain ⟨u,hu',hinj⟩ := (he.and hi).exists
  have hh := test_dimension z c e F hp (A u) (B u) (g u) (f u) (hA u) (hB u) hu' hinj
  rw [hF] at hh
  let W := (expandSpace z c)^[Fintype.card σ*n] U
  have hW : U ≤ W := monotone_degree z c U (Nat.zero_le _)
  have hr : W.map (pick K σ ν e) = ⊤ := by
    apply top_unique
    exact fun x _ => ⟨F x,hW (hF.le (LinearMap.mem_range_self F x)),hp x⟩
  have hd := Growth.rank_restrict (pick K σ ν e) W
  rw [hr,finrank_top,finrank_pi,Fintype.card_fin] at hd
  change finrank K U ≤ (Fintype.card σ+1)*finrank K ↥(W ⊓ LinearMap.ker (pick K σ ν e)) at hh
  rw [← hd, Nat.mul_add]
  nlinarith only [hh]

end MMField.Jets
