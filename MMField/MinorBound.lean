module

public import MMField.MinorObservations

@[expose] public section

/-! The 4 by 2 exceptional step. Twelve distinct translations are
controlled by only three moments of the stationary space. -/

noncomputable section
namespace MMField
open LinearMap Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem three_moments (s : Fin 12 → K) (U : Fin 12 → Submodule K V)
    (hi : ∀ x : Fin 12 → V, (∀ l, x l ∈ U l) → ∑ l, x l = 0 →
      ∑ l, s l • x l = 0 → ∑ l, (s l)^2 • x l = 0 → ∀ l, x l = 0) :
    ∑ l, finrank K (U l) ≤ 3*finrank K V := by
  let L (l) : (∀ j, U j) →ₗ[K] V := (U l).subtype.comp (LinearMap.proj l)
  let f : (∀ j, U j) →ₗ[K] V × V × V :=
    (∑ l, L l).prod ((∑ l, s l • L l).prod (∑ l, (s l)^2 • L l))
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h₀ : (∑ l, L l) x = 0 := congrArg Prod.fst hx
    have h₁ : (∑ l, s l • L l) x = 0 := congrArg (fun z => z.2.1) hx
    have h₂ : (∑ l, (s l)^2 • L l) x = 0 := congrArg (fun z => z.2.2) hx
    simp only [LinearMap.sum_apply,LinearMap.smul_apply] at h₀ h₁ h₂
    funext j
    exact Subtype.ext (hi (fun l => (x l).val) (fun l => (x l).property) h₀ h₁ h₂ j)
  have he := LinearMap.finrank_le_finrank_of_injective hf
  rw [finrank_pi_fintype,finrank_prod,finrank_prod] at he
  omega

namespace Pencil
variable {m r δ : ℕ} (C : Pencil K 3 m r)

theorem twelve [Infinite K] : ∃ s : Fin 12 → K, Function.Injective s ∧ ∀ l, C.regular (s l) := by
  have he : {s : K | C.regular s}ᶜ.Finite := C.regular_cofinite
  have hi : {s : K | C.regular s}.Infinite := by simpa using he.infinite_compl
  have : Infinite {s : K // C.regular s} := hi.to_subtype
  let e := Infinite.natEmbedding {s : K // C.regular s}
  exact ⟨fun i => (e i.val).val,fun _ _ h => Fin.ext (e.injective (Subtype.ext h)),
    fun i => (e i.val).property⟩

theorem rho_bound [Infinite K] (hδ : r = 6*m+δ) (i) : C.rho i ≤ 7205944*δ := by
  obtain ⟨s,hi,hs⟩ := C.twelve
  choose U hu hlo using fun l => C.lifted hδ i (hs l)
  have ht := three_moments s U (fun x hx h₀ h₁ h₂ =>
    C.obs_independent i s hs hi x (fun l => hlo l _ (hx l))
      (fun j _ => C.obs_moments i s x h₀ h₁ h₂ j))
  have he := Finset.sum_le_sum (s:=Finset.univ) fun l _ => hu l
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at he
  change _ ≤ 3*C.rho i at ht
  omega

theorem common_bound [Infinite K] (hδ : r = 6*m+δ) :
    m ≤ finrank K C.N + 2401989*δ := by
  have := C.initial_bound hδ 0
  have := C.rho_bound hδ 0
  omega

theorem small_four [Infinite K] (hδ : r = 6*m+δ) : C.Small (2401989*δ) := by
  let L := (LinearMap.proj 0).comp C.N.subtype
  have hi : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    funext j
    rw [show j=0 by omega]
    exact he
  intro i
  refine ⟨LinearMap.range L,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi,show finrank K (Vec K m) = m by simp [Vec]]
    exact C.common_bound hδ
  · rintro _ ⟨x,rfl⟩
    obtain ⟨Q,hQ⟩ := C.normal.lift_diagonals
    exact ⟨Q i x 0,hQ i x⟩

end Pencil

theorem rank_full_four (K : Type*) [Field K] {m n : ℕ}
    (hsize : rank K 4 2 m < (n+1)^7) :
    m ≤ 120099450000 * 8^4 * n * (rank K 4 2 m-6*m) := by
  have hb : 6*m ≤ rank K 4 2 m :=
    rank_baseline K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide) m
  obtain ⟨S⟩ := ((optimal K 4 2 m).baseChange (algebraMap K (AlgebraicClosure K))).scheme
  obtain ⟨C⟩ := S.pencil (d:=3)
  have hδ := (Nat.add_sub_of_le hb).symm
  have he := C.budget (by decide) hδ (b:=2401989*(rank K 4 2 m-6*m)) (by omega)
    (C.thin_of_shift (fun s hs => (C.shift s hs).small_four hδ)) hsize
  exact he.trans (le_of_eq (by ring))

end MMField
