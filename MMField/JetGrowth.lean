module

public import MMField.JetExpansion

@[expose] public section

/-! A quantitative first-order growth estimate. The use of a common
error space gives the factor h+2 at degree t. All estimates up to and
including the final dimension inequality are in the natural numbers. -/

noncomputable section
namespace MMField.Jets

open Module Operators
variable {K ι σ ν V : Type*} [Field K] [Fintype σ] [Fintype ι] [Fintype ν]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n t b : ℕ}

private theorem geometric (a b t : ℕ) :
    (a+b)^t*a ≤ a^t*a + t*b*(a+b)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((a+b)^t*a)*a + b*((a+b)^t*a) := by ring
      _ ≤ (a^t*a + t*b*(a+b)^t)*a + b*((a+b)^t*a) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = a^(t+1)*a + (t+1)*b*((a+b)^t*a) := by ring
      _ ≤ _ := by
        rw [pow_succ (a+b)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.le_add_right a b))) _

theorem dimension_of_growth {a h : ℕ} (ha : 0 < a) (H : (h+2)*a^t ≤ (h+1)*(a+b)^t) :
    a ≤ (h+2)*t*b := by
  have hh := Nat.mul_le_mul_left (h+2) (geometric a b t)
  have he := Nat.mul_le_mul_right a H
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (a+b)^t by positivity)
  nlinarith only [hh,he]

/-- Every faithful subspace must have large first-step expansion. -/
theorem growth [IsAlgClosed K] (z : ι → σ → K) (c : ν → ι)
    (hsize : Fintype.card ι < (n+1)^Fintype.card σ)
    (U : Submodule K (Space K ι σ ν)) (hu : Faithful U)
    (hb : finrank K (expandSpace z c U) ≤ finrank K U + b) :
    finrank K U ≤ (Fintype.card σ+2)*(Fintype.card σ*n)*b := by
  rcases Nat.eq_zero_or_pos (finrank K U) with H | H
  · rw [H]; exact Nat.zero_le _
  have hf : (generators z c).Finite := (Set.finite_range _).insert _
  obtain ⟨W,hW,hw,hh⟩ := Operators.petridis _ hf (generators_commute z c) U H
  let t := Fintype.card σ*n
  have hs := expansion z c hsize W (hu.mono hW)
  have ht := (hh t).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb t))
  apply dimension_of_growth H
  apply Nat.le_of_mul_le_mul_right _ hw
  refine le_trans ?_ ((Nat.mul_le_mul_left (Fintype.card σ+1) ht).trans (le_of_eq (by unfold t; ring)))
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ hs).trans (by rw [Nat.mul_assoc]; exact le_rfl)

def errorMap (z : ι → σ → K) (c : ν → ι) (F : V →ₗ[K] Space K ι σ ν)
    (T : σ → Module.End K V) (i : σ) : V →ₗ[K] Space K ι σ ν :=
  (move z c i).comp F - F.comp (T i)

omit [Fintype ι] [Fintype ν] in
/-- The stacked error for each generator is counted only once. -/
theorem first_step (z : ι → σ → K) (c : ν → ι) (F : V →ₗ[K] Space K ι σ ν)
    (T : σ → Module.End K V) :
    finrank K (expandSpace z c (LinearMap.range F)) ≤ finrank K (LinearMap.range F) +
      ∑ i, finrank K (LinearMap.range (errorMap z c F T i)) := by
  classical
  let E := fun i => LinearMap.range (errorMap z c F T i)
  let G : ((i : σ) → E i) →ₗ[K] Space K ι σ ν :=
    ∑ i, (E i).subtype.comp (LinearMap.proj i)
  have he (i) (v : E i) : G (Pi.single i v) = v.val := by
    rw [show G (Pi.single i v) = ∑ j, ((Pi.single i v : (i : σ) → E i) j).val by
      simp [G, LinearMap.sum_apply]]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      rfl
    · simp
  have hle : expandSpace z c (LinearMap.range F) ≤
      LinearMap.range F ⊔ LinearMap.range G := by
    apply step_le
    rintro a (rfl | ⟨i,rfl⟩) _ ⟨x,rfl⟩
    · exact Submodule.mem_sup_left (LinearMap.mem_range_self _ x)
    · have hG : errorMap z c F T i x ∈ LinearMap.range G :=
        ⟨_,he i ⟨_,LinearMap.mem_range_self _ x⟩⟩
      have hh : move z c i (F x) = F (T i x) + errorMap z c F T i x :=
        (add_sub_cancel _ _).symm
      rw [hh]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
        (Submodule.mem_sup_right hG)
  refine (Submodule.finrank_mono hle).trans ?_
  have h₁ := (LinearMap.range F).finrank_sup_add_finrank_inf_eq (LinearMap.range G)
  have h₂ := G.finrank_range_le
  rw [finrank_pi_fintype] at h₂
  unfold E at h₂
  omega

theorem growth_of_maps [IsAlgClosed K] (z : ι → σ → K) (c : ν → ι)
    (hsize : Fintype.card ι < (n+1)^Fintype.card σ)
    (F : V →ₗ[K] Space K ι σ ν) (T : σ → Module.End K V)
    (hx : Function.Injective fun v => (F v).1)
    (hz : ∀ x : σ → V, (∀ a, ∑ i, (F (x i)).2.2 i a = 0) → x = 0) :
    finrank K V ≤ (Fintype.card σ+2)*(Fintype.card σ*n)*
      ∑ i, finrank K (LinearMap.range (errorMap z c F T i)) := by
  have hi : Function.Injective F := fun _ _ he => hx (congrArg Prod.fst he)
  have hf : Faithful (LinearMap.range F) := by
    constructor
    · rintro _ ⟨v,rfl⟩ he
      have h : v = 0 := hx (he.trans (congrArg Prod.fst (map_zero F)).symm)
      rw [h,map_zero]
    · intro x h h' i
      choose v hv using (show ∀ j, ∃ v, F v = x j from h)
      have hh := hz v (by simp_rw [hv]; exact h')
      rw [← hv,hh,Pi.zero_apply,map_zero]
  rw [← LinearMap.finrank_range_of_inj hi]
  exact growth z c hsize _ hf (first_step z c F T)

end MMField.Jets
