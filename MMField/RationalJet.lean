module

public import MMField.Detector

@[expose] public section

/-! Simultaneous detection on a finite spectrum. The rational functions
are used only through the two identities B g = A and B fᵢ = ∂ᵢ A - g ∂ᵢ B. -/

noncomputable section
namespace MMField.Jets
open MvPolynomial Filter
variable {K σ ι : Type*} [Field K] {n l t : ℕ}

theorem derivative_le (i : σ) (f : MvPolynomial σ K) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h | h
  · rw [totalDegree_eq_zero_iff_eq_C.mp h,pderiv_C,totalDegree_zero]
    exact Nat.zero_le _
  · exact (derivative_degree _ _ h).le

def along [Fintype σ] (v : σ → K) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  ∑ i, v i • (pderiv i).toLinearMap

theorem along_degree [Fintype σ] (v : σ → K) (f : MvPolynomial σ K) :
    (along v f).totalDegree ≤ f.totalDegree := by
  rw [← mem_restrictTotalDegree, along,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).mpr (derivative_le i f))

theorem along_spec [Fintype σ] (v : σ → K) {c : σ → K} {A : K → MvPolynomial σ K}
    {x : σ → K} (h : ∀ i, Spec (fun u => deriv x i (A u) / u^l) (c i)) :
    Spec (fun u => value x (along v (A u)) / u^l) (∑ i, v i * c i) := by
  simp only [along, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    smul_eq_mul, div_eq_mul_inv,Finset.sum_mul, mul_assoc]
  simpa only [div_eq_mul_inv,deriv,LinearMap.comp_apply] using
    Spec.sum Finset.univ (fun i => (Spec.const (v i)).mul (h i))

theorem quotient_spec {A B D E : K → K} {c b : K}
    (hA : Small (l+l) A) (hB : Spec (fun u => B u/u^l) b)
    (hD : Spec (fun u => D u/u^l) c) (hE : Spec E 0) (hb : b ≠ 0) :
    Spec (fun u => (D u - E u * (A u / B u)) / B u) (c/b) := by
  have hn := hB.nonzero hb
  have h₀ : Spec (fun u => A u / u^(l+l)) 0 := hA
  have he := (hD.div hB hb).sub ((hE.mul h₀).div (hB.mul hB) (mul_ne_zero hb hb))
  rw [zero_mul,zero_div,sub_zero] at he
  apply he.congr
  filter_upwards [hn,eventually_cofinite_ne 0] with u hu h
  have h' : B u ≠ 0 := fun hh => hu (by rw [hh,zero_div])
  rw [pow_add]
  field_simp

/-- All functions in the identities below are functions on the original
field. The specialization map needs no chosen extension of scalars. -/
theorem detector [Fintype σ] [Fintype ι] [IsAlgClosed K] (z : ι → σ → K)
    (hsize : Fintype.card ι < (n+1)^Fintype.card σ) :
    ∃ (A B : K → MvPolynomial σ K) (g : K → ι → K) (f : K → σ → ι → K) (w : σ → ι → K),
      (∀ u, (A u).totalDegree ≤ Fintype.card σ*n) ∧
      (∀ u, (B u).totalDegree ≤ Fintype.card σ*n) ∧
      (∀ᶠ u in cofinite, ∀ a, value (z a) (B u) ≠ 0 ∧
        value (z a) (B u) * g u a = value (z a) (A u) ∧
        ∀ i, value (z a) (B u) * f u i a =
          deriv (z a) i (A u) - deriv (z a) i (B u) * g u a) ∧
      (∀ a, Spec (fun u => g u a) 0) ∧
      (∀ i a, Spec (fun u => f u i a) (w i a)) ∧ ∀ a, ∃ i, w i a ≠ 0 := by
  classical
  obtain ⟨A,hA,hsmall,hv⟩ := family z (box_relation z hsize) Finset.univ 0
  have hv' : ∀ a, Visible A (z a) := fun a => hv a (Finset.mem_univ _)
  unfold Visible at hv'
  choose d c h₀ h₁ h₂ using hv'
  obtain ⟨v,hv⟩ := directional c h₂
  let B := fun u => along v (A u)
  let b := fun a => ∑ i, v i * c a i
  have hB (a) : Spec (fun u => value (z a) (B u) / u^d a) (b a) :=
    along_spec v (h₁ a)
  let g := fun u a => value (z a) (A u) / value (z a) (B u)
  let f := fun u i a => (deriv (z a) i (A u) - deriv (z a) i (B u) * g u a) /
    value (z a) (B u)
  refine ⟨A,B,g,f,fun i a => c a i / b a,hA,fun u =>
    (along_degree v _).trans (hA u),?_,?_,?_,?_⟩
  · apply eventually_all.mpr
    intro a
    filter_upwards [(hB a).nonzero (hv a)] with u hu
    have hn : value (z a) (B u) ≠ 0 := fun hh => hu (by rw [hh,zero_div])
    exact ⟨hn,mul_div_cancel₀ _ hn,fun _ => mul_div_cancel₀ _ hn⟩
  · intro a
    have h : Spec (fun u => value (z a) (A u) / u^d a) 0 :=
      (h₀ a).below (Nat.le_add_right _ _)
    have he := h.div (hB a) (hv a)
    rw [zero_div] at he
    apply he.congr
    filter_upwards [eventually_cofinite_ne 0] with u hu
    exact div_div_div_cancel_right₀ (pow_ne_zero (d a) hu) _ _
  · intro i a
    have hE : Spec (fun u => deriv (z a) i (B u)) 0 := by
      simpa only [Small,pow_zero,div_one,LinearMap.comp_apply] using
        hsmall ((deriv (z a) i).comp (along v))
    exact quotient_spec (h₀ a) (hB a) (h₁ a i) hE (hv a)
  · intro a
    obtain ⟨i,hi⟩ := h₂ a
    exact ⟨i,div_ne_zero hi (hv a)⟩

end MMField.Jets
