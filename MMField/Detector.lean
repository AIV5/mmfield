module

public import MMField.Vanishing
public import MMField.SpecializeRank
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section

/-! A one-parameter family of equations. At each point, the value vanishes
to order more than twice that of its first nonzero partial derivative.
The orders can differ from point to point. -/

noncomputable section
namespace MMField.Jets
open MvPolynomial Filter

variable {K σ ι : Type*} [Field K] {l n t : ℕ}

def value (x : σ → K) : MvPolynomial σ K →ₗ[K] K :=
  (aeval x : MvPolynomial σ K →ₐ[K] K).toLinearMap

def deriv (x : σ → K) (i : σ) : MvPolynomial σ K →ₗ[K] K :=
  (value x).comp (pderiv i).toLinearMap

theorem value_eq (x : σ → K) (f : MvPolynomial σ K) : value x f = eval x f := by
  change aeval x f = _
  rw [aeval_eq_eval]

theorem deriv_eq (x : σ → K) (i : σ) (f : MvPolynomial σ K) :
    deriv x i f = eval x (pderiv i f) := value_eq x _

def Small (l : ℕ) (f : K → K) : Prop := Spec (fun u => f u / u^l) 0

theorem Small.below {f : K → K} (h : Small n f) (hl : l ≤ n) : Small l f := by
  unfold Small at *
  rcases Nat.eq_or_lt_of_le hl with rfl | he
  · exact h
  have hp := Spec.poly (Polynomial.X ^ (n-l) : Polynomial K)
  simp only [Polynomial.eval_pow,Polynomial.eval_X, zero_pow (show n-l ≠ 0 by omega)] at hp
  have hh := h.mul hp
  rw [zero_mul] at hh
  apply hh.congr
  filter_upwards [eventually_cofinite_ne 0] with u hu
  rw [pow_sub₀ _ hu hl]
  field_simp

theorem Small.add_term (a : K) {f : K → K} (h : Small (l+1) f) :
    Small l (fun u => u^(l+1)*a + f u) := by
  have hh := ((Spec.param (K:=K)).mul (Spec.const a)).add
    (Small.below h (Nat.le_succ l) : Spec _ _)
  rw [zero_mul,zero_add] at hh
  apply hh.congr
  filter_upwards [eventually_cofinite_ne 0] with u hu
  rw [pow_succ]
  field_simp

def Visible (A : K → MvPolynomial σ K) (x : σ → K) : Prop :=
  ∃ (d : ℕ) (c : σ → K), Small (d+d) (fun u => value x (A u)) ∧
    (∀ i, Spec (fun u => deriv x i (A u) / u^d) (c i)) ∧ ∃ i, c i ≠ 0

/-- Each layer starts after twice the previous exponent. This also handles
singular points of equations chosen at earlier stages. -/
theorem family [IsAlgClosed K] [Fintype σ] (z : ι → σ → K)
    (hex : ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f.totalDegree ≤ t ∧ ∀ i, eval (z i) f = 0)
    (S : Finset ι) (l : ℕ) :
    ∃ A : K → MvPolynomial σ K, (∀ u, (A u).totalDegree ≤ t) ∧
      (∀ F : MvPolynomial σ K →ₗ[K] K, Small l (fun u => F (A u))) ∧
      ∀ a ∈ S, Visible A (z a) := by
  classical
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      refine ⟨fun _ => 0,by simp,?_,by simp⟩
      intro F
      simpa [Small] using Spec.const (0:K)
    have h₀ : ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f.totalDegree ≤ t ∧ ∀ i ∈ S, eval (z i) f = 0 := by
      obtain ⟨f,hf,hd,hz⟩ := hex
      exact ⟨f,hf,hd,fun i _ => hz i⟩
    obtain ⟨f,_,hd,hz,a,ha,i,hi⟩ := has_derivative z S hS h₀
    let T := S.filter fun b => ∀ j, deriv (z b) j f = 0
    have hT : T ⊂ S := by
      refine ⟨Finset.filter_subset _ _,fun h => hi ?_⟩
      exact (deriv_eq _ _ _).symm.trans ((Finset.mem_filter.mp (h ha)).2 i)
    let k := l+1
    obtain ⟨B,hB,hsmall,hvis⟩ := ih T hT (k+k)
    let A := fun u : K => u^k • f + B u
    refine ⟨A,?_,?_,?_⟩
    · intro u
      rw [← mem_restrictTotalDegree]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _
        ((mem_restrictTotalDegree _ _ _).mpr hd)) ((mem_restrictTotalDegree _ _ _).mpr (hB u))
    · intro F
      simp only [A, map_add, map_smul, smul_eq_mul]
      exact Small.add_term (F f) ((hsmall F).below (Nat.le_add_right k k))
    · intro b hb
      have hv : (fun u => value (z b) (A u)) = fun u => value (z b) (B u) := by
        funext u
        simp [A, value_eq, hz b hb,smul_eq_C_mul]
      by_cases hg : ∀ j, deriv (z b) j f = 0
      · obtain ⟨d,c,hv',hc,hn⟩ := hvis b (Finset.mem_filter.mpr ⟨hb,hg⟩)
        refine ⟨d,c,by rw [hv]; exact hv',?_,hn⟩
        intro j
        simp only [A,map_add,map_smul,hg,smul_zero,zero_add]
        exact hc j
      · push Not at hg
        refine ⟨k,fun j => deriv (z b) j f,by rw [hv]; exact hsmall _,?_,hg⟩
        intro j
        have h₁ : Spec (fun u => deriv (z b) j (B u) / u^k) 0 :=
          (hsmall (deriv (z b) j)).below (Nat.le_add_right k k)
        have h₂ := (Spec.const (deriv (z b) j f)).add h₁
        rw [add_zero] at h₂
        apply h₂.congr
        filter_upwards [eventually_cofinite_ne 0] with u hu
        simp only [A,map_add,map_smul,smul_eq_mul,add_div]
        rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]

theorem directional [Fintype σ] [Finite ι] [Infinite K]
    (c : ι → σ → K) (hc : ∀ a, ∃ i, c a i ≠ 0) :
    ∃ v : σ → K, ∀ a, ∑ i, v i * c a i ≠ 0 := by
  classical
  let f : ι → Module.Dual K (σ → K) :=
    fun a => ∑ i, c a i • LinearMap.proj i
  have he (a) (v) : f a v = ∑ i, v i * c a i := by
    simp [f,LinearMap.sum_apply,mul_comm]
  have hn : ∀ a, ∃ v, f a v ≠ 0 := by
    intro a
    obtain ⟨i,hi⟩ := hc a
    exact ⟨Pi.single i 1,by simpa [he,Pi.single_apply,ite_mul] using hi⟩
  obtain ⟨v,hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hn
  exact ⟨v,fun a => by rw [← he]; exact hv a⟩

end MMField.Jets
