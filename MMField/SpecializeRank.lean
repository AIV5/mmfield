module

public import MMField.Interpolation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! Specialization at zero for functions of a single parameter.
Only the values outside a finite set are used. The rank test uses
a minor selected from the matrix after specialization. -/

noncomputable section
namespace MMField.Jets

open Filter Polynomial
variable {K ι : Type*} [Field K] {f g : K → K} {x y : K}

/-- A rational function with a regular expression at zero and the given
value there. No topology on the field is needed. -/
def Spec (f : K → K) (x : K) : Prop :=
  ∃ p q : K[X], q.eval 0 ≠ 0 ∧ p.eval 0 = x*q.eval 0 ∧
    ∀ᶠ t in cofinite, p.eval t = f t*q.eval t

namespace Spec

theorem poly (p : K[X]) : Spec (fun t => p.eval t) (p.eval 0) :=
  ⟨p,1,by simp,by simp,Eventually.of_forall fun _ => by simp⟩

theorem const (a : K) : Spec (fun _ => a) a := by simpa using poly (C a)

theorem param : Spec (fun t : K => t) 0 := by simpa using poly (X : K[X])

theorem congr (hf : Spec f x) (h : ∀ᶠ t in cofinite, f t = g t) : Spec g x := by
  obtain ⟨p,q,hq,h₀,he⟩ := hf
  refine ⟨p,q,hq,h₀,?_⟩
  filter_upwards [h,he] with t ht he'
  rwa [← ht]

theorem add (hf : Spec f x) (hg : Spec g y) : Spec (fun t => f t + g t) (x+y) := by
  obtain ⟨p,q,hq,h₀,h₁⟩ := hf
  obtain ⟨a,b,hb,h₂,h₃⟩ := hg
  refine ⟨p*b+a*q,q*b,by rw [eval_mul]; exact mul_ne_zero hq hb,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,h₀,h₂]
    ring
  · filter_upwards [h₁,h₃] with t ht he
    rw [eval_add,eval_mul,eval_mul,eval_mul,ht,he]
    ring

theorem mul (hf : Spec f x) (hg : Spec g y) : Spec (fun t => f t * g t) (x*y) := by
  obtain ⟨p,q,hq,h₀,h₁⟩ := hf
  obtain ⟨a,b,hb,h₂,h₃⟩ := hg
  refine ⟨p*a,q*b,by rw [eval_mul]; exact mul_ne_zero hq hb,?_,?_⟩
  · rw [eval_mul,eval_mul,h₀,h₂]
    ring
  · filter_upwards [h₁,h₃] with t ht he
    rw [eval_mul,eval_mul,ht,he]
    ring

theorem sub (hf : Spec f x) (hg : Spec g y) : Spec (fun t => f t - g t) (x-y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem nonzero (hf : Spec f x) (hx : x ≠ 0) : ∀ᶠ t in cofinite, f t ≠ 0 := by
  obtain ⟨p,q,hq,h₀,he⟩ := hf
  have hp : p ≠ 0 := by
    intro hz
    rw [hz,eval_zero] at h₀
    exact mul_ne_zero hx hq h₀.symm
  have ht : ∀ᶠ t in cofinite, ¬p.IsRoot t := by
    apply (finite_setOfPred_isRoot hp).subset
    intro t ht
    exact not_not.mp ht
  filter_upwards [he,ht] with t h₁ h₂
  exact fun h => h₂ (by rw [IsRoot.def,h₁,h,zero_mul])

theorem div (hf : Spec f x) (hg : Spec g y) (hy : y ≠ 0) :
    Spec (fun t => f t / g t) (x/y) := by
  have hne := hg.nonzero hy
  obtain ⟨p,q,hq,h₀,h₁⟩ := hf
  obtain ⟨a,b,hb,h₂,h₃⟩ := hg
  refine ⟨p*b,q*a,by rw [eval_mul,h₂]; exact mul_ne_zero hq (mul_ne_zero hy hb),?_,?_⟩
  · rw [eval_mul,eval_mul,h₀,h₂]
    field_simp
  · filter_upwards [h₁,h₃,hne] with t ht he hn
    rw [eval_mul,eval_mul,ht,he]
    field_simp

theorem sum (s : Finset ι) {F : ι → K → K} {a : ι → K}
    (h : ∀ i, Spec (F i) (a i)) : Spec (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0:K)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod (s : Finset ι) {F : ι → K → K} {a : ι → K}
    (h : ∀ i, Spec (F i) (a i)) : Spec (fun t => ∏ i ∈ s, F i t) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (1:K)
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem det [Fintype ι] [DecidableEq ι] {A : K → Matrix ι ι K} {B : Matrix ι ι K}
    (h : ∀ i j, Spec (fun t => A t i j) (B i j)) :
    Spec (fun t => (A t).det) B.det := by
  simp only [Matrix.det_apply']
  exact sum _ (fun π => (const _).mul (prod _ fun i => h (π i) i))

theorem injective {n : ℕ} (A : K → (Fin n → K) →ₗ[K] (ι → K))
    (B : (Fin n → K) →ₗ[K] (ι → K))
    (h : ∀ v i, Spec (fun t => A t v i) (B v i)) (hi : Function.Injective B) :
    ∀ᶠ t in cofinite, Function.Injective (A t) := by
  let f := fun i => (LinearMap.proj i).comp B
  have hs : ∀ x, (∀ i, f i x = 0) → x = 0 :=
    fun x hx => hi ((funext hx : B x = 0).trans (map_zero B).symm)
  obtain ⟨z,hz,_⟩ := samples f hs (show Module.finrank K (Fin n → K) = n by simp)
  let pick : (ι → K) →ₗ[K] Fin n → K := LinearMap.pi fun i => LinearMap.proj (z i)
  let M := fun T : (Fin n → K) →ₗ[K] (ι → K) => LinearMap.toMatrix' (pick.comp T)
  have he (T : (Fin n → K) →ₗ[K] (ι → K)) :
      (M T).det ≠ 0 ↔ Function.Injective (pick.comp T) := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    simp only [M, show (LinearMap.toMatrix' (pick.comp T)).mulVec = pick.comp T from
      funext (LinearMap.toMatrix'_mulVec _)]
  have hd : Spec (fun t => (M (A t)).det) (M B).det := by
    apply det
    intro i j
    simp only [M,LinearMap.toMatrix'_apply]
    exact h _ (z i)
  filter_upwards [hd.nonzero ((he B).mpr hz)] with t ht
  exact fun _ _ hxy => (he (A t)).mp ht (congrArg pick hxy)

end Spec
end MMField.Jets
