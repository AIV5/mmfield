module

public import MMField.JetAction

@[expose] public section

/-! A rank test on the pivot coordinates of a subspace. The error
for the numerator, the denominator and all their derivatives lies in
one common subspace. This keeps the required degree at t. -/

noncomputable section
namespace MMField.Jets

open Module MvPolynomial Filter
variable {K ι σ ν : Type*} [Field K] [Fintype σ] {s t : ℕ}

abbrev Blocks (K σ ν : Type*) (s : ℕ) [Field K] :=
  (Fin s → K) →ₗ[K] (σ → ν → K)

def independent (Z : Blocks K σ ν s) : Prop :=
  ∀ x : σ → Fin s → K, (∀ a, ∑ i, Z (x i) i a = 0) → x = 0

def test (c : ν → ι) (e : Fin s → ι)
    (F : (Fin s → K) →ₗ[K] Space K ι σ ν) (g : ι → K) (f : σ → ι → K) :
    (Fin s → K) →ₗ[K] (ν → K) where
  toFun x a := g (c a) * (F x).2.1 a - (F ((g ∘ e)*x)).2.1 a -
    ∑ i, (F ((f i ∘ e)*x)).2.2 i a
  map_add' x y := by
    funext a
    simp [mul_add,Finset.sum_add_distrib]
    ring
  map_smul' t x := by
    funext a
    simp only [RingHom.id_apply, mul_smul_comm,map_smul,Prod.smul_fst,Prod.smul_snd,
      Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum,mul_left_comm]

def corrections (F : (Fin s → K) →ₗ[K] Space K ι σ ν) : Blocks K σ ν s :=
  (LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp F)

theorem test_injective (c : ν → ι) (e : Fin s → ι)
    (F : (Fin s → K) →ₗ[K] Space K ι σ ν) (h : independent (corrections F))
    {w : σ → ι → K} (hw : ∀ a, ∃ i, w i a ≠ 0) :
    Function.Injective (test c e F 0 w) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have he : (fun i => (w i ∘ e)*x) = 0 := by
    apply h
    intro a
    change ∑ i, (F ((w i ∘ e)*x)).2.2 i a = 0
    simpa [test,show ((0 : ι → K) ∘ e) = 0 from rfl] using congrFun hx a
  funext j
  obtain ⟨i,hi⟩ := hw (e j)
  exact (mul_eq_zero.mp (congrFun (congrFun he i) j : w i (e j)*x j = 0)).resolve_left hi

theorem Spec.linear (L : (Fin s → K) →ₗ[K] K) {g : K → Fin s → K} {y : Fin s → K}
    (h : ∀ i, Spec (fun u => g u i) (y i)) :
    Spec (fun u => L (g u)) (L y) := by
  have he (x : Fin s → K) : L x = ∑ i, x i * L (Pi.single i 1) := by
    simp_rw [← smul_eq_mul, ← map_smul,← map_sum]
    congr 1
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he y]
  conv_lhs => intro u; rw [he]
  exact Spec.sum _ fun i => (h i).mul (Spec.const _)

theorem test_spec (c : ν → ι) (e : Fin s → ι)
    (F : (Fin s → K) →ₗ[K] Space K ι σ ν) {g : K → ι → K} {f : K → σ → ι → K}
    {w : σ → ι → K} (hg : ∀ a, Spec (fun u => g u a) 0)
    (hf : ∀ i a, Spec (fun u => f u i a) (w i a)) (x a) :
    Spec (fun u => test c e F (g u) (f u) x a) (test c e F 0 w x a) := by
  let L : (Fin s → K) →ₗ[K] K := (LinearMap.proj a).comp
    ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp F))
  have h₀ : Spec (fun u => L ((g u ∘ e)*x)) (L (((0 : ι → K) ∘ e)*x)) :=
    Spec.linear _ (fun j => (hg (e j)).mul (Spec.const (x j)))
  have h₁ (i) : Spec (fun u => (F ((f u i ∘ e)*x)).2.2 i a) ((F ((w i ∘ e)*x)).2.2 i a) :=
    Spec.linear ((LinearMap.proj a).comp ((LinearMap.proj i).comp (corrections F)))
      (g := fun u => (f u i ∘ e)*x) (y := (w i ∘ e)*x)
      (fun j => (hf i (e j)).mul (Spec.const (x j)))
  exact (((hg (c a)).mul (Spec.const _)).sub h₀).sub (Spec.sum _ h₁)

def pick (K σ ν : Type*) [Field K] (e : Fin s → ι) : Space K ι σ ν →ₗ[K] (Fin s → K) :=
  LinearMap.pi fun i => (LinearMap.proj (e i)).comp (LinearMap.fst _ _ _)

def collect (E : Submodule K (Space K ι σ ν)) : (E × (σ → E)) →ₗ[K] (ν → K) where
  toFun y a := y.1.val.2.1 a + ∑ i, (y.2 i).val.2.2 i a
  map_add' y z := by
    funext a
    simp [Finset.sum_add_distrib]
    ring
  map_smul' t y := by
    funext a
    simp [Finset.mul_sum,mul_add]

variable (z : ι → σ → K) (c : ν → ι) (e : Fin s → ι)
  (F : (Fin s → K) →ₗ[K] Space K ι σ ν)

theorem test_mem (hp : ∀ x, pick K σ ν e (F x) = x)
    (A B : MvPolynomial σ K) (g : ι → K) (f : σ → ι → K)
    (hA : A.totalDegree ≤ t) (hB : B.totalDegree ≤ t)
    (he : ∀ a, value (z a) B ≠ 0 ∧ value (z a) B * g a = value (z a) A ∧
        ∀ i, value (z a) B * f i a =
          deriv (z a) i A - deriv (z a) i B * g a)
    (x : Fin s → K) :
    (fun a => value (z (c a)) B * test c e F g f x a) ∈
      LinearMap.range (collect ((expandSpace z c)^[t] (LinearMap.range F) ⊓
        LinearMap.ker (pick K σ ν e))) := by
  let U := (expandSpace z c)^[t] (LinearMap.range F)
  let E := U ⊓ LinearMap.ker (pick K σ ν e)
  let y := (g ∘ e)*x
  let v := fun i => (f i ∘ e)*x
  have h₀ (P : MvPolynomial σ K) (w : Fin s → K) (hd : P.totalDegree ≤ t) :
      act z c (F w) P ∈ U := act_mem (LinearMap.mem_range_self _ _) hd
  have h₁ (P : MvPolynomial σ K) w j :
      (act z c (F w) P).1 (e j) = value (z (e j)) P * w j :=
    congrArg (value (z (e j)) P * ·) (congrFun (hp w) j)
  let H := act z c (F x) A - act z c (F y) B
  let L := fun i => act z c (F x) (pderiv i A) - act z c (F y) (pderiv i B) -
    act z c (F (v i)) B
  have hH : H ∈ E := by
    refine ⟨U.sub_mem (h₀ A _ hA) (h₀ B _ hB), LinearMap.mem_ker.mpr ?_⟩
    funext j
    change (act z c (F x) A).1 (e j) - (act z c (F y) B).1 (e j) = 0
    rw [h₁,h₁,← (he _).2.1]
    simp [y,mul_assoc]
  have hL (i) : L i ∈ E := by
    refine ⟨U.sub_mem (U.sub_mem (h₀ _ _ ((derivative_le i A).trans hA))
      (h₀ _ _ ((derivative_le i B).trans hB))) (h₀ B _ hB), LinearMap.mem_ker.mpr ?_⟩
    funext j
    change (act z c (F x) (pderiv i A)).1 (e j) - (act z c (F y) (pderiv i B)).1 (e j) -
      (act z c (F (v i)) B).1 (e j) = 0
    rw [h₁,h₁,h₁]
    change deriv (z (e j)) i A * x j - deriv (z (e j)) i B * (g (e j)*x j) -
      value (z (e j)) B * (f i (e j)*x j) = 0
    rw [← mul_assoc (value _ _), (he _).2.2]
    ring
  refine ⟨(⟨H,hH⟩,fun i => ⟨L i,hL i⟩),?_⟩
  funext a
  change H.2.1 a + ∑ i, (L i).2.2 i a = value (z (c a)) B * test c e F g f x a
  simp only [H,L,act,LinearMap.coe_mk,AddHom.coe_mk, Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,
    test, deriv_eq, value_eq,y,v, Finset.sum_sub_distrib,mul_sub,Finset.mul_sum]
  rw [← value_eq _ A, ← (he _).2.1,value_eq _ B]
  ring

end MMField.Jets
