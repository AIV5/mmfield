module

public import MMField.OperatorGrowth
public import MMField.RationalJet

@[expose] public section

/-! The three blocks are a value block, the first-order block and the
family of correction blocks. The action is linear in the polynomial.
An element of degree t acts within the t-th iterated expansion. -/

noncomputable section
namespace MMField.Jets

open Module MvPolynomial Operators
abbrev Space (K ι σ ν : Type*) := (ι → K) × (ν → K) × (σ → ν → K)

variable {K ι σ ν : Type*} [Field K] (z : ι → σ → K) (c : ν → ι)

def move (a : σ) : Module.End K (Space K ι σ ν) where
  toFun x := (fun j => z j a * x.1 j,
    fun j => z (c j) a * x.2.1 j - x.2.2 a j,
    fun i j => z (c j) a * x.2.2 i j)
  map_add' x y := by
    ext <;> simp [mul_add]; ring
  map_smul' t x := by
    ext <;> simp [mul_sub,mul_left_comm]

theorem commute (a b : σ) : Commute (move z c a) (move z c b) := by
  apply LinearMap.ext
  intro x
  ext <;> simp [Module.End.mul_apply,move] <;> ring

def generators : Set (Module.End K (Space K ι σ ν)) :=
  insert 1 (Set.range (move z c))

theorem generators_commute : ∀ a ∈ generators z c, ∀ b ∈ generators z c, Commute a b := by
  rintro a (rfl | ⟨i,rfl⟩) b (rfl | ⟨j,rfl⟩)
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact commute _ _ _ _

def expandSpace := step (generators z c)

theorem extensive (U : Submodule K (Space K ι σ ν)) : U ≤ expandSpace z c U :=
  fun _ hx => mem_step (Set.mem_insert _ _) hx

theorem monotone_degree (U : Submodule K (Space K ι σ ν)) :
    Monotone fun n : ℕ => (expandSpace z c)^[n] U := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact extensive _ _ _

variable [Fintype σ]

def act (x : Space K ι σ ν) : MvPolynomial σ K →ₗ[K] Space K ι σ ν where
  toFun P := (fun j => value (z j) P * x.1 j,
    fun j => value (z (c j)) P * x.2.1 j - ∑ i, deriv (z (c j)) i P * x.2.2 i j,
    fun i j => value (z (c j)) P * x.2.2 i j)
  map_add' p q := by
    ext <;> simp [add_mul,Finset.sum_add_distrib]; ring
  map_smul' t x := by
    ext <;> simp [mul_sub,Finset.mul_sum,mul_assoc]

theorem act_const (x : Space K ι σ ν) (a : K) :
    act z c x (C a) = a • x := by
  ext <;> simp [act,value_eq,deriv_eq]

theorem act_mul_X (x : Space K ι σ ν) (f : MvPolynomial σ K) (a : σ) :
    act z c x (f * X a) = move z c a (act z c x f) := by
  classical
  have he (y : σ → K) (i : σ) :
      eval y (pderiv i (f * X a)) = eval y (pderiv i f) * y a + if a = i then eval y f else 0 := by
    rw [pderiv_mul,pderiv_X,Pi.single_apply,map_add,map_mul,eval_X,map_mul,apply_ite (eval y)]
    simp [mul_ite]
  have hs (b : K) (F G : σ → K) :
      (∑ i, F i * b * G i) = b * ∑ i, F i * G i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  ext <;> simp only [act,move,LinearMap.coe_mk,AddHom.coe_mk,value_eq,deriv_eq, he,
    map_mul,eval_X, add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,hs] <;> ring

variable {z c} {U : Submodule K (Space K ι σ ν)} {x : Space K ι σ ν}

theorem act_power {f : MvPolynomial σ K} {d : ℕ}
    (h : act z c x f ∈ (expandSpace z c)^[d] U) (i : σ) (n : ℕ) :
    act z c x (f * X i^n) ∈ (expandSpace z c)^[d+n] U := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ,← mul_assoc,act_mul_X,← Nat.add_assoc,Function.iterate_succ_apply']
    exact mem_step (Set.mem_insert_of_mem _ (Set.mem_range_self i)) ih

theorem act_monomial (hx : x ∈ U) (a : K) (m : σ →₀ ℕ) :
    act z c x (monomial m a) ∈ (expandSpace z c)^[m.degree] U := by
  induction m using Finsupp.induction₂ with
  | zero =>
    rw [monomial_zero',act_const,map_zero,Function.iterate_zero_apply]
    exact U.smul_mem a hx
  | add_single i n m _ _ ih =>
    rw [monomial_add_single, map_add,Finsupp.degree_single]
    exact act_power ih _ _

theorem act_mem (hx : x ∈ U) {f : MvPolynomial σ K} {t : ℕ}
    (hd : f.totalDegree ≤ t) : act z c x f ∈ (expandSpace z c)^[t] U := by
  rw [f.as_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have he : m.degree ≤ t := (le_totalDegree hm).trans hd
  exact monotone_degree z c U he (act_monomial hx _ _)

end MMField.Jets
