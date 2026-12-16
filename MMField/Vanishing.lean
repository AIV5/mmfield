module

public import MMField.Boxes
public import MMField.Leibniz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! A low-degree equation with at least one nonsingular zero.
Using a box of monomials avoids factorials in the numerical estimate. -/

noncomputable section
namespace MMField.Jets
open MvPolynomial Module

variable {K σ ι : Type*} [Field K] {n t : ℕ}

theorem derivative_degree (i : σ) (f : MvPolynomial σ K) (hp : 0 < f.totalDegree) :
    (pderiv i f).totalDegree < f.totalDegree := by
  apply Nat.lt_of_le_pred hp
  apply Finset.sup_le
  intro m hm
  have he := mem_support_iff.mp hm
  rw [coeff_pderiv] at he
  have hh : (m + Finsupp.single i 1).degree ≤ f.totalDegree :=
    le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw [map_add, Finsupp.degree_single] at hh
  change m.degree ≤ _
  rw [Nat.pred_eq_sub_one]
  omega

theorem divides_exponents (p : ℕ) [CharP K p] {f : MvPolynomial σ K}
    (h : ∀ i, pderiv i f = 0) {m : σ →₀ ℕ} (hm : m ∈ f.support) (i : σ) :
    p ∣ m i := by
  rcases Nat.eq_zero_or_pos (m i) with h₀ | h₁
  · rw [h₀]; exact dvd_zero _
  let a := m - Finsupp.single i 1
  have ha : a + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h₁)
  have he := coeff_pderiv (i := i) f a
  rw [h, show (0 : MvPolynomial σ K).coeff a = 0 from rfl, ha, ← Nat.cast_add_one] at he
  have hh : a i + 1 = m i := by simpa using DFunLike.congr_fun ha i
  rw [hh] at he
  exact (CharP.cast_eq_zero_iff K p _).mp ((mul_eq_zero.mp he.symm).resolve_left
    (mem_support_iff.mp hm))

theorem smaller_root [IsAlgClosed K] [Fintype σ] (p : ℕ) [CharP K p] (hp : p.Prime)
    {f : MvPolynomial σ K} (h : ∀ i, pderiv i f = 0) (hd : 0 < f.totalDegree) :
    ∃ g : MvPolynomial σ K, g^p = f ∧ g.totalDegree < f.totalDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let d := fun m : σ →₀ ℕ => Finsupp.equivFunOnFinite.symm (fun i => m i / p)
  have he (m) (hm : m ∈ f.support) : p • d m = m := by
    ext i
    have hh : d m i = m i / p := congrFun
      (Finsupp.equivFunOnFinite.apply_symm_apply (fun j => m j / p)) i
    simp [Finsupp.smul_apply, hh, Nat.mul_div_cancel' (divides_exponents p h hm i)]
  choose a ha using fun m => IsAlgClosed.exists_pow_nat_eq (f.coeff m) hp.pos
  refine ⟨∑ m ∈ f.support, monomial (d m) (a m),?_,?_⟩
  · rw [← frobenius_def, map_sum]
    refine Eq.trans ?_ f.as_sum.symm
    apply Finset.sum_congr rfl
    intro m hm
    rw [frobenius_def, monomial_pow, ha, he m hm]
  · apply Nat.lt_of_le_pred hd
    apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_monomial_le _ _).trans
    change (d m).degree ≤ _
    have hh : m.degree ≤ f.totalDegree := le_totalDegree hm
    rw [← he m hm, map_nsmul, smul_eq_mul] at hh
    have := (Nat.mul_le_mul_right (d m).degree hp.two_le).trans hh
    rw [Nat.pred_eq_sub_one]
    omega

theorem has_derivative [IsAlgClosed K] [Fintype σ] (z : ι → σ → K) (S : Finset ι)
    (hs : S.Nonempty) (hex : ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f.totalDegree ≤ t ∧
      ∀ a ∈ S, eval (z a) f = 0) :
    ∃ f : MvPolynomial σ K, 0 < f.totalDegree ∧ f.totalDegree ≤ t ∧
      (∀ a ∈ S, eval (z a) f = 0) ∧ ∃ a ∈ S, ∃ i, eval (z a) (pderiv i f) ≠ 0 := by
  classical
  let P := fun l => ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f.totalDegree ≤ l ∧
    ∀ a ∈ S, eval (z a) f = 0
  have hx : ∃ l, P l := ⟨t,hex⟩
  obtain ⟨f,hf,hd,hz⟩ := Nat.find_spec hx
  have hpos : 0 < f.totalDegree := by
    by_contra! h
    obtain ⟨a,ha⟩ := hs
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have h₀ := hz a ha
    rw [he,eval_C] at h₀
    exact hf (he.trans (by rw [h₀,map_zero]))
  have hmin (g : MvPolynomial σ K) (hg : g.totalDegree < f.totalDegree)
      (h0 : ∀ a ∈ S, eval (z a) g = 0) : g = 0 := by
    by_contra he
    exact Nat.find_min hx (hg.trans_le hd) ⟨g,he,le_rfl,h0⟩
  refine ⟨f,hpos,hd.trans (Nat.find_min' hx hex),hz,?_⟩
  by_contra! h
  have he (i) := hmin _ (derivative_degree i f hpos) (fun a ha => h a ha i)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · obtain ⟨g,hg,hg'⟩ := smaller_root _ hp he hpos
    have hzero := hmin g hg' (by
      intro a ha
      apply eq_zero_of_pow_eq_zero
      rw [← map_pow,hg,hz a ha])
    exact hf (by rw [← hg,hzero,zero_pow hp.ne_zero])
  · have hc : CharP K 0 := hp ▸ ringChar.charP K
    have hzero : f.totalDegree ≤ 0 := by
      apply Finset.sup_le
      intro m hm
      have hm' : m = 0 := by
        ext i
        simpa using divides_exponents 0 he hm i
      simp [hm']
    omega

theorem box_relation [Fintype σ] [Fintype ι] (z : ι → σ → K)
    (h : Fintype.card ι < (n+1)^Fintype.card σ) :
    ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f.totalDegree ≤ Fintype.card σ * n ∧
      ∀ i, eval (z i) f = 0 := by
  let U := restrictDegree σ K n
  let T : U →ₗ[K] (ι → K) :=
    LinearMap.pi fun i => (aeval (z i) : MvPolynomial σ K →ₐ[K] K).toLinearMap.comp U.subtype
  have hi : ¬Function.Injective T := by
    intro he
    have hh := LinearMap.finrank_le_finrank_of_injective he
    rw [show finrank K U = _ from (Descent.box_dim K σ n).2,
      finrank_pi] at hh
    exact h.not_ge hh
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨x,hx,hn⟩ := hi
  refine ⟨x.val,fun he => hn (Subtype.ext he),?_,?_⟩
  · apply Finset.sup_le
    intro m hm
    change m.degree ≤ _
    rw [Finsupp.degree_eq_sum]
    exact (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      (mem_restrictDegree _ _ _).mp x.property m hm i).trans (by simp)
  · intro i
    have he : aeval (z i) x.val = (0:K) := congrFun hx i
    rw [aeval_eq_eval] at he
    exact he

end MMField.Jets
