module

public import MMField.Orbit
public import MMField.Frobenius

@[expose] public section

/-! A direct Frobenius identity replaces specialization at a parameter.
If a Q-th power brings a vector back into the image of X, its input
is annihilated by both v and the coordinatewise Q-th power of v. -/

noncomputable section
namespace MMField
open Normalize

variable {K L : Type*} [Field K] [Field L] {p k m r s : ℕ}

namespace Return

theorem moved [Infinite L] (S : Scheme L (p+1) (k+1) m r) (hs : 1 < s) (j : Fin k) :
    ∃ (u : Vec L (p+1)) (v : Vec L (k+1)), u 0 = 1 ∧ v 0 = 1 ∧
      (∀ t, S.α (rect u v) t = 0 → ∀ x y, S.α (rect x y) t = 0) ∧
      (v j.succ)^s ≠ v j.succ := by
  classical
  let P : Polynomial L := Polynomial.X ^ s - Polynomial.X
  have hp : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hs
  let f : P.roots.toFinset → Module.Dual L (Vec L (k+1)) :=
    fun a => LinearMap.proj j.succ - a.val • LinearMap.proj 0
  obtain ⟨u,v,hu,hv,hn,he⟩ := normalizer_avoiding S f
  refine ⟨u,v,hu,hv,hn,?_⟩
  intro hh
  have hroot : v j.succ ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hp,Polynomial.IsRoot.def]
    simp [P,hh]
  let a : P.roots.toFinset := ⟨v j.succ,hroot⟩
  have hf : f a v = 0 := by simp [a,f,hv]
  have hz := he a hf (Pi.single j.succ 1)
  simp [f] at hz

theorem scale_cancel {a c x y : L} (hs : 0 < s) (hz : c = 0 → a = 0)
    (h : c * y = (a/c)^s * (c*x)) : c^s*y = a^s*x := by
  by_cases hc : c = 0
  · simp [hc,hz hc,zero_pow hs.ne']
  have hh := congrArg (fun z => c^s * z) h
  rw [div_pow, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ (pow_ne_zero _ hc)] at hh
  exact mul_left_cancel₀ hc (by linear_combination hh)

theorem tail_product (u : Vec L (p+1)) (w v : Vec L (k+1)) (x : Fin k → Vec L m) (i l) :
    (rect u w * tailMap v x) i l =
      u i * (-(w 0 * ∑ j, v j.succ * x j l) + ∑ j, w j.succ * x j l) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, rect, tailMap, tailInput,
    Finset.mul_sum,mul_assoc,mul_add]

theorem detect {u : Vec L (p+1)} {v : Vec L (k+1)} (hu : u 0 = 1) (hv : v 0 = 1)
    (i : Fin p) (j : Fin k) (hs : 0 < s) (hm : v j.succ ^ s ≠ v j.succ)
    (x y : Fin k → Vec L m) (hx : ∀ a, a ≠ j → x a = 0)
    (he : rect (u^s) (v^s) * tailMap v y =
      rect ((Pi.single i.succ (1:L))^s) (v^s) * tailMap v x) :
    x j = 0 := by
  funext l
  have h₀ := congrArg (fun A => A 0 l) he
  have h₁ := congrArg (fun A => A i.succ l) he
  simp only [tail_product,Pi.pow_apply,hu,hv,one_pow,one_mul] at h₀ h₁
  simp [zero_pow hs.ne'] at h₀
  have hz : (v j.succ ^ s - v j.succ) * x j l = 0 := by
    have hh (w : Vec L (k+1)) :
        ∑ a, w a.succ * x a l = w j.succ * x j l := by
      exact Finset.sum_eq_single j (fun a _ ha => by simp [hx a ha]) (by simp)
    rw [h₀,mul_zero,Pi.single_eq_same,one_pow,one_mul] at h₁
    have hh' : ∑ a, v a.succ ^ s * x a l = v j.succ ^ s * x j l := hh (v^s)
    rw [hh v,hh'] at h₁
    linear_combination -h₁
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hm)

theorem form_power [Fintype K] [Algebra K L] (A : Mat K p k)
    (u : Vec L p) (v : Vec L k) :
    (form (A.map (algebraMap K L)) (rect u v)) ^ Fintype.card K =
      form (A.map (algebraMap K L)) (rect (u^Fintype.card K) (v^Fintype.card K)) := by
  let f := FiniteField.frobeniusAlgHom K L
  change f _ = form _ _
  simp only [form,LinearMap.sum_apply,LinearMap.smul_apply,Matrix.entryLinearMap_apply,
    Matrix.map_apply,smul_eq_mul,rect,Matrix.of_apply,map_sum,map_mul,AlgHom.commutes]
  rfl

theorem normalized [Infinite L] {d : ℕ} (S : Scheme L (d+1+1) (k+1) m r) (hs : 1 < s)
    (j : Fin k)
    (hf : ∀ u v, (S.α (rect u v))^s = S.α (rect (u^s) (v^s))) :
    ∃ N : Normal L (d+1) k m r (d+1), N.Detects s j := by
  obtain ⟨u,v,hu,hv,hn,hm⟩ := moved S hs j
  obtain ⟨N,hX,hD⟩ := S.normalize_at (Function.Embedding.refl (Fin (d+1))) u v hu hv hn
  refine ⟨N,?_⟩
  intro x hx hzero
  obtain ⟨y,hy⟩ := hx
  let b : Vec L (d+1+1) := Pi.single (Fin.succ (0 : Fin (d+1))) 1
  let c := S.α (rect u v)
  let a := S.α (rect b v)
  have he : c^s * S.β (tailMap v y) = a^s * S.β (tailMap v x) := by
    rw [hX,hX,hD] at hy
    funext t
    exact scale_cancel (by omega : 0 < s) (fun h => hn t h b v) (congrFun hy t)
  unfold a c at he
  rw [hf,hf] at he
  have hout := congrArg S.W he
  rw [S.eval,S.eval] at hout
  exact detect hu hv 0 j (by omega) hm x y hzero hout

end Return

theorem HasFormula.detects [Fintype K] {d : ℕ}
    (h : HasFormula K (d+1+1) (k+1) m r) (j : Fin k) :
    ∃ N : Normal (AlgebraicClosure K) (d+1) k m r (d+1), N.Detects (Fintype.card K) j := by
  let E := AlgebraicClosure K
  let f := algebraMap K E
  obtain ⟨U,V,W,hw⟩ := h.coefficients
  let U' := fun i => (U i).map f
  let V' := fun i => (V i).map f
  let W' := fun i => (W i).map f
  have he : Equations U' V' W' := by
    intro i j l a u v
    simpa [U', V', W', map_sum, map_mul, apply_ite f] using congrArg f (hw i j l a u v)
  let S : Scheme E (d+1+1) (k+1) m r :=
    ⟨LinearMap.pi (fun i => form (U' i)), LinearMap.pi (fun i => form (V' i)),
      decode W', fun A B => (he.eval A B).symm⟩
  apply Return.normalized S Fintype.one_lt_card j
  intro u v
  funext i
  exact Return.form_power (U i) u v

end MMField
