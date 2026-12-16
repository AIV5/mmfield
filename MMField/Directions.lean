module

public import MMField.FrobeniusReturn
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-! Two directions with the same partition of the product coordinates.
An invariant subspace for the first diagonal is invariant for the second
by univariate interpolation, regardless of the characteristic. -/

noncomputable section
namespace MMField.Directions
open Normalize

variable {K : Type*} [Field K] {d k m r : ℕ}

theorem stable (U : Submodule K (Vec K r)) (a b : Vec K r)
    (hf : Function.FactorsThrough b a) (ha : ∀ x ∈ U, a*x ∈ U) :
    ∀ x ∈ U, b*x ∈ U := by
  classical
  intro x hx
  obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff _).mp hf
  let t := Finset.univ.image a
  let P := Lagrange.interpolate t id g
  have he : g ∘ a = fun i => P.eval (a i) := by
    funext i
    exact (Lagrange.eval_interpolate_at_node (s:=t) (v:=id) g (Set.injOn_id _)
      (Finset.mem_image_of_mem a (Finset.mem_univ i))).symm
  rw [he]
  suffices hh : ∀ f : Polynomial K, (fun i => f.eval (a i)) * x ∈ U from hh P
  intro f
  induction f using Polynomial.induction_on with
  | C c =>
    convert U.smul_mem c hx using 1
    funext i
    simp
  | add p q hp hq =>
    convert U.add_mem hp hq using 1
    funext i
    simp [add_mul]
  | monomial n c ih =>
    convert ha _ ih using 1
    funext i
    simp [pow_succ]
    ring

variable (S : Scheme K (d+1+1) (k+1+1) m r)

def good (u : Vec K (d+1+1)) (v : Vec K (k+1+1)) :=
  u 0 = 1 ∧ v 0 = 1 ∧
  ∀ t, S.α (rect u v) t = 0 → ∀ x y, S.α (rect x y) t = 0

def ratio (u : Vec K (d+1+1)) (v : Vec K (k+1+1)) :=
  S.α (rect (Pi.single (Fin.succ (0 : Fin (d+1))) 1) v) / S.α (rect u v)

theorem twins [Infinite K] :
    ∃ u v u' v', good S u v ∧ good S u' v' ∧
      v' (Fin.succ (0 : Fin (k+1))) ≠ v (Fin.succ (0 : Fin (k+1))) ∧
      Function.FactorsThrough (ratio S u' v') (ratio S u v) := by
  classical
  let j := Fin.succ (0 : Fin (k+1))
  let pattern := fun u v (a b : Fin r) => ratio S u v a = ratio S u v b
  let I := {P : Fin r → Fin r → Prop // ∃ u v, good S u v ∧ pattern u v = P}
  choose x y hx hy using (show ∀ i : I, ∃ u v, good S u v ∧ pattern u v = i.val from
    fun i => i.property)
  let f : I → Module.Dual K (Vec K (k+1+1)) :=
    fun i => LinearMap.proj j - (y i j) • LinearMap.proj 0
  obtain ⟨u,v,hu,hv,hn,he⟩ := normalizer_avoiding S f
  have h : good S u v := ⟨hu,hv,hn⟩
  let i : I := ⟨pattern u v,u,v,h,rfl⟩
  refine ⟨u,v,x i,y i,h,hx i,?_,?_⟩
  · intro hh
    have hz : f i v = 0 := by
      change y i j = v j at hh
      simp [f,hv,hh]
    have hw := he i hz (Pi.single j 1)
    simp [f,j] at hw
  · intro a b hab
    change pattern (x i) (y i) a b
    rw [hy]
    exact hab

theorem cancel {c a b x y : K} (ha : c = 0 → b = 0) (hb : b = 0 → a = 0)
    (h : c*y = (a/b)*(c*x)) : b*y = a*x := by
  by_cases h₀ : c = 0
  · simp [ha h₀,hb (ha h₀)]
  by_cases h₁ : b = 0
  · simp [h₁,hb h₁]
  have hh := congrArg (fun z => b*z) h
  rw [← mul_assoc b (_ / _),mul_div_cancel₀ _ h₁] at hh
  exact mul_left_cancel₀ h₀ (by linear_combination hh)

theorem two_rows {u : Vec K (d+1+1)} {v w : Vec K (k+1+1)} (hu : u 0 = 1)
    (hw : w 0 = 1)
    (hne : w (Fin.succ (0 : Fin (k+1))) ≠ v (Fin.succ (0 : Fin (k+1))))
    (x y : Fin (k+1) → Vec K m) (hx : ∀ j, j ≠ 0 → x j = 0)
    (he : rect u w * tailMap v y =
      rect (Pi.single (Fin.succ (0 : Fin (d+1))) 1) w * tailMap v x) : x 0 = 0 := by
  funext l
  have h₀ := congrArg (fun A => A 0 l) he
  have h₁ := congrArg (fun A => A (Fin.succ (0 : Fin (d+1))) l) he
  simp only [Return.tail_product,hu,hw,one_mul] at h₀ h₁
  simp at h₀
  have hz : (w (Fin.succ (0 : Fin (k+1))) - v (Fin.succ (0 : Fin (k+1)))) * x 0 l = 0 := by
    have hh (t : Vec K (k+1+1)) :
        ∑ a, t a.succ * x a l = t (Fin.succ (0 : Fin (k+1))) * x 0 l :=
      Finset.sum_eq_single 0 (fun a _ ha => by simp [hx a ha]) (by simp)
    rw [h₀,mul_zero,Pi.single_eq_same,one_mul,hh v,hh w] at h₁
    linear_combination -h₁
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

include S in
theorem obstruction [Infinite K] :
    ∃ N : Normal K (d+1) (k+1) m r (d+1),
      ∀ U : Submodule K (Vec K r), U ≤ LinearMap.range N.X →
      (∀ x ∈ U, N.D 0 * x ∈ U) → ∀ x, N.X x ∈ U → (∀ j, j ≠ 0 → x j = 0) → x 0 = 0 := by
  obtain ⟨u,v,u',v',⟨hu,hv,hn⟩,⟨hu',hv',hn'⟩,hne,hf⟩ := twins S
  obtain ⟨N,hX,hD⟩ := S.normalize_at (Function.Embedding.refl (Fin (d+1))) u v hu hv hn
  refine ⟨N,?_⟩
  intro U hU hstable x hx hzero
  have hd : N.D 0 = ratio S u v := hD 0
  rw [hd] at hstable
  obtain ⟨y,hy⟩ := hU (stable U _ _ hf hstable _ hx)
  let b : Vec K (d+1+1) := Pi.single (Fin.succ (0 : Fin (d+1))) (1:K)
  have he : S.α (rect u' v') * S.β (tailMap v y) =
      S.α (rect b v') * S.β (tailMap v x) := by
    rw [hX,hX] at hy
    funext t
    exact cancel (fun h => hn t h u' v') (fun h => hn' t h b v') (congrFun hy t)
  have hout := congrArg S.W he
  rw [S.eval,S.eval] at hout
  exact two_rows hu' hv' hne x y hzero hout

end MMField.Directions
