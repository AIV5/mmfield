module

public import MMField.Diagonal
public import MMField.Core
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section

/-!
Generic normalization, allowing zero terms in a bilinear algorithm.
Every nonzero first form is made nonzero on the same rank-one input.
At the remaining positions all first forms used below vanish, so division
by zero in those positions is harmless.
-/

noncomputable section
namespace MMField.Normalize

variable {K : Type*} [Field K] {p k m r d : ℕ}

theorem generic [Infinite K] {ι : Type*} [Finite ι] (f : ι → Module.Dual K (Vec K (k+1))) :
    ∃ v : Vec K (k+1), v 0 = 1 ∧ ∀ i, f i v = 0 → ∀ w, f i w = 0 := by
  classical
  let I := {i // ∃ w, f i w ≠ 0}
  let g : Option I → Module.Dual K (Vec K (k+1)) :=
    fun i => i.elim (LinearMap.proj 0) (fun j => f j.val)
  have he : ∀ i, ∃ w, g i w ≠ 0 := by
    rintro (_|i)
    · exact ⟨fun _ => 1,one_ne_zero⟩
    · exact i.property
  obtain ⟨v,hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists g he
  have h0 : v 0 ≠ 0 := hv none
  refine ⟨(v 0)⁻¹ • v, inv_mul_cancel₀ h0, ?_⟩
  intro i hi w
  rw [map_smul, smul_eq_mul] at hi
  by_contra hn
  exact hv (some ⟨i,w,hn⟩) ((mul_eq_zero.mp hi).resolve_left (inv_ne_zero h0))

def rect {p q : ℕ} (u : Vec K p) (v : Vec K q) : Mat K p q :=
  Matrix.of fun i j => u i * v j

def rectLeft {p q : ℕ} (v : Vec K q) : Vec K p →ₗ[K] Mat K p q where
  toFun u := rect u v
  map_add' x y := by ext; simp [rect,add_mul]
  map_smul' c x := by ext; simp [rect,mul_assoc]

def rectRight {p q : ℕ} (u : Vec K p) : Vec K q →ₗ[K] Mat K p q where
  toFun v := rect u v
  map_add' x y := by ext; simp [rect,mul_add]
  map_smul' c x := by ext; simp [rect,mul_left_comm]

theorem normalizer_avoiding [Infinite K] {ι : Type*} [Finite ι]
    (S : Scheme K (p+1) (k+1) m r) (f : ι → Module.Dual K (Vec K (k+1))) :
    ∃ (u : Vec K (p+1)) (v : Vec K (k+1)), u 0 = 1 ∧ v 0 = 1 ∧
      (∀ t, S.α (rect u v) t = 0 → ∀ x y, S.α (rect x y) t = 0) ∧
      ∀ i, f i v = 0 → ∀ w, f i w = 0 := by
  classical
  have h : ∀ t, ∃ y, (∀ x, S.α (rect x y) t = 0) → ∀ x z, S.α (rect x z) t = 0 := by
    intro t
    by_cases hw : ∃ x z, S.α (rect x z) t ≠ 0
    · obtain ⟨x,z,hz⟩ := hw
      exact ⟨z,fun h => False.elim (hz (h x))⟩
    · push Not at hw
      exact ⟨0,fun _ => hw⟩
  choose y hy using h
  obtain ⟨u,hu,hu'⟩ := generic (fun t => (LinearMap.proj t).comp
    (S.α.comp (rectLeft (y t))))
  let g := fun t => (LinearMap.proj t).comp (S.α.comp (rectRight u))
  obtain ⟨v,hv,hv'⟩ := generic (Sum.elim g f)
  exact ⟨u,v,hu,hv,fun t ht => hy t (hu' t (hv' (.inl t) ht (y t))),
    fun i => hv' (.inr i)⟩

theorem normalizer [Infinite K] (S : Scheme K (p+1) (k+1) m r) :
    ∃ (u : Vec K (p+1)) (v : Vec K (k+1)), u 0 = 1 ∧ v 0 = 1 ∧
      ∀ t, S.α (rect u v) t = 0 → ∀ x y, S.α (rect x y) t = 0 := by
  obtain ⟨u,v,hu,hv,h,_⟩ := normalizer_avoiding S (fun _ : Empty => 0)
  exact ⟨u,v,hu,hv,h⟩

def headInput (z : Vec K m) : Mat K (k+1) m :=
  Matrix.of fun i l => if i = 0 then z l else 0

def headMap : Vec K m →ₗ[K] Mat K (k+1) m where
  toFun z := headInput z
  map_add' x y := by ext i; by_cases h : i = 0 <;> simp [headInput,h]
  map_smul' c x := by ext i; by_cases h : i = 0 <;> simp [headInput,h]

def tailInput (v : Vec K (k+1)) (x : Fin k → Vec K m) : Mat K (k+1) m :=
  Matrix.of fun i l => Fin.cases (-(∑ j, v j.succ * x j l)) (fun j => x j l) i

def tailMap (v : Vec K (k+1)) : (Fin k → Vec K m) →ₗ[K] Mat K (k+1) m where
  toFun x := tailInput v x
  map_add' x y := by
    ext i l
    cases i using Fin.cases <;> simp [tailInput,mul_add,Finset.sum_add_distrib,add_comm]
  map_smul' c x := by
    ext i l
    cases i using Fin.cases <;> simp [tailInput,Finset.mul_sum,mul_left_comm]

theorem rect_tail (u : Vec K (p+1)) {v : Vec K (k+1)} (hv : v 0 = 1)
    (x : Fin k → Vec K m) : rect u v * tailMap v x = 0 := by
  ext i l
  simp [Matrix.mul_apply, Fin.sum_univ_succ, rect, tailMap, tailInput, hv,
    Finset.mul_sum, mul_assoc]

theorem rect_head (u : Vec K (p+1)) {v : Vec K (k+1)} (hv : v 0 = 1)
    (z : Vec K m) : rect u v * headMap z = rect u z := by
  ext i l
  simp [Matrix.mul_apply, rect, headMap, headInput, hv]

theorem rect_pick (u : Vec K (p+1)) (v : Vec K (k+1))
    (x : Fin k → Vec K m) (j : Fin k) :
    rect u (Pi.single j.succ 1) * tailMap v x = rect u (x j) := by
  ext i l
  simp [Matrix.mul_apply,rect,tailMap,tailInput,Pi.single_apply,ite_mul,mul_ite]

def project (u : Vec K (p+1)) (e : Fin d ↪ Fin p) :
    Mat K (p+1) m →ₗ[K] (Fin d → Vec K m) where
  toFun A i j := A (e i).succ j - u (e i).succ * A 0 j
  map_add' A B := by funext i j; simp [mul_add]; abel
  map_smul' c A := by funext i j; simp [mul_sub,mul_left_comm]

theorem project_zero {u : Vec K (p+1)} (hu : u 0 = 1) (e : Fin d ↪ Fin p) (z : Vec K m) :
    project u e (rect u z) = 0 := by
  funext i j
  simp [project,rect,hu]

theorem project_pick (u : Vec K (p+1)) (e : Fin d ↪ Fin p) (i : Fin d) (z : Vec K m) :
    project u e (rect (Pi.single (e i).succ 1) z) = row (K:=K) i z := by
  funext l j
  by_cases h : l = i
  · subst l
    simp [project,rect,row]
  · simp [project,rect,row,Pi.single_apply,h,Ne.symm (Fin.succ_ne_zero (e i))]

end MMField.Normalize
