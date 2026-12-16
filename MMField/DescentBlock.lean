module

public import MMField.Resampling
public import MMField.Leibniz

@[expose] public section

/-! Exact finite-width descent of a coefficient formula. The encoding of
columns is common to all terms. Only their interpolation maps differ. -/

noncomputable section
namespace MMField
open MvPolynomial Module
namespace Descent
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] {p q m n r N : ℕ}

theorem combine (A : Fin r → Mat R p q) (B : Fin r → Mat R q m)
    (H : Fin r → Mat R p m) (c : R)
    (h : ∀ i j k l u v, ∑ t, A t i j * B t k l * H t u v =
      if i = u ∧ j = k ∧ l = v then c else 0)
    (x : Fin n → R) (d : Fin n → R →ₗ[K] K)
    (hd : ∀ l v, d v (c * x l) = if l = v then 1 else 0)
    (a : Fin r → Fin N → Mat K p q) (b : Fin r → Fin N → R →ₗ[K] K)
    (D : Fin r → Fin N → R)
    (he : ∀ t i j k l z,
      ∑ s, (a t s i j * b t s (B t k l * x z)) • D t s =
        A t i j * (B t k l * x z)) :
    HasFormula K p q (m*n) (r*N) := by
  let e : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine coefficients_of_fintype (ι := Fin r × Fin N) (by simp)
    (fun t => a t.1 t.2)
    (fun t => Matrix.of fun k l => b t.1 t.2 (B t.1 k (e l).1 * x (e l).2))
    (fun t => Matrix.of fun u v => d (e v).2 (H t.1 u (e v).1 * D t.1 t.2)) ?_
  intro i j k l u v
  rw [Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  calc
    _ = ∑ t, d (e v).2 ((A t i j * B t k (e l).1 * H t u (e v).1) * x (e l).2) := by
      apply Finset.sum_congr rfl
      intro t _
      let f := (d (e v).2).comp (LinearMap.mulLeft K (H t u (e v).1))
      have ht := congrArg f (he t i j k (e l).1 (e l).2)
      rw [map_sum] at ht
      simp only [map_smul, smul_eq_mul] at ht
      refine ht.trans ?_
      dsimp [f]
      congr 1
      ac_rfl
    _ = _ := by
      rw [← map_sum, ← Finset.sum_mul, h]
      have hv : l = v ↔ (e l).1 = (e v).1 ∧ (e l).2 = (e v).2 :=
        e.injective.eq_iff.symm.trans Prod.ext_iff
      simp only [hv, ite_mul, zero_mul, apply_ite (d (e v).2), map_zero, hd]
      split_ifs <;> grind

theorem vars_card (p q : ℕ) : Fintype.card (Vars p q) = (p+q)^2 := by
  simp [Vars, Index]
  ring

end Descent
open Descent

/-- An algorithm over a finite extension gives a wider algorithm over K.
The size of the interpolation grid is the only restriction on the field. -/
theorem HasFormula.descend_block {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Module.Finite K E] {p q m r n : ℕ} (h : HasFormula E p q m r)
    (T : Finset K) (hT : (p+q)^2 * (n+q+1) < T.card) :
    HasFormula K p q (m * (finrank K E * (n+1)^((p+q)^2)))
      (r * (finrank K E * (n+q+1+1)^((p+q)^2))) := by
  rw [← vars_card] at hT ⊢
  obtain ⟨U,V,W,h⟩ := h.coefficients
  obtain ⟨x,d,hx,hd⟩ := decode K (det_ne_zero E p q)
    (box_dim_base K E (Vars p q) n).2
  choose a b D hD using fun t => resample T hT
    (box_dim_base K E (Vars p q) (n+q+1)).2 (U t)
  exact combine (fun t => generic (U t)) (fun t => second p (V t))
    (fun t => (P E p q).adjugate.transpose * (W t).map (C (σ := Vars p q))) _
    (transform C h (P E p q) (S E p q)) x d hd a b D
    (fun t i j k l z => hD t i j _ (product_mem (U t) (V t) i j k l (hx z)))

end MMField
