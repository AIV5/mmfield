module

public import MMField.RankPencil

@[expose] public section

/-! Independence of first-order observations at distinct scalars.
Applying a shifted difference twice removes one point. This works
even if a scalar is zero or the characteristic is two. -/

namespace MMField
open Finset
variable {K ι : Type*} [Field K]

private theorem two_step (a b t u : K) (j : ℕ) :
    (a*(t-u)^2+2*b*t*(t-u)+(j:K)*(b*(t-u)^2))*t^j =
      (a+((j+2:ℕ):K)*b)*t^(j+2) - 2*u*((a+((j+1:ℕ):K)*b)*t^(j+1)) +
      u^2*((a+(j:K)*b)*t^j) := by
  rw [pow_add,pow_add]
  push_cast
  ring

theorem double_roots (t : ι → K) (ht : Function.Injective t)
    (s : Finset ι) (a b : ι → K)
    (h : ∀ j : ℕ, j < 2*s.card → ∑ i ∈ s, (a i+(j:K)*b i)*t i^j = 0) :
    ∀ i ∈ s, a i = 0 ∧ b i * t i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at h
    let A := fun i => a i*(t i-t l)^2 + 2*b i*t i*(t i-t l)
    let B := fun i => b i*(t i-t l)^2
    have hh (j : ℕ) (hj : j < 2*s.card) :
        ∑ i ∈ s, (A i+(j:K)*B i)*t i^j = 0 := by
      have he : ∑ i ∈ insert l s, (A i+(j:K)*B i)*t i^j = 0 := by
        simp only [A,B,two_step,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum,h (j+2) (by omega),h (j+1) (by omega),h j (by omega),
          mul_zero,sub_zero,add_zero]
      rw [Finset.sum_insert hl] at he
      simpa [A,B] using he
    have hi (i) (hi : i ∈ s) : a i = 0 ∧ b i * t i = 0 := by
      obtain ⟨ha,hb⟩ := ih A B hh i hi
      have hn : (t i-t l)^2 ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr (ht.ne (fun e => hl (e ▸ hi))))
      have hb' : b i * t i = 0 :=
        (mul_eq_zero.mp (show b i * t i * (t i-t l)^2 = 0 by
          rw [mul_right_comm]; exact hb)).resolve_right hn
      unfold A at ha
      rw [mul_assoc 2,hb',mul_zero,zero_mul,add_zero] at ha
      exact ⟨(mul_eq_zero.mp ha).resolve_right hn,hb'⟩
    intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl|hs
    · have h₀ := h 0 (by omega)
      have h₁ := h 1 (by omega)
      rw [Finset.sum_insert hl,Finset.sum_eq_zero (fun j hj => by simp [(hi j hj).1])] at h₀
      simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one] at h₀
      rw [Finset.sum_insert hl,Finset.sum_eq_zero
        (fun j hj => by simp [(hi j hj).1,(hi j hj).2])] at h₁
      exact ⟨h₀,by simpa [h₀] using h₁⟩
    · exact hi i hs

theorem observation_injective (t : Fin 12 → K) (ht : Function.Injective t) (x : Fin 12 → K)
    (h : ∀ j : ℕ, j < 24 → ∑ i, (j+1) • (t i^j * x i) = 0) : ∀ i, x i = 0 := by
  have he (j : ℕ) (hj : j < 2*(Finset.univ : Finset (Fin 12)).card) :
      ∑ i, (x i+(j:K)*x i)*t i^j = 0 := by
    refine Eq.trans ?_ (h j (by simpa using hj))
    apply Finset.sum_congr rfl
    intro i _
    rw [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  exact fun i => (double_roots t ht Finset.univ x x he i (Finset.mem_univ _)).1

end MMField
