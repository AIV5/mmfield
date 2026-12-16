module

public import MMField.SingleDirection
public import MMField.FiniteRemainder

@[expose] public section

/-! Over a finite field, tracking just one direction gives a stronger
linear term whenever one fixed dimension is at least five. -/

noncomputable section
namespace MMField
open Module LinearMap Submodule

variable {K : Type*} [Field K] {p q d k m r s δ : ℕ}

namespace Normal
variable (N : Normal K p k m r (d+1))

theorem single_orbit (s : ℕ) :
    OnLarge K (s*finrank K (LinearMap.range (N.F 0))) (fun x =>
      N.D 0 ^ s * N.X x ∈ LinearMap.range N.X) := by
  obtain ⟨g,hg⟩ := N.X.exists_leftInverse_of_injective (ker_eq_bot.mpr N.inj)
  let T := g.comp ((LinearMap.mulLeft K (N.D 0)).comp N.X)
  have he : OnLarge K (finrank K (LinearMap.range (N.F 0)))
      (fun x => N.D 0 * N.X x = N.X (T x)) := by
    refine ⟨ker (N.F 0),?_,?_⟩
    · rw [Nat.add_comm,(N.F 0).finrank_range_add_finrank_ker]
    · intro x hx
      let z : ker N.W := ⟨N.D 0 * N.X x,mem_ker.mpr (N.dx 0 x)⟩
      have hz : z ∈ LinearMap.range N.xMap := (Submodule.Quotient.mk_eq_zero _).mp (mem_ker.mp hx)
      obtain ⟨y,hy⟩ := hz
      have hh : N.X y = N.D 0 * N.X x := congrArg Subtype.val hy
      change _ = N.X (g (N.D 0 * N.X x))
      rw [← hh,show g (N.X y) = y from DFunLike.congr_fun hg y]
  induction s with
  | zero => exact OnLarge.all fun x => by simp
  | succ s ih =>
    rw [Nat.succ_mul]
    refine ((ih.pull T).inter he).mono ?_
    intro x hx
    rw [pow_succ,mul_assoc,hx.2]
    exact hx.1

theorem single_return (j : Fin k) (h : N.Detects s j) :
    m ≤ s*finrank K (LinearMap.range (N.F 0)) := by
  have he : OnLarge K (s*finrank K (LinearMap.range (N.F 0)))
      (fun x => (LinearMap.id : Module.End K (Vec K m)) x = 0) := by
    refine ((N.single_orbit s).pull (row j)).mono ?_
    intro x hx
    have hh := h _ hx (by intro i hi; simp [row,hi])
    simpa [row] using hh
  have hh := OnLarge.rank_le LinearMap.id he
  rw [LinearMap.finrank_range_of_inj (fun _ _ h => h)] at hh
  simpa [Vec] using hh

theorem long_side (N : Normal K (d+1) k m r (d+1)) (hd : 4 ≤ d+1)
    (hδ : r = (d+1+1+(k+1))*m+δ) (j : Fin k) (h : N.Detects s j) :
    (d+1-2)*m ≤ (d+1)*s*δ := by
  have hj : finrank K N.J = finrank K (Vec K m) + δ := by
    have he := N.dim
    rw [show finrank K (Vec K m) = m by simp [Vec]]
    simp only [Nat.add_mul,Nat.one_mul] at he hδ
    omega
  have h₀ := N.core.single_direction hd j hj 0
  have ht := Nat.mul_le_mul_left (d+1-2) (N.single_return j h)
  rw [Nat.mul_comm (d+1) s,Nat.mul_assoc s]
  exact ht.trans (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left s h₀)

end Normal

variable (K) [Finite K]

theorem rank_finite_long (hp : 5 ≤ p) (hq : 2 ≤ q) (m : ℕ) :
    (p-3)*m ≤ (p-1)*Nat.card K*(rank K p q m-(p+q)*m) := by
  let _ := Fintype.ofFinite K
  obtain ⟨d,rfl⟩ : ∃ d, p = d+1+1 := ⟨p-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, q = k+1 := ⟨q-1,by omega⟩
  obtain ⟨N,hn⟩ := (optimal K (d+1+1) (k+1) m).detects ⟨0,by omega⟩
  have hb := rank_baseline K (by omega : 2 ≤ d+1+1) hq (by omega) m
  rw [Nat.card_eq_fintype_card,show d+1+1-3=d+1-2 by omega, Nat.add_sub_cancel]
  exact N.long_side (by omega) (Nat.add_sub_of_le hb).symm _ hn

theorem slope_finite_long (hp : 5 ≤ p) (hq : 2 ≤ q) :
    (p:ℝ)+q+((p:ℝ)-3)/(((p:ℝ)-1)*Nat.card K) ≤ slope K p q := by
  have h₀ : 0 < (p-1)*Nat.card K := Nat.mul_pos (by omega) Nat.card_pos
  have he := slope_from_cost K h₀ (rank_finite_long K hp hq)
    (rank_baseline K (by omega) hq (by omega))
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at he
  norm_num at he
  exact he

end MMField
