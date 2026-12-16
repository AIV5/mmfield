module

public import MMField.FourCenter
public import MMField.NarrowPower

@[expose] public section

/-! A lower bound with exponent 2/3 for (4,2) and divergence of the
additive excess throughout the range p,q ≥ 2 and p+q ≥ 6. -/

noncomputable section
namespace MMField.Four
open Module LinearMap Submodule
variable {K : Type*} [Field K] {m r δ n : ℕ} (C : Four K m r δ)

def point (t : Fin r) (i : Fin 3) := C.N.D i t

variable (v : C.U →ₗ[K] Input K m)

def jets : C.U →ₗ[K] Jets.Space K (Fin r) (Fin 3) (Fin r) :=
  C.X.prod ((C.second v).prod (LinearMap.pi (C.P v)))

theorem first : Function.Injective fun x => (C.jets v x).1 :=
  fun _ _ he => Subtype.ext (C.N.inj he)

theorem joint (x : Fin 3 → C.U)
    (h : ∀ a, ∑ i, (C.jets v (x i)).2.2 i a = 0) : x = 0 := by
  have he : ∑ i, C.P v i (x i) = 0 := by
    funext a
    rw [Finset.sum_apply]
    exact h a
  have hh := congrArg (C.N.π.comp C.N.W) he
  rw [map_zero,comp_apply,map_sum,map_sum] at hh
  funext j
  apply Subtype.ext
  funext l
  rw [show l = 0 by omega]
  simpa [C.P_read,Finset.sum_apply,row,Pi.single_apply] using congrFun hh j

theorem error_bound (hv : ∀ x, C.R (C.second v x) = 0)
    (he : OnLarge K (6174*δ) (C.Exact v)) (i) :
    finrank K (LinearMap.range (Jets.errorMap C.point (fun a => a) (C.jets v) C.T i)) ≤
      12510*δ := by
  have hh := he.inter (he.pull (C.T i))
  have hg := OnLarge.many (fun j => C.good_large.pull (C.coeff j))
  rw [Fintype.card_fin] at hg
  rw [show 12510*δ=6174*δ+6174*δ+3*(54*δ) by omega]
  apply OnLarge.rank_le
  refine (hh.inter hg).mono ?_
  intro x hx
  apply sub_eq_zero.mpr
  apply Prod.ext
  · exact hx.1.1.1 i
  apply Prod.ext
  · change C.N.D i * C.second v x - C.P v i x = C.second v (C.T i x)
    rw [P_apply,sub_sub_cancel]
  · funext j
    exact C.P_action v hv hx.1.1 i hx.1.2 j (hx.2 j)

include C in
theorem budget [IsAlgClosed K] (hn : 0 < n) (hsize : r < (n+1)^3) :
    m ≤ 1000000*n*δ := by
  obtain ⟨w,hw,h⟩ := C.centered
  have he := Jets.growth_of_maps C.point (fun a => a)
    (n := n) (by rw [Fintype.card_fin,Fintype.card_fin]; exact hsize)
    (C.jets w) C.T (C.first w) (C.joint w)
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ => C.error_bound w hw h i
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ha
  have hh := he.trans (Nat.mul_le_mul_left _ ha)
  rw [Fintype.card_fin] at hh
  have hd : δ ≤ n*δ := Nat.le_mul_of_pos_left δ hn
  nlinarith only [C.udim,hh,hd,Nat.zero_le (n*δ)]

end MMField.Four

namespace MMField
open Filter
variable (K : Type*) [Field K] {p q m n : ℕ}

theorem rank_four_budget (hsize : rank K 4 2 m < (n+1)^3) :
    m ≤ 1000000*n*(rank K 4 2 m-6*m) := by
  have hb : 6*m ≤ rank K 4 2 m :=
    rank_baseline K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide) m
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h] at hsize
    norm_num at hsize
    omega
  obtain ⟨S⟩ := ((optimal K 4 2 m).baseChange (algebraMap K (AlgebraicClosure K))).scheme
  obtain ⟨C⟩ := S.four (Nat.add_sub_of_le hb).symm
  exact C.budget h hsize

theorem rank_four_power (hm : 0 < m) :
    (m:ℝ)^((2:ℝ)/3) / 2000000 ≤ (rank K 4 2 m:ℝ)-6*m := by
  have he := PowerBound.extract (by decide : 0 < 3) (by decide : 4*2 ≤ 2^3)
    (rank_baseline K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide) m) hm (c:=1000000)
    (fun _ => rank_four_budget K)
  rw [div_le_iff₀ (by norm_num),mul_comm]
  norm_num at he ⊢
  exact he

theorem tendsto_four_excess :
    Tendsto (fun m : ℕ => (rank K 4 2 m:ℝ)-6*m) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (show (0:ℝ) < 2000000 by norm_num))
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact rank_four_power K hm

end MMField
