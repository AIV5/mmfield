module

public import MMField.NarrowJets
public import MMField.PowerLimit

@[expose] public section

/-! A partial power correction for two inner coordinates. This proof
uses the p-1 positive output rows as directions. -/

noncomputable section
namespace MMField
open Filter
variable (K : Type*) [Field K] {p m n : ℕ}

theorem rank_narrow_budget (hp : 5 ≤ p) (hsize : rank K p 2 m < (n+1)^(p-1)) :
    m ≤ 16*(p-1)^5*n*(rank K p 2 m-(p+2)*m) := by
  obtain ⟨d,rfl⟩ : ∃ d, p = d+1 := ⟨p-1,by omega⟩
  have hb := rank_baseline K (by omega : 2 ≤ d+1) (by decide : 2 ≤ 2) (by omega) m
  obtain ⟨S⟩ := ((optimal K (d+1) 2 m).baseChange (algebraMap K (AlgebraicClosure K))).scheme
  obtain ⟨C⟩ := S.narrow (by omega) (Nat.add_sub_of_le hb).symm
  exact C.budget (by omega) hsize

theorem rank_narrow_power (hp : 5 ≤ p) (hm : 0 < m) :
    (m:ℝ)^((1:ℝ)-1/((p-1:ℕ):ℝ)) / (32*((p:ℝ)-1)^5) ≤
      (rank K p 2 m:ℝ)-(p+2:ℝ)*m := by
  have hc : p*2 ≤ 2^(p-1) := by
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ p hp ih =>
      rw [show p+1-1=p-1+1 by omega,pow_succ]
      omega
  have he := PowerBound.extract (by omega) hc
    (rank_baseline K (by omega) (by decide) (by omega) m) hm (c:=16*(p-1)^5)
    (fun _ => rank_narrow_budget K hp)
  have ht : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  rw [div_le_iff₀ (by have := sub_pos.mpr ht; positivity),mul_comm]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega),← mul_assoc] at he
  rw [Nat.cast_sub (by omega)]
  norm_num at he ⊢
  exact he

theorem tendsto_narrow_excess (hp : 5 ≤ p) :
    Tendsto (fun m : ℕ => (rank K p 2 m:ℝ)-(p+2:ℝ)*m) atTop atTop := by
  have hd : (1:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 1 < p-1 by omega)
  have ht : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have he : (0:ℝ) < 1-1/((p-1:ℕ):ℝ) := by
    rw [sub_pos,div_lt_one (by linarith)]
    exact hd
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (show (0:ℝ) < 32*((p:ℝ)-1)^5 by have := sub_pos.mpr ht; positivity))
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact rank_narrow_power K hp hm

end MMField
