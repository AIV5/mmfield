module

public import MMField.ChartJets
public import MMField.Baseline

@[expose] public section

/-! Dimension bound before taking roots. The algorithm is only analyzed
after extending scalars. Its length stays unchanged. -/

noncomputable section
namespace MMField
open Module

namespace Chart

def cleanCost (p q δ : ℕ) := q*(14*δ) + p*(q*q)*(δ+q*(14*δ))

theorem clean_cost {p q : ℕ} (hp : 4 ≤ p) (hq : 3 ≤ q) (hle : q ≤ p) (δ : ℕ) :
    cleanCost p q δ ≤ 16*(p*q)^2*δ := by
  let s := p*q
  have hs : 12 ≤ s := (Nat.mul_le_mul hp hq)
  have he : q^2 ≤ s := by unfold s; rw [sq]; exact Nat.mul_le_mul_right q hle
  have hf : 4*q ≤ s := Nat.mul_le_mul_right q hp
  have h₀ : 14*q ≤ s^2 := by nlinarith
  have h₁ : s*q ≤ s^2 := by nlinarith [Nat.mul_le_mul_left s (show q ≤ s by omega)]
  have h₂ : s*q^2 ≤ s^2 := by nlinarith [Nat.mul_le_mul_left s he]
  have h₃ : 14*q + s*q + 14*s*q^2 ≤ 16*s^2 := by linarith
  convert Nat.mul_le_mul_right δ h₃ using 1
  unfold cleanCost s
  ring

theorem error_cost {p q : ℕ} (hp : 4 ≤ p) (hq : 3 ≤ q) (hle : q ≤ p) (δ : ℕ) :
    let b := cleanCost p q δ
    ((b+(p*q)*b) + p*q*(δ+b)) + (b+(p*q)*b) ≤ 65*(p*q)^3*δ := by
  let s := p*q
  have hs : 12 ≤ s := Nat.mul_le_mul hp hq
  have h₀ : 2*cleanCost p q δ ≤ s*cleanCost p q δ := Nat.mul_le_mul_right _ (by omega)
  have h₁ := Nat.mul_le_mul_left s (clean_cost hp hq hle δ)
  have h₂ : s*δ ≤ s^3*δ := Nat.mul_le_mul_right δ (Nat.le_self_pow (by decide : 3 ≠ 0) s)
  change s*cleanCost p q δ ≤ s*(16*s^2*δ) at h₁
  change _ ≤ 65*s^3*δ
  change ((cleanCost p q δ+s*cleanCost p q δ)+s*(δ+cleanCost p q δ))+
    (cleanCost p q δ+s*cleanCost p q δ) ≤ _
  nlinarith only [h₀,h₁,h₂]

theorem total_cost {s : ℕ} (hs : 1 ≤ s) (n δ : ℕ) :
    (s-1+2)*((s-1)*n)*((s-1)*(65*s^3*δ)) ≤ 65*s^6*n*δ := by
  have he : (s-1+2)*(s-1) ≤ s^2 := by
    have := Nat.sub_add_cancel hs
    generalize s-1 = h at *
    subst s
    nlinarith
  have h := Nat.mul_le_mul he (Nat.sub_le s 1)
  convert Nat.mul_le_mul_right (65*s^3*n*δ) h using 1 <;> ring

variable {K : Type*} [Field K] [IsAlgClosed K] {p q m r n δ : ℕ} [NeZero p] [NeZero q]
  (C : Chart K p q m r)

theorem power_budget (hp : 4 ≤ p) (hq : 3 ≤ q) (hle : q ≤ p)
    (hδ : r = (p+q)*m+δ) (hs : OnLarge K (q*(14*δ)) C.Start)
    (hsize : r < (n+1)^(p*q-1)) :
    m ≤ 65*(p*q)^6*n*δ := by
  have hc : OnLarge K (cleanCost p q δ) C.Clean := C.clean_large hδ hs
  have hb (u : Dir p q) := (C.error_bound hδ hc u).trans (error_cost hp hq hle δ)
  have he := Jets.growth_of_maps C.point (Prod.snd : Fin q × Fin r → Fin r)
    (n := n) (by rw [Fintype.card_fin,dir_card]; exact hsize) C.jets
    (fun u => C.T u.val.1 u.val.2) C.jets_first C.jets_joint
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun u _ => hb u
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ha
  have hh := he.trans (Nat.mul_le_mul_left _ ha)
  rw [dir_card,show finrank K (Vec K m) = m by simp [Vec]] at hh
  exact hh.trans (total_cost (show 1 ≤ p*q from Nat.mul_pos (by omega) (by omega)) n δ)

end Chart

theorem HasFormula.power_budget {K : Type*} [Field K] {p q m r n δ : ℕ}
    (h : HasFormula K p q m r) (hp : 4 ≤ p) (hq : 3 ≤ q) (hle : q ≤ p)
    (hδ : r = (p+q)*m+δ) (hsize : r < (n+1)^(p*q-1)) :
    m ≤ 65*(p*q)^6*n*δ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  obtain ⟨S⟩ := (h.baseChange (algebraMap K (AlgebraicClosure K))).scheme
  obtain ⟨C,hs⟩ := S.chart (by omega) (by omega) hδ
  exact C.power_budget hp hq hle hδ hs hsize

theorem rank_power_budget (K : Type*) [Field K] {p q m n : ℕ}
    (hp : 4 ≤ p) (hq : 3 ≤ q) (hle : q ≤ p)
    (hsize : rank K p q m < (n+1)^(p*q-1)) :
    m ≤ 65*(p*q)^6*n*(rank K p q m - (p+q)*m) := by
  have hb := rank_baseline K (by omega : 2 ≤ p) (by omega : 2 ≤ q) (by omega) m
  exact (optimal K p q m).power_budget hp hq hle (Nat.add_sub_of_le hb).symm hsize

end MMField
