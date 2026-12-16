module

public import MMField.Truncated
public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A choice of the degree by the first small successive ratio.
All preceding layers then decrease geometrically in the reverse direction,
which controls the cost of the lower degree produced by finite-field reduction. -/

noncomputable section
namespace MMField.Cut

open PartialBlock Finset

variable {Q h d : ℕ}

theorem weight_one (Q h d : ℕ) (i : Fin (h+1)) :
    ∑ w ∈ layerSet Q h (d+1), w i ≤ ∑ v ∈ layerSet Q h d, (v i+1) := by
  let S := (layerSet Q h (d+1)).filter fun w => w i ≠ 0
  have he : ∑ w ∈ S, w i = ∑ w ∈ layerSet Q h (d+1), w i :=
    sum_filter_of_ne fun _ _ h => h
  have hs : S ⊆ (layerSet Q h d).image (mulX i) := by
    intro w hw
    obtain ⟨hl,hi⟩ := mem_filter.mp hw
    let v := fun j => w j - if j = i then 1 else 0
    have hv : mulX i v = w := by
      funext j
      by_cases hj : j = i
      · simp [hj,mulX,v]; omega
      · simp [hj,mulX,v]
    obtain ⟨hd,hb⟩ := mem_layer.mp hl
    have ht : PartialBlock.degree v = d := by
      apply Nat.succ.inj
      change PartialBlock.degree v + 1 = d + 1
      rw [← degree_mulX (i := i), hv, hd]
    exact mem_image.mpr ⟨v, mem_layer.mpr ⟨ht, fun j =>
      (Nat.sub_le _ _).trans_lt (hb j)⟩, hv⟩
  rw [← he]
  calc
    _ ≤ ∑ w ∈ (layerSet Q h d).image (mulX i), w i :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [sum_image (mulX_injective i).injOn]
      simp [mulX]

theorem weight_total (Q h d : ℕ) :
    (layerSet Q h (d+1)).card * (d+1) ≤ (layerSet Q h d).card * (d+(h+1)) := by
  have hs {n : ℕ} (w : Fin (h+1) → ℕ) (hw : w ∈ layerSet Q h n) :
      ∑ i, w i = n := by
    have he := (Layers.degree_eq w).trans (mem_layer.mp hw).1
    simpa [Finsupp.degree_eq_sum] using he
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => weight_one Q h d i
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := layerSet Q h d)] at he
  calc
    _ = ∑ w ∈ layerSet Q h (d+1), ∑ i, w i := by
      rw [sum_congr rfl (fun w hw => hs w hw)]
      simp
    _ ≤ _ := he
    _ = _ := by
      have ht (w) (hw : w ∈ layerSet Q h d) : ∑ i, (w i + 1) = d + (h+1) := by
        rw [Finset.sum_add_distrib, hs w hw]
        simp
      rw [sum_congr rfl ht]
      simp

/-- A purely numerical lemma. Stop at the first ratio at most x + 2. -/
theorem first_small (a : ℕ → ℕ) (p : ℕ) (ha : a 0 = 1)
    (hp : a (p+1) * (p+1) ≤ a p * (p+2*p)) (x : ℝ) (hx : 1 ≤ x) :
    ∃ d ≤ p, 0 < a d ∧ (a (d+1) : ℝ) ≤ (x+2) * (a d : ℝ) ∧
      ∀ j ≤ d, x^j * a (d-j) ≤ (a d : ℝ) := by
  let P := fun i => (a (i+1) : ℝ) ≤ (x+2) * a i
  have hlast : P p := by
    have hl : a (p+1) ≤ 3*a p := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p)
      exact hp.trans (by nlinarith)
    exact (show (a (p+1) : ℝ) ≤ 3 * a p by exact_mod_cast hl).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  classical
  have hex : ∃ i, P i := ⟨p, hlast⟩
  let d := Nat.find hex
  have hprev (k : ℕ) (hk : k < d) : x * (a k : ℝ) < a (k+1) := by
    have hlt : (x+2) * (a k : ℝ) < a (k+1) := lt_of_not_ge (Nat.find_min hex hk)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hlt
  have hpos : 0 < a d := by
    by_cases hz : d = 0
    · simp [hz,ha]
    have ht := hprev (d-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht
    exact Nat.cast_pos.mp (lt_of_le_of_lt (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ht)
  refine ⟨d,Nat.find_min' hex hlast,hpos,Nat.find_spec hex,?_⟩
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := hprev (d-(j+1)) (by omega)
    rw [show d-(j+1)+1 = d-j by omega] at ht
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht.le (pow_nonneg (by linarith : 0 ≤ x) _)).trans
      (ih (by omega))

end MMField.Cut
