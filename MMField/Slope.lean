module

public import MMField.Diagonal
public import MMField.Blocks
public import Mathlib.Analysis.Subadditive

@[expose] public section

/-! The limiting rank per column. The infimum excludes zero, even though
the rank and the subadditive sequence are defined at zero. -/

noncomputable section
namespace MMField

open Filter
open scoped Topology

variable (K : Type*) [Field K] (p q : ℕ)

theorem subadditive_cast : Subadditive (fun m => (rank K p q m : ℝ)) := by
  intro m n
  simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr (rank_subadditive K p q m n)

def slope : ℝ := (subadditive_cast K p q).lim

theorem slope_eq_sInf :
    slope K p q = sInf ((fun m : ℕ => (rank K p q m : ℝ) / m) '' Set.Ici 1) := by
  rw [slope, Subadditive.lim]

theorem ratios_bddBelow :
    BddBelow (Set.range fun m : ℕ => (rank K p q m : ℝ) / m) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem tendsto_ratio :
    Tendsto (fun m : ℕ => (rank K p q m : ℝ) / m) atTop (𝓝 (slope K p q)) :=
  (subadditive_cast K p q).tendsto_lim (ratios_bddBelow K p q)

theorem slope_le_ratio {m : ℕ} (hm : 0 < m) :
    slope K p q ≤ (rank K p q m : ℝ) / m :=
  (subadditive_cast K p q).lim_le_div (ratios_bddBelow K p q) hm.ne'

theorem le_slope_iff (c : ℝ) :
    c ≤ slope K p q ↔ ∀ m : ℕ, 0 < m → c * m ≤ (rank K p q m : ℝ) := by
  constructor
  · intro hc m hm
    exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp (hc.trans (slope_le_ratio K p q hm))
  · intro h
    apply ge_of_tendsto (tendsto_ratio K p q)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr (h m hm)

theorem slope_le_of_rank_le (c : ℝ)
    (h : ∀ᶠ m : ℕ in atTop, (rank K p q m : ℝ) ≤ c * m) :
    slope K p q ≤ c := by
  apply le_of_tendsto (tendsto_ratio K p q)
  filter_upwards [eventually_gt_atTop (0 : ℕ), h] with m hm he
  exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr he

theorem slope_nonneg : 0 ≤ slope K p q :=
  (le_slope_iff K p q 0).mpr fun _ _ => by simp

theorem slope_le_naive : slope K p q ≤ (p:ℝ) * q := by
  simpa using slope_le_ratio K p q Nat.one_pos

theorem slope_ge_output (hq : 0 < q) : (p:ℝ) ≤ slope K p q := by
  rw [le_slope_iff]
  intro m _
  exact_mod_cast rank_output K p m hq

theorem slope_swap : slope K p q = slope K q p := by
  unfold slope
  apply tendsto_nhds_unique (tendsto_ratio K p q)
  have he : rank K p q = rank K q p := funext (rank_swap_first K p q)
  change Tendsto _ _ (𝓝 (slope K q p))
  rw [he]
  exact tendsto_ratio K q p

@[simp] theorem slope_outer : slope K p 1 = p := by
  exact le_antisymm (by simpa using slope_le_naive K p 1)
    (slope_ge_output K p 1 Nat.one_pos)

@[simp] theorem slope_one_row : slope K 1 q = q := by
  rw [slope_swap, slope_outer]

theorem slope_baseChange {K L : Type*} [Field K] [Field L] (f : K →+* L) (p q : ℕ) :
    slope L p q ≤ slope K p q := by
  refine le_of_tendsto_of_tendsto (tendsto_ratio L p q) (tendsto_ratio K p q) ?_
  exact Eventually.of_forall fun m =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_baseChange f p q m)) (Nat.cast_nonneg _)

theorem slope_equiv {K L : Type*} [Field K] [Field L] (f : K ≃+* L) (p q : ℕ) :
    slope L p q = slope K p q :=
  le_antisymm (slope_baseChange f.toRingHom p q) (slope_baseChange f.symm.toRingHom p q)

/-- A signed linear rank gap passes to the limit with the same sign. -/
theorem slope_gap {K L : Type*} [Field K] [Field L] {p q c : ℕ}
    (h : ∀ᶠ m : ℕ in atTop, rank K p q m + c*m ≤ rank L p q m) :
    slope K p q + c ≤ slope L p q := by
  refine le_of_tendsto_of_tendsto ((tendsto_ratio K p q).add_const (c : ℝ))
    (tendsto_ratio L p q) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), h] with m hm he
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  change (rank K p q m : ℝ) / m + c ≤ (rank L p q m : ℝ) / m
  rw [le_div_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']
  exact_mod_cast he

end MMField
