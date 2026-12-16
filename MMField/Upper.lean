module

public import MMField.Layers
public import MMField.Slope

@[expose] public section

/-! Block estimates valid at every width and upper bounds on the limit. -/
noncomputable section
namespace MMField

open Filter
open scoped Topology
variable (K : Type*) [Field K] {p q m D h : ℕ}

theorem rank_blocks_of_bound {w b c : ℕ}
    (small : ∀ u ≤ w, rank K p q u ≤ b*u + c)
    {t : ℕ} (hm : m ≤ t*w) :
    rank K p q m ≤ b*m + t*c := by
  induction t generalizing m with
  | zero =>
    rw [Nat.zero_mul] at hm
    simp [Nat.eq_zero_of_le_zero hm]
  | succ t ih =>
    rw [Nat.succ_mul] at hm
    rw [Nat.succ_mul t c]
    by_cases hw : m ≤ w
    · exact (small m hw).trans (by omega)
    · have h := rank_subadditive K p q (m-w) w
      rw [Nat.sub_add_cancel (by omega : w ≤ m)] at h
      refine h.trans ((Nat.add_le_add (ih (m := m-w) (by omega)) (small w le_rfl)).trans ?_)
      rw [show b*(m-w)+t*c + (b*w+c) = b*((m-w)+w)+(t*c+c) by
           rw [Nat.mul_add]; omega, Nat.sub_add_cancel (by omega : w ≤ m)]

theorem rank_interpolation (hsize : p*q = h+1) (hh : 1 ≤ h)
    (hk : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K) (m : ℕ) :
    rank K p q m ≤ (p+q)*m +
      ((m+(D+h).choose h-1)/(D+h).choose h) * (q*(D+h).choose (h-1)) := by
  refine rank_blocks_of_bound K (w := (D+h).choose h)
    (fun _ hu => rank_partial_layer K hsize hh hk hu) ?_
  have hw : 0 < (D+h).choose h := Nat.choose_pos (by omega)
  have he := Nat.mod_lt (m + (D+h).choose h - 1) hw
  have hd := Nat.div_add_mod' (m + (D+h).choose h - 1) ((D+h).choose h)
  omega

theorem layer_ratio (hsize : p*q = h+1)
    (hk : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K) :
    rank K p q ((D+h).choose h) * (D+1) ≤
      ((p+q)*(D+1)+q*h) * (D+h).choose h := by
  have he := Nat.choose_mul_succ_eq (D+h) h
  rw [show D+h+1-h = D+1 by omega, show D+h+1 = D+1+h by omega] at he
  refine (Nat.mul_le_mul_right (D+1) (rank_full_layer K hsize hk)).trans ?_
  rw [Nat.add_mul, Nat.mul_assoc q, ← he]
  exact le_of_eq (by ring)

theorem slope_layer (hsize : p*q = h+1)
    (hk : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K) :
    slope K p q ≤ (p:ℝ) + q + (q:ℝ)*h / ((D:ℝ)+1) := by
  have hm : 0 < (D+h).choose h := Nat.choose_pos (by omega)
  refine (slope_le_ratio K p q hm).trans ?_
  have he : (rank K p q (Nat.choose (D+h) h) : ℝ) * (D+1 : ℝ) ≤
      (((p:ℝ)+q)*(D+1:ℝ)+(q:ℝ)*h) * (Nat.choose (D+h) h : ℝ) := by
    exact_mod_cast layer_ratio K hsize hk
  have ht : (0:ℝ) < (D:ℝ)+1 := by positivity
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
  apply le_of_mul_le_mul_right _ ht
  apply he.trans
  rw [mul_right_comm _ (Nat.cast (Nat.choose (D+h) h) : ℝ), add_mul ((p:ℝ)+q) _ ((D:ℝ)+1), div_mul_cancel₀ _ ht.ne']

theorem slope_le_infinite [Infinite K] (hp : 0 < p) (hq : 0 < q) :
    slope K p q ≤ (p:ℝ) + q := by
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp hq).ne'
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht' := (tendsto_const_nhds (x := (q:ℝ)*h)).div_atTop ht
  have hlim := tendsto_const_nhds (x := (p:ℝ)+q) |>.add ht'
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim <| Eventually.of_forall fun D =>
    slope_layer K (D := D) hh (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk K))

theorem slope_le_finite [Fintype K] (hsize : p*q = h+1) :
    slope K p q ≤ (p:ℝ) + q + (q:ℝ)*h / Fintype.card K := by
  obtain ⟨D,hD⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := K)).ne'
  have hK : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K := by rw [Cardinal.mk_fintype, hD]
  simpa only [hD, Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] using slope_layer K hsize hK

end MMField
