module

public import MMField.Frobenius
public import MMField.Layers
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
A concrete strict rank gap in characteristic two. The width is symbolic
throughout, so the proof never constructs a matrix with billions of columns.
-/

namespace MMField

theorem upper_six (L : Type*) [Field L] (hL : (50 : Cardinal) ≤ Cardinal.mk L) :
    25 * rank L 6 2 (Nat.choose 60 11) ≤ 211 * Nat.choose 60 11 := by
  have ha := rank_full_layer L (p := 6) (q := 2) (h := 11) (D := 49)
    (by decide) (by exact_mod_cast hL)
  have he : Nat.choose 60 11 * 61 = Nat.choose 61 11 * 50 :=
    Nat.choose_mul_succ_eq 60 11
  change rank L 6 2 (Nat.choose 60 11) ≤
    6 * Nat.choose 60 11 + 2 * Nat.choose 61 11 at ha
  omega

/-- The order-two field is separated from every field with at least 50 elements. -/
theorem gap_two (K L : Type*) [Field K] [Field L] [Fintype K]
    (hK : Fintype.card K = 2) (hL : (50 : Cardinal) ≤ Cardinal.mk L) :
    25 * rank L 6 2 (Nat.choose 60 11) ≤ 211 * Nat.choose 60 11 ∧
    211 * Nat.choose 60 11 < 25 * rank K 6 2 (Nat.choose 60 11) := by
  have hm : 0 < Nat.choose 60 11 := Nat.choose_pos (by decide)
  have hlo := rank_power_lower K (p := 6) (by decide) hm
  rw [hK] at hlo
  exact example_of_bounds hm hlo (upper_six L hL)

theorem gap_two_sixtyfour (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L]
    (hK : Fintype.card K = 2) (hL : Fintype.card L = 64) :
    rank L 6 2 (Nat.choose 60 11) < rank K 6 2 (Nat.choose 60 11) := by
  have hh : (50 : Cardinal) ≤ Cardinal.mk L := by
    rw [Cardinal.mk_fintype, hL]
    norm_num
  have he := gap_two K L hK hh
  exact Nat.lt_of_mul_lt_mul_left (he.1.trans_lt he.2)

/-- Both fields are explicit. There are no assumptions on ranks or field sizes. -/
theorem same_characteristic_example :
    rank (GaloisField 2 6) 6 2 (Nat.choose 60 11) <
    rank (ZMod 2) 6 2 (Nat.choose 60 11) := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  apply gap_two_sixtyfour _ _ (ZMod.card 2)
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  rfl

end MMField
