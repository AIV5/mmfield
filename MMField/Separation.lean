module

public import MMField.Uniform
public import MMField.Comparison

@[expose] public section

/-!
Field separation. The threshold is chosen using only the cardinality of
the reference field. The competing field may live in a different universe.
-/

namespace MMField
open Filter

universe u v
variable (K : Type u) (L : Type v) [Field K] [Field L]

/-- The order on fields used for comparison, with infinite fields larger
than all finite ones. The first field is always finite in applications. -/
def Larger (K : Type u) (L : Type v) : Prop :=
  Nat.card L = 0 ∨ Nat.card K < Nat.card L

theorem finite_order [Finite K] : 2 ≤ Nat.card K := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem signed_gap [Finite K] (hL : Larger K L) {p m : ℕ}
    (hp : 4^(Nat.card K * (Nat.card K+1)) ≤ p) (hm : 16^p ≤ m) :
    rank L p 2 m + 9*m ≤ rank K p 2 m := by
  have hp0 : 0 < p := (Nat.pow_pos (by decide : 0 < (4:ℕ))).trans_le hp
  have hm0 : 0 < m := (Nat.pow_pos (by decide : 0 < (16:ℕ))).trans_le hm
  let _ := Fintype.ofFinite K
  have hlo : PowerLower (Nat.card K) p m (rank K p 2 m) := by
    rw [Nat.card_eq_fintype_card]
    exact rank_power_lower K hp0 hm0
  exact gap_of_bounds (finite_order K) hp hm0 hlo (rank_scale_upper L hL hp0 hm)

/-- In particular, the sign persists after taking limits. -/
theorem signed_slope_gap [Finite K] (hL : Larger K L) {p : ℕ}
    (hp : 4^(Nat.card K * (Nat.card K+1)) ≤ p) :
    slope L p 2 + 9 ≤ slope K p 2 := by
  have he : ∀ᶠ m : ℕ in atTop, rank L p 2 m + 9*m ≤ rank K p 2 m :=
    (eventually_ge_atTop (16^p)).mono fun _ hm => signed_gap K L hL hp hm
  simpa using slope_gap he

theorem compare_fields [Finite K] (hne : ¬ Nonempty (K ≃+* L)) :
    Larger K L ∨ (Finite L ∧ Nat.card L < Nat.card K) := by
  cases finite_or_infinite L with
  | inr h => exact Or.inl (Or.inl Nat.card_eq_zero_of_infinite)
  | inl h =>
    let _ := Fintype.ofFinite K
    let _ := Fintype.ofFinite L
    rcases lt_trichotomy (Nat.card K) (Nat.card L) with hl | he | hg
    · exact Or.inl (Or.inr hl)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
      exact False.elim (hne ⟨FiniteField.ringEquivOfCardEq he⟩)
    · exact Or.inr ⟨h,hg⟩

theorem size_threshold {s t : ℕ} (h : s ≤ t) :
    4^(s*(s+1)) ≤ 4^(t*(t+1)) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul h (by omega))

theorem rank_gap [Finite K] {p m : ℕ}
    (hp : 4^(Nat.card K * (Nat.card K+1)) ≤ p) (hm : 16^p ≤ m)
    (hne : ¬ Nonempty (K ≃+* L)) :
    rank L p 2 m + 9*m ≤ rank K p 2 m ∨ rank K p 2 m + 9*m ≤ rank L p 2 m := by
  rcases compare_fields K L hne with hl | ⟨_,hg⟩
  · exact Or.inl (signed_gap K L hl hp hm)
  · exact Or.inr (signed_gap L K (Or.inr hg) ((size_threshold hg.le).trans hp) hm)

theorem slope_separation [Finite K] {p : ℕ}
    (hp : 4^(Nat.card K * (Nat.card K+1)) ≤ p) (hne : ¬ Nonempty (K ≃+* L)) :
    slope L p 2 + 9 ≤ slope K p 2 ∨ slope K p 2 + 9 ≤ slope L p 2 := by
  rcases compare_fields K L hne with hl | ⟨_,hg⟩
  · exact Or.inl (signed_slope_gap K L hl hp)
  · exact Or.inr (signed_slope_gap L K (Or.inr hg) ((size_threshold hg.le).trans hp))

/-- The dimensions are fixed before the choice of the competing field. -/
theorem separates [Finite K] (C : ℕ) :
    ∃ p m : ℕ, 0 < p ∧ 0 < m ∧
      ∀ (L : Type v) [Field L], ¬ Nonempty (K ≃+* L) →
        rank L p 2 m + C < rank K p 2 m ∨ rank K p 2 m + C < rank L p 2 m := by
  let p := 4^(Nat.card K * (Nat.card K+1))
  let m := 16^p+C+1
  have hp : 0 < p := Nat.pow_pos (by decide : 0 < (4:ℕ))
  have hm : 16^p ≤ m := by unfold m; omega
  have hc : C < m := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  refine ⟨p,m,hp,by omega,?_⟩
  intro L _ hne
  have he := rank_gap K L (p:=p) le_rfl hm hne
  omega

end MMField
