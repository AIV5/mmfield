module

public import MMField.Baseline
public import MMField.Separation

@[expose] public section

/-! Classification by a single sequence of column slopes. -/
namespace MMField
open Filter

universe u v
variable (K : Type u) (L : Type v) [Field K] [Field L]

/-- All positive pairs except (2,3) and (3,2) over infinite fields. -/
theorem infinite_profile [Infinite K] [Infinite L] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hex : p+q ≠ 5 ∨ p = 1 ∨ q = 1) :
    slope K p q = slope L p q := by
  by_cases h : p = 1
  · simp [h]
  by_cases h' : q = 1
  · simp [h']
  by_cases hs : 6 ≤ p+q
  · exact (slope_infinite K (by omega) (by omega) hs).trans
      (slope_infinite L (by omega) (by omega) hs).symm
  have ep : p = 2 := by omega
  have eq : q = 2 := by omega
  rw [ep,eq,slope_two,slope_two]

theorem finite_detect [Finite K]
    (he : ∀ᶠ p : ℕ in atTop, slope K p 2 = slope L p 2) : Nonempty (K ≃+* L) := by
  by_contra hn
  obtain ⟨p,hp,h⟩ := ((eventually_ge_atTop (4^(Nat.card K * (Nat.card K+1)))).and he).exists
  have hgap := slope_separation K L hp hn
  rw [h] at hgap
  rcases hgap with ha | ha <;> linarith

theorem classification_eventually :
    (∀ᶠ p : ℕ in atTop, slope K p 2 = slope L p 2) ↔
      Nonempty (K ≃+* L) ∨ (Infinite K ∧ Infinite L) := by
  constructor
  · intro h
    cases finite_or_infinite K with
    | inl hf => exact Or.inl (finite_detect K L h)
    | inr hi =>
      cases finite_or_infinite L with
      | inl hf =>
        obtain ⟨e⟩ := finite_detect L K (h.mono fun _ he => he.symm)
        exact Or.inl ⟨e.symm⟩
      | inr hj => exact Or.inr ⟨hi,hj⟩
  · rintro (he | hi)
    · obtain ⟨e⟩ := he
      exact Eventually.of_forall fun p => (slope_equiv e p 2).symm
    · obtain ⟨_,_⟩ := hi
      filter_upwards [eventually_ge_atTop 4] with p hp
      exact infinite_profile K L (by omega) (by decide) (by omega)

theorem classification :
    (∀ p : ℕ, 4 ≤ p → slope K p 2 = slope L p 2) ↔
      Nonempty (K ≃+* L) ∨ (Infinite K ∧ Infinite L) := by
  constructor
  · intro h
    exact (classification_eventually K L).mp ((eventually_ge_atTop 4).mono h)
  · rintro (he | hi) p hp
    · obtain ⟨e⟩ := he
      exact (slope_equiv e p 2).symm
    · obtain ⟨_,_⟩ := hi
      exact infinite_profile K L (by omega) (by decide) (by omega)

end MMField
