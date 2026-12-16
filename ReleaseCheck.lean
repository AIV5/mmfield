module

public import MMField

@[expose] public section

/-!
Extra checks for the reading notes. Run from the extracted project root with
  lake env lean -DwarningAsError=true ReleaseCheck.lean
The tests below use only the public import. AI-generated, without human review.
They verify consequences of MMField, not independent proofs of its estimates.
-/

noncomputable section
namespace MMFieldReview
open Filter
open scoped Topology
universe u v

/-- Coordinate equations of the *ordinary* matrix product, with six free indices. -/
def Brent (K : Type*) [Field K] (p q m r : ℕ) : Prop :=
  ∃ (a : Fin r → Fin p → Fin q → K)
    (b : Fin r → Fin q → Fin m → K)
    (c : Fin r → Fin p → Fin m → K),
    ∀ (i : Fin p) (j k : Fin q) (l : Fin m) (x : Fin p) (y : Fin m),
      ∑ t, a t i j * b t k l * c t x y = if i = x ∧ j = k ∧ l = y then 1 else 0

theorem brent_iff (K : Type*) [Field K] (p q m r : ℕ) :
    Brent K p q m r ↔ MMField.rank K p q m ≤ r := by
  rw [← MMField.hasFormula_iff, ← MMField.coefficients_iff]
  rfl

/-- Take the infimum in the natural numbers independently of the library's Nat.find. -/
def R (K : Type*) [Field K] (p q m : ℕ) := sInf {r : ℕ | Brent K p q m r}

theorem R_eq (K : Type*) [Field K] (p q m : ℕ) :
    R K p q m = MMField.rank K p q m := by
  have he : {r : ℕ | Brent K p q m r} = Set.Ici (MMField.rank K p q m) := by
    ext r
    exact brent_iff K p q m r
  rw [R, he, csInf_Ici]

theorem limit_inf (K : Type*) [Field K] (p q : ℕ) :
    Tendsto (fun m : ℕ => (R K p q m : ℝ) / m) atTop
      (𝓝 (sInf ((fun m : ℕ => (R K p q m : ℝ) / m) '' Set.Ici 1))) := by
  simp only [R_eq, ← MMField.slope_eq_sInf]
  exact MMField.tendsto_ratio K p q

/-- The gap is taken in the integers, and both dimensions precede the competing field. -/
theorem joint_gap (K : Type u) [Field K] [Finite K] (C : ℕ) :
    ∃ p m : ℕ, 0 < p ∧ 0 < m ∧
      ∀ (L : Type v) [Field L], ¬ Nonempty (K ≃+* L) →
        (C : ℤ) < |(R K p 2 m : ℤ) - (R L p 2 m : ℤ)| := by
  obtain ⟨p,m,hp,hm,h⟩ := MMField.separates.{u,v} K C
  refine ⟨p,m,hp,hm,?_⟩
  intro L hl hn
  rw [R_eq,R_eq]
  rcases h L hn with h1|h2
  · exact lt_of_lt_of_le (by omega) (le_abs_self _)
  · exact lt_of_lt_of_le (by omega) (neg_le_abs _)

/-- At infinite K there is no quotient with a zero denominator in this statement. -/
theorem infinite_sandwich (K : Type*) [Field K] [Infinite K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    let a := (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))
    let d := (R K p q m:ℝ)-(p+q:ℝ)*m
    a / (40*p*q:ℝ)^6 ≤ d ∧ d ≤ (min p q:ℕ)*((p*q-1:ℕ):ℝ)*a := by
  simpa only [R_eq, Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero, add_zero]
    using MMField.rank_sharp_bounds K hp hq hs hm

theorem finite_sandwich (K : Type*) [Field K] [Fintype K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    let a := (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))+(m:ℝ)/Fintype.card K
    let d := (R K p q m:ℝ)-(p+q:ℝ)*m
    a / (40*p*q:ℝ)^6 ≤ d ∧ d ≤ (min p q:ℕ)*((p*q-1:ℕ):ℝ)*a := by
  simpa only [R_eq, Nat.card_eq_fintype_card] using MMField.rank_sharp_bounds K hp hq hs hm

/-- Footnote in Section 3, at degree 48. 49 elements already suffice. -/
theorem gap_at_degree_48 (K : Type u) (L : Type v)
    [Field K] [Field L] [Fintype K] (hk : Fintype.card K = 2)
    (hl : (49 : Cardinal) ≤ Cardinal.mk L) :
    let w := Nat.choose 59 11
    49 * R L 6 2 w ≤ 414 * w ∧ 414 * w < 49 * R K 6 2 w := by
  dsimp only
  rw [R_eq,R_eq]
  have up := MMField.layer_ratio L (p:=6) (q:=2) (h:=11) (D:=48)
    (by decide) (by exact_mod_cast hl)
  have hw : 0 < Nat.choose 59 11 := Nat.choose_pos (by decide)
  refine ⟨?_,?_⟩
  · rw [Nat.mul_comm 49]
    exact up
  obtain ⟨a,ha,hs⟩ := MMField.rank_power_lower K (p:=6) (by decide) hw
  rw [hk] at hs
  rw [ha]
  by_contra! h
  have h1 : 49*a ≤ 120*(Nat.choose 59 11) := by omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 := Nat.pow_pos (n:=2) hw
  nlinarith only [h2,h3,hs]

/-- Concrete numerical separation of two specified fields in characteristic two. -/
theorem numerical_gap :
    R (GaloisField 2 6) 6 2 279871768995 ≤ 2364630864570 ∧
    2364773641418 ≤ R (ZMod 2) 6 2 279871768995 ∧
    R (GaloisField 2 6) 6 2 279871768995 + 142776848 ≤ R (ZMod 2) 6 2 279871768995 := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  have hc : Fintype.card (GaloisField 2 6) = 64 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
    rfl
  have hl : (49 : Cardinal) ≤ Cardinal.mk (GaloisField 2 6) := by
    rw [Cardinal.mk_fintype, hc]
    norm_num
  have hw : Nat.choose 59 11 = 279871768995 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 59)]
    decide +kernel
  have hu := (gap_at_degree_48 _ _ (ZMod.card 2) hl).1
  rw [hw] at hu
  obtain ⟨a, ha, hs⟩ :=
    MMField.rank_power_lower (ZMod 2) (p := 6) (m := 279871768995) (by decide) (by decide)
  rw [ZMod.card] at hs
  have lb : 685543027448 ≤ a := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show a ≤ 685543027447 by omega) 2
    exact (by decide : ¬ 6 * 279871768995 ^ 2 ≤ 685543027447 ^ 2) (hs.trans hh)
  rw [R_eq (ZMod 2)]
  omega


#print axioms MMFieldReview.brent_iff
#print axioms MMFieldReview.R_eq
#print axioms MMFieldReview.limit_inf
#print axioms MMFieldReview.joint_gap
#print axioms MMFieldReview.infinite_sandwich
#print axioms MMFieldReview.finite_sandwich
#print axioms MMFieldReview.gap_at_degree_48
#print axioms MMFieldReview.numerical_gap
end MMFieldReview
