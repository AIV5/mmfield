module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
The monomial count in Section 2 of ExplicitBounds.md.

Monomials are exponent vectors. We count the full layers by induction, then
select a partial layer with a simultaneous bound on all products by variables.
Interpolation and the tensor-rank bound are separate steps.
-/

namespace MMField.PartialBlock

open Finset

/-- Select exactly u elements with smallest weight, breaking ties arbitrarily. -/
theorem smallest {α : Type*} (A : Finset α) (weight : α → ℕ) (u : ℕ) (hu : u ≤ #A) :
    ∃ U : Finset α, U ⊆ A ∧ #U = u ∧
      ∀ w ∈ A, w ∉ U → ∀ v ∈ U, weight v ≤ weight w := by
  classical
  induction u with
  | zero =>
    exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ u ih =>
    obtain ⟨V, hV, hcard, hmin⟩ := ih (by omega)
    have hne : (A \ V).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hV]
      omega
    obtain ⟨a, ha, hleast⟩ := exists_min_image (A \ V) weight hne
    obtain ⟨haA, haV⟩ := mem_sdiff.mp ha
    refine ⟨insert a V, insert_subset haA hV, ?_, ?_⟩
    · rw [card_insert_of_notMem haV, hcard]
    · intro w hw hn v hv
      have hwV : w ∉ V := fun h => hn (mem_insert_of_mem h)
      rcases mem_insert.mp hv with rfl | hv
      · exact hleast w (mem_sdiff.mpr ⟨hw, hwV⟩)
      · exact hmin w hw hwV v hv

variable {ι : Type*} [DecidableEq ι]

/-- Add one to the exponent of the variable i. -/
def mulX (i : ι) (w : ι → ℕ) : ι → ℕ :=
  fun j => w j + if j = i then 1 else 0

theorem mulX_injective (i : ι) : Function.Injective (mulX i) := by
  intro v w h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

variable [Fintype ι]

/-- Monomials obtained by multiplying each chosen monomial by each variable. -/
def shadow (U : Finset (ι → ℕ)) : Finset (ι → ℕ) :=
  U.biUnion fun w => univ.image fun i => mulX i w

/-- For any partial width we can choose U so that the number of missing
monomials in the next layer is at least the number missing in the first. -/
theorem partial_block (A B : Finset (ι → ℕ)) (last : ι)
    (layer : ∀ w ∈ A, ∀ i, mulX i w ∈ B) (u : ℕ) (hu : u ≤ #A) :
    ∃ U : Finset (ι → ℕ), U ⊆ A ∧ #U = u ∧ #(shadow U) + #A ≤ #B + u := by
  obtain ⟨U, hU, hcard, hmin⟩ := smallest A (fun w => w last) u hu
  have hB : shadow U ⊆ B := by
    intro z hz
    obtain ⟨w, hw, h⟩ := mem_biUnion.mp hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact layer w (hU hw) i
  have hmiss : #(A \ U) ≤ #(B \ shadow U) := by
    apply card_le_card_of_injOn (mulX last) _ (mulX_injective last).injOn
    intro w hw
    obtain ⟨hwA, hwU⟩ := mem_sdiff.mp hw
    refine mem_sdiff.mpr ⟨layer w hwA last, ?_⟩
    intro h
    obtain ⟨v, hv, h⟩ := mem_biUnion.mp h
    obtain ⟨i, _, he⟩ := mem_image.mp h
    by_cases hi : last = i
    · subst i
      exact hwU ((mulX_injective last he : v = w) ▸ hv)
    · have hL : v last = w last + 1 := by
        simpa [mulX, hi] using congrFun he last
      have hle : v last ≤ w last := hmin w hwA hwU v hv
      omega
  rw [card_sdiff_of_subset hU, card_sdiff_of_subset hB] at hmiss
  have hcardB := card_le_card hB
  exact ⟨U, hU, hcard, by omega⟩

/-- Pascal's identity gives the partial-block overhead for layers of
degree D and D+1 in h+1 variables, assuming their usual sizes. -/
theorem binomial_bound (A B : Finset (ι → ℕ)) (last : ι)
    (layer : ∀ w ∈ A, ∀ i, mulX i w ∈ B)
    (D h u : ℕ) (hh : 1 ≤ h)
    (sizeA : #A = (D+h).choose h) (sizeB : #B = (D+h+1).choose h)
    (hu : u ≤ (D+h).choose h) :
    ∃ U : Finset (ι → ℕ), U ⊆ A ∧ #U = u ∧
      #(shadow U) ≤ u + (D+h).choose (h-1) := by
  obtain ⟨U, hU, hcard, hs⟩ := partial_block A B last layer u (by omega)
  have hpascal : #B = (D+h).choose (h-1) + #A := by
    rw [sizeB, sizeA]
    cases h with
    | zero => omega
    | succ k => exact Nat.choose_succ_succ (D+k.succ) k
  exact ⟨U, hU, hcard, by omega⟩

/-- Total degree, obtained by adding the exponents in order. -/
def degree : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, w => w 0 + degree (fun j : Fin n => w j.succ)

theorem degree_mulX {n : ℕ} (i : Fin n) (w : Fin n → ℕ) :
    degree (mulX i w) = degree w + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => mulX 0 w j.succ) = fun j => w j.succ := by
        funext j
        simp [mulX]
      rw [degree, ht]
      conv_rhs => rw [degree]
      simp [mulX]
      omega
    | succ i =>
      have ht : (fun j : Fin n => mulX i.succ w j.succ) =
          mulX i (fun j => w j.succ) := by
        funext j
        simp [mulX]
      rw [degree, ht, ih]
      conv_rhs => rw [degree]
      simp [mulX, Nat.add_assoc, Ne.symm (Fin.succ_ne_zero i)]

theorem degree_zero {n : ℕ} (w : Fin n → ℕ) : degree w = 0 ↔ w = fun _ => 0 := by
  induction n with
  | zero => exact iff_of_true rfl (funext fun j => Fin.elim0 j)
  | succ n ih =>
    rw [degree, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h, ht⟩
      funext j
      cases j using Fin.cases with
      | zero => exact h
      | succ j => exact congrFun ht j
    · rintro rfl
      exact ⟨rfl, rfl⟩

def prepend {n : ℕ} (a : ℕ) (w : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) a w

theorem prepend_injective {n : ℕ} (a : ℕ) : Function.Injective (prepend (n := n) a) := by
  intro v w h
  funext j
  simpa [prepend] using congrFun h j.succ

theorem degree_prepend {n : ℕ} (a : ℕ) (w : Fin n → ℕ) :
    degree (prepend a w) = a + degree w := by
  simp [degree, prepend]

theorem prepend_tail {n : ℕ} (w : Fin (n+1) → ℕ) :
    prepend (w 0) (fun j : Fin n => w j.succ) = w :=
  Fin.cons_self_tail w

/-- Count a full layer by splitting according to whether the exponent
of the first variable is zero or positive. -/
theorem full_layer (h D : ℕ) :
    ∃ A : Finset (Fin (h+1) → ℕ), #A = (D+h).choose h ∧
      ∀ w, w ∈ A ↔ degree w = D := by
  induction h generalizing D with
  | zero =>
    refine ⟨{fun _ => D}, by simp, ?_⟩
    intro w
    rw [mem_singleton]
    change w = (fun _ => D) ↔ w 0 + 0 = D
    simp only [Nat.add_zero]
    constructor
    · rintro rfl
      rfl
    · intro heq
      funext j
      rw [show j = 0 from Fin.ext (by change j.val = 0; omega)]
      exact heq
  | succ h ih =>
    induction D with
    | zero =>
      refine ⟨{fun _ => 0}, by simp, ?_⟩
      intro w
      rw [mem_singleton, degree_zero]
    | succ D id =>
      obtain ⟨S, hS, hs⟩ := ih (D+1)
      obtain ⟨T, hT, ht⟩ := id
      let S' := S.image (prepend 0)
      let T' := T.image (mulX 0)
      have hd : Disjoint S' T' := by
        rw [disjoint_left]
        intro z hz hz'
        obtain ⟨v, _, rfl⟩ := mem_image.mp hz
        obtain ⟨w, _, he⟩ := mem_image.mp hz'
        have := congrFun he 0
        simp [mulX, prepend] at this
      refine ⟨S' ∪ T', ?_, ?_⟩
      · rw [card_union_of_disjoint hd]
        unfold S' T'
        rw [card_image_of_injective _ (prepend_injective 0),
            card_image_of_injective _ (mulX_injective 0), hS, hT]
        rw [show D+1+h = D+h.succ by omega, show D+1+h.succ = (D+h.succ).succ by omega]
        exact (Nat.choose_succ_succ (D+h.succ) h).symm
      · intro w
        rw [mem_union]
        constructor
        · rintro (hw | hw)
          · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
            rw [degree_prepend, (hs v).mp hv, Nat.zero_add]
          · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
            rw [degree_mulX, (ht v).mp hv]
        · intro hw
          let tail : Fin (h+1) → ℕ := fun j => w j.succ
          have hw' : w 0 + degree tail = D+1 := hw
          by_cases h0 : w 0 = 0
          · left
            exact mem_image.mpr ⟨tail, (hs tail).mpr (by omega), h0 ▸ prepend_tail w⟩
          · right
            refine mem_image.mpr ⟨prepend (w 0 - 1) tail, ?_, ?_⟩
            · rw [ht, degree_prepend]
              omega
            · funext j
              cases j using Fin.cases with
              | zero =>
                simp [mulX, prepend]
                omega
              | succ j => simp [mulX, prepend, tail]

/-- A partial layer with the explicit binomial overhead. -/
theorem monomial_count (h D u : ℕ) (hh : 1 ≤ h) (hu : u ≤ (D+h).choose h) :
    ∃ U : Finset (Fin (h+1) → ℕ), (∀ w ∈ U, degree w = D) ∧ #U = u ∧
      #(shadow U) ≤ u + (D+h).choose (h-1) := by
  obtain ⟨A, hA, ha⟩ := full_layer h D
  obtain ⟨B, hB, hb⟩ := full_layer h (D+1)
  have hl : ∀ w ∈ A, ∀ i, mulX i w ∈ B := by
    intro w hw i
    rw [hb, degree_mulX, (ha w).mp hw]
  rw [show D+1+h = D+h+1 by omega] at hB
  obtain ⟨U, hU, hc, hbound⟩ := binomial_bound A B 0 hl D h u hh hA hB hu
  exact ⟨U, fun w hw => (ha w).mp (hU hw), hc, hbound⟩

#print axioms partial_block
#print axioms full_layer
#print axioms monomial_count

end MMField.PartialBlock
