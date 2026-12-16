module

-- Import private declarations too. Hidden helpers are part of the proof audit.
import all GapArithmetic
import all PartialBlock
import all MMField.AllSlots
import all MMField.Baseline
import all MMField.Basic
import all MMField.BestExponent
import all MMField.BlockEstimates
import all MMField.BlockPower
import all MMField.Blocks
import all MMField.Boxes
import all MMField.ChangingFields
import all MMField.Chart
import all MMField.ChartJets
import all MMField.Classification
import all MMField.Codimension
import all MMField.Coefficients
import all MMField.Comparison
import all MMField.Core
import all MMField.Defect
import all MMField.DefectBounds
import all MMField.Deletion
import all MMField.Descent
import all MMField.DescentBlock
import all MMField.Detector
import all MMField.Diagonal
import all MMField.Directions
import all MMField.DoubleRoots
import all MMField.Example
import all MMField.Expansion
import all MMField.FieldLimit
import all MMField.FiniteRemainder
import all MMField.FixedGap
import all MMField.Four
import all MMField.FourCenter
import all MMField.FourCorrection
import all MMField.FourPower
import all MMField.Frobenius
import all MMField.FrobeniusReturn
import all MMField.FullDecoder
import all MMField.Generic
import all MMField.Grid
import all MMField.Growth
import all MMField.Interpolation
import all MMField.JetAction
import all MMField.JetExpansion
import all MMField.JetGrowth
import all MMField.JetTest
import all MMField.LargeKernel
import all MMField.LayerGrowth
import all MMField.Layers
import all MMField.Leibniz
import all MMField.LongSide
import all MMField.MakeChart
import all MMField.MinorBound
import all MMField.MinorChange
import all MMField.MinorMotion
import all MMField.MinorObservations
import all MMField.MinorSupport
import all MMField.MinorTrack
import all MMField.Narrow
import all MMField.NarrowFill
import all MMField.NarrowJets
import all MMField.NarrowPower
import all MMField.Normalize
import all MMField.OperatorGrowth
import all MMField.Orbit
import all MMField.PairLift
import all MMField.Pencil
import all MMField.PencilCancel
import all MMField.PencilCoefficients
import all MMField.PencilCommute
import all MMField.PencilFrame
import all MMField.PencilGrowth
import all MMField.PencilPeel
import all MMField.PencilShift
import all MMField.PencilTable
import all MMField.PositiveSlots
import all MMField.Power
import all MMField.PowerBudget
import all MMField.PowerLimit
import all MMField.Quotient
import all MMField.RankPencil
import all MMField.RationalJet
import all MMField.Recovery
import all MMField.RemainderUpper
import all MMField.Resampling
import all MMField.Separation
import all MMField.SharpPower
import all MMField.SingleDirection
import all MMField.Slope
import all MMField.Specialization
import all MMField.SpecializeRank
import all MMField.SquareBudget
import all MMField.SquareChart
import all MMField.SquareFull
import all MMField.SquarePair
import all MMField.SquarePositive
import all MMField.SquareStart
import all MMField.Statements
import all MMField.Strict
import all MMField.ThreeRelations
import all MMField.Truncated
import all MMField.TwoLayers
import all MMField.TwoRows
import all MMField.Uniform
import all MMField.UniformExcess
import all MMField.Upper
import all MMField.Vanishing
import all MMField
import all Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open MMField Filter
open scoped Topology

-- Public contracts in terms of actual matrices, ranks and fields.
example (K : Type*) [Field K] (p q m r : ℕ) :
    (∃ (a : Fin r → (Matrix (Fin p) (Fin q) K →ₗ[K] K))
      (b : Fin r → (Matrix (Fin q) (Fin m) K →ₗ[K] K))
      (W : Fin r → Matrix (Fin p) (Fin m) K),
      ∀ A B, A * B = ∑ i, (a i A * b i B) • W i) ↔ rank K p q m ≤ r :=
  hasFormula_iff

example (K : Type*) [Field K] (p q : ℕ) :
    Tendsto (fun m : ℕ => (rank K p q m : ℝ) / m) atTop (𝓝 (slope K p q)) ∧
    slope K p q = sInf ((fun m : ℕ => (rank K p q m : ℝ) / m) '' Set.Ici 1) :=
  ⟨tendsto_ratio K p q, slope_eq_sInf K p q⟩

example (K : Type*) [Field K] [Fintype K] {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    ∃ a : ℕ, rank K p 2 m = p*m + a ∧ p*m^(Fintype.card K) ≤ a^(Fintype.card K) :=
  rank_power_lower K hp hm

example (K : Type*) [Field K] {p q h D : ℕ} (hpq : p*q = h+1) (hh : 1 ≤ h)
    (hK : ((D+1 : ℕ) : Cardinal) ≤ Cardinal.mk K) (m : ℕ) :
    rank K p q m ≤ (p+q)*m +
      ((m+(D+h).choose h-1)/(D+h).choose h) * (q*(D+h).choose (h-1)) :=
  rank_interpolation K hpq hh hK m

example (K : Type*) [Field K] [Infinite K] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    slope K p q ≤ (p:ℝ) + q := slope_le_infinite K hp hq

example (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L]
    (hK : Fintype.card K = 2) (hL : Fintype.card L = 64) :
    rank L 6 2 (Nat.choose 60 11) < rank K 6 2 (Nat.choose 60 11) :=
  gap_two_sixtyfour K L hK hL

example : rank (GaloisField 2 6) 6 2 (Nat.choose 60 11) <
    rank (ZMod 2) 6 2 (Nat.choose 60 11) := same_characteristic_example

example : slope (GaloisField 2 6) 6 2 + (9:ℝ)/1000 ≤ slope (ZMod 2) 6 2 :=
  same_characteristic_slope

#print axioms MMField.same_characteristic_example
#print axioms MMField.same_characteristic_slope
#print axioms MMField.rank_interpolation
#print axioms MMField.gap_large_fields
universe u v
example (K : Type u) [Field K] [Finite K] (C : ℕ) :
    ∃ p m : ℕ, 0 < p ∧ 0 < m ∧
      ∀ (L : Type v) [Field L], ¬ Nonempty (K ≃+* L) →
        rank L p 2 m + C < rank K p 2 m ∨ rank K p 2 m + C < rank L p 2 m :=
  separates K C

example (K : Type u) (L : Type v) [Field K] [Field L] [Finite K] {p m : ℕ}
    (hp : 4^(Nat.card K * (Nat.card K+1)) ≤ p) (hm : 16^p ≤ m)
    (hne : ¬ Nonempty (K ≃+* L)) :
    rank L p 2 m + 9*m ≤ rank K p 2 m ∨ rank K p 2 m + 9*m ≤ rank L p 2 m :=
  rank_gap K L hp hm hne

#print axioms MMField.separates
#print axioms MMField.slope_separation
example (K : Type u) [Field K] {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    (p+q)*m ≤ rank K p q m := rank_baseline K hp hq hs m

example (K : Type u) [Field K] [Infinite K] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    slope K p q = (p:ℝ) + q := slope_infinite K hp hq hs

example (K : Type u) [Field K] (m : ℕ) :
    rank K 2 2 m = (7*m+1)/2 := rank_two K m

example (K : Type u) (L : Type v) [Field K] [Field L] :
    (∀ p : ℕ, 4 ≤ p → slope K p 2 = slope L p 2) ↔
      Nonempty (K ≃+* L) ∨ (Infinite K ∧ Infinite L) := classification K L

example (K : Type u) [Field K] :
    Tendsto (fun p : ℕ => Real.log (slope K p 2 - p) / Real.log p)
      atTop (𝓝 (1 / (Nat.card K : ℝ))) := recover_from_slope K

#print axioms MMField.rank_baseline
#print axioms MMField.rank_two
#print axioms MMField.slope_infinite
#print axioms MMField.classification
#print axioms MMField.recover_from_rank
#print axioms MMField.recover_from_slope
example (K : Type u) [Field K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m) :
    (rank K p q m : ℝ) - (p+q : ℝ)*m ≤
    q * ((p*q-1:ℕ):ℝ) *
      ((m:ℝ) ^ ((1:ℝ) - 1 / ((p*q-1:ℕ):ℝ)) + (m:ℝ)/(Nat.card K:ℝ)) :=
  rank_remainder_upper K hp hq hs hm

#print axioms MMField.rank_remainder_upper

example (K : Type u) [Field K] {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (p:ℝ) ^ (1 / (Nat.card K : ℝ)) ≤ (rank K p 2 m : ℝ) / m - p :=
  rank_uniform_lower K hp hm

example (K : Type u) [Field K] {p m : ℕ} (hp : 0 < p) (hm : 16^p ≤ m) :
    (rank K p 2 m : ℝ) / m - p ≤ 3 * (p:ℝ) ^ (1 / (Nat.card K : ℝ)) + 7 :=
  rank_uniform_upper K hp hm

example (K : Type u) (L : Type v) [Field K] [Field L] [IsAlgClosed K]
    (f : K →+* L) (p q m : ℕ) : rank L p q m = rank K p q m :=
  rank_closed f p q m

#print axioms MMField.HasFormula.specialize
#print axioms MMField.rank_closed
#print axioms MMField.rank_sandwich
#print axioms MMField.rank_uniform_lower
#print axioms MMField.rank_uniform_upper

example (K : Type u) (L : Type v) [Field K] [Field L] [Infinite K] [Infinite L]
    (hc : ringChar K = ringChar L) (p q : ℕ) :
    slope K p q = slope L p q := slope_same_char K L hc p q

example (K : Type u) (L : Type v) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (hc : ringChar K = ringChar L) (p q m : ℕ) :
    rank K p q m = rank L p q m := rank_closed_same_char K L hc p q m

example (K : Type u) (L : Type v) [Field K] [Field L] [Finite K] [Infinite L]
    (hc : ringChar K = ringChar L) {p q : ℕ} (hp : 0 < p)
    (hs : 4*(p+q)^4*(q+1) ≤ Nat.card K) :
    slope L p q ≤ slope K p q ∧
    slope K p q ≤ slope L p q * (1 + 4*((p:ℝ)+q)^4*(q+1)/Nat.card K) :=
  slope_finite_comparison K L hc hp hs

example (b : ℕ) [Fact b.Prime] :
    Tendsto (fun a : ℕ => slope (GaloisField b a) 3 2) atTop
      (𝓝 (slope (AlgebraicClosure (ZMod b)) 3 2)) :=
  tendsto_slope_galois b (by decide) 2

example (K : Type u) [Field K] {p : ℕ} (hp : 0 < p) (q k m : ℕ) :
    rank K p q m + k*m ≤ rank K p (q+k) m := rank_delete K hp q k m

example (K : Type u) [Field K] {p q k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hq : 2*k ≤ q) (m : ℕ) :
    ((p:ℝ) + (q-2*k:ℕ) + k * ((p:ℝ)/k) ^ (1 / (Nat.card K : ℝ))) * m ≤
      rank K p q m := rank_block_lower K hp hk hq m

example (K : Type u) [Field K] [Finite K] {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) :
    ∃ w : ℕ, 0 < w ∧ w ≤ Nat.card K ^ (p*q) ∧
      (rank K p q w : ℝ) ≤
        (p+q*(2*((p:ℝ)/q) ^ (1 / (Nat.card K : ℝ))+1))*w :=
  rank_block_witness K hq hp

example (K : Type u) [Field K] [Finite K] {p : ℕ} (hp : 4 ≤ p) (m : ℕ) :
    2*m ≤ (27*Nat.card K - 8) * (rank K p 2 m - (p+2)*m) :=
  rank_finite_two K hp m

example (K : Type u) [Field K] [Finite K] {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (m : ℕ) :
    3*m ≤ (16*Nat.card K - 7) * (rank K p q m - (p+q)*m) :=
  rank_finite_many K hp hq m

example (K : Type u) [Field K] [Finite K] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    2 / (27*(Nat.card K:ℝ)) ≤ slope K p q - ((p:ℝ)+q) ∧
    slope K p q - ((p:ℝ)+q) ≤ q * ((p*q-1:ℕ):ℝ) / Nat.card K :=
  slope_finite_excess K hp hq hs

example (K : Type u) [Field K] [Finite K] {p q m : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q)
    (hm : (54*Nat.card K*q*(p*q-1))^(p*q-1) ≤ m)
    (L : Type v) [Field L]
    (hL : Nat.card L = 0 ∨ 54*Nat.card K*q*(p*q-1) ≤ Nat.card L) :
    27*Nat.card K * rank L p q m + m ≤ 27*Nat.card K * rank K p q m :=
  rank_fixed_gap K hp hq hs hm L hL

example (K : Type u) [Field K] [Finite K] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L : Type v) [Field L],
      Nat.card L = 0 ∨ 54*Nat.card K*q*(p*q-1) ≤ Nat.card L →
      rank L p q m + C < rank K p q m :=
  fixed_pair_uniform K hp hq hs C

#print axioms MMField.HasFormula.descend_block
#print axioms MMField.slope_same_char
#print axioms MMField.rank_closed_same_char
#print axioms MMField.slope_finite_comparison
#print axioms MMField.tendsto_slope_galois
#print axioms MMField.rank_delete
#print axioms MMField.rank_block_lower
#print axioms MMField.rank_block_upper
#print axioms MMField.rank_finite_two
#print axioms MMField.rank_finite_many
#print axioms MMField.slope_finite_excess
#print axioms MMField.fixed_pair_uniform

example (K : Type u) [Field K] {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) :
    (p+q)*m < rank K p q m := rank_strict_baseline K hp hq hs hm

example (K : Type u) [Field K] [Infinite K] {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) :
    slope K p q < (rank K p q m : ℝ) / m := slope_not_attained K hp hq hs hm

#print axioms MMField.rank_strict_baseline
#print axioms MMField.slope_not_attained

example (K : Type u) [Field K] {p q m n : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hsize : rank K p q m < (n+1)^(p*q-1)) :
    m ≤ 65*(p*q)^6*n*(rank K p q m-(p+q)*m) :=
  rank_power_bound K hp hq m n hsize

example (K : Type u) [Field K] {p q m : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hm : 0 < m) :
    ((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))+(m:ℝ)/Nat.card K) / (144*((p:ℝ)*q)^6)
      ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m ∧
    (rank K p q m:ℝ)-(p+q:ℝ)*m ≤
      (min p q:ℕ)*((p*q-1:ℕ):ℝ)*((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))+(m:ℝ)/Nat.card K) :=
  rank_remainder_bounds K hp hq hm

open Asymptotics in
example (K : Type u) [Field K] [Infinite K] {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))) :=
  rank_remainder_infinite K hp hq

open Asymptotics in
example (K : Type u) [Field K] [Infinite K] :
    (fun m : ℕ => (rank K 3 3 m:ℝ)-6*m) =Θ[atTop] (fun m : ℕ => (m:ℝ)^((7:ℝ)/8)) := by
  have he := rank_remainder_infinite K (by decide : 3 ≤ 3) (by decide : 3 ≤ 3)
  norm_num at he ⊢
  exact he

example (K : Type u) [Field K] {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Tendsto (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) atTop atTop :=
  tendsto_excess K hp hq

#print axioms MMField.Jets.growth_of_maps
#print axioms MMField.HasFormula.square_budget
#print axioms MMField.rank_power_bound
#print axioms MMField.rank_remainder_bounds
#print axioms MMField.rank_remainder_theta
#print axioms MMField.rank_remainder_infinite
#print axioms MMField.tendsto_excess

example (K : Type u) [Field K] [Finite K] {p q : ℕ} (hp : 5 ≤ p) (hq : 2 ≤ q) (m : ℕ) :
    (p-3)*m ≤ (p-1)*Nat.card K*(rank K p q m-(p+q)*m) :=
  rank_finite_long K hp hq m

example (K : Type u) [Field K] [Finite K] {p q : ℕ} (hp : 5 ≤ p) (hq : 2 ≤ q) :
    (p:ℝ)+q+((p:ℝ)-3)/(((p:ℝ)-1)*Nat.card K) ≤ slope K p q :=
  slope_finite_long K hp hq

example (m : ℕ) : 29*m ≤ 4*rank (ZMod 2) 5 2 m := by
  have he := rank_finite_long (ZMod 2) (by decide : 5 ≤ 5) (by decide : 2 ≤ 2) m
  rw [Nat.card_eq_fintype_card,ZMod.card] at he
  have hh := rank_baseline (ZMod 2) (by decide : 2 ≤ 5) (by decide : 2 ≤ 2) (by decide) m
  omega

#print axioms MMField.Core.single_direction
#print axioms MMField.rank_finite_long
#print axioms MMField.slope_finite_long

example (K : Type u) [Field K] {p m : ℕ} (hp : 5 ≤ p) (hm : 0 < m) :
    (m:ℝ)^((1:ℝ)-1/((p-1:ℕ):ℝ)) / (32*((p:ℝ)-1)^5) ≤
      (rank K p 2 m:ℝ)-(p+2:ℝ)*m :=
  rank_narrow_power K hp hm

example (K : Type u) [Field K] {p : ℕ} (hp : 5 ≤ p) :
    Tendsto (fun m : ℕ => (rank K p 2 m:ℝ)-(p+2:ℝ)*m) atTop atTop :=
  tendsto_narrow_excess K hp

example (K : Type u) [Field K] {m : ℕ} (hm : 0 < m) :
    (m:ℝ)^((3:ℝ)/4) / 32768 ≤ (rank K 5 2 m:ℝ)-7*m := by
  have he := rank_narrow_power K (by decide : 5 ≤ 5) hm
  norm_num at he ⊢
  exact he

#print axioms MMField.Narrow.budget
#print axioms MMField.rank_narrow_power
#print axioms MMField.tendsto_narrow_excess

example (K : Type u) [Field K] {m : ℕ} (hm : 0 < m) :
    (m:ℝ)^((2:ℝ)/3) / 2000000 ≤ (rank K 4 2 m:ℝ)-6*m :=
  rank_four_power K hm

example (K : Type u) [Field K] {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) :
    (m:ℝ)^((2:ℝ)/3) / 2000000 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m :=
  rank_uniform_excess K hp hq hs hm

example (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L : Type v) [Field L] (p q : ℕ),
      2 ≤ p → 2 ≤ q → 6 ≤ p+q → (p+q)*m+C < rank L p q m :=
  uniform_excess C

#print axioms MMField.Core.triple_lift
#print axioms MMField.Four.budget
#print axioms MMField.rank_four_power
#print axioms MMField.rank_uniform_excess
#print axioms MMField.tendsto_excess_all
#print axioms MMField.uniform_excess

-- Full power estimates, independent of auxiliary charts and rank bounds.
example (K : Type u) [Field K] {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) :
    ((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))+(m:ℝ)/Nat.card K) / (40*p*q:ℝ)^6
      ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m ∧
    (rank K p q m:ℝ)-(p+q:ℝ)*m ≤
      (min p q:ℕ)*((p*q-1:ℕ):ℝ)*((m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))+(m:ℝ)/Nat.card K) :=
  rank_sharp_bounds K hp hq hs hm

open Asymptotics in
example (K : Type u) [Field K] [Infinite K] {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) :
    (fun m : ℕ => (rank K p q m:ℝ)-(p+q:ℝ)*m) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^((1:ℝ)-1/((p*q-1:ℕ):ℝ))) :=
  rank_sharp_infinite K hp hq hs

open Asymptotics in
example (K : Type u) [Field K] [Infinite K] :
    (fun m : ℕ => (rank K 4 2 m:ℝ)-6*m) =Θ[atTop] (fun m : ℕ => (m:ℝ)^((6:ℝ)/7)) := by
  have he := rank_sharp_infinite K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide)
  norm_num at he ⊢
  exact he

open Asymptotics in
example (K : Type u) [Field K] [Infinite K] :
    (fun m : ℕ => (rank K 5 2 m:ℝ)-7*m) =Θ[atTop] (fun m : ℕ => (m:ℝ)^((8:ℝ)/9)) := by
  have he := rank_sharp_infinite K (by decide : 2 ≤ 5) (by decide : 2 ≤ 2) (by decide)
  norm_num at he ⊢
  exact he

example (K : Type u) [Field K] {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : 6 ≤ p+q) (hm : 0 < m) :
    (m:ℝ)^((6:ℝ)/7) / 1000000000000000 ≤ (rank K p q m:ℝ)-(p+q:ℝ)*m :=
  rank_uniform_sharp K hp hq hs hm

example (a : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ (L : Type v) [Field L] (p q : ℕ),
      2 ≤ p → 2 ≤ q → 6 ≤ p+q → c*(m:ℝ)^a ≤ (rank L p q m:ℝ)-(p+q:ℝ)*m) ↔
      a ≤ 6/7 := uniform_exponent_iff a

example (K : ℕ → Type u) [∀ m, Field (K m)] [∀ m, Finite (K m)] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) {a : ℝ}
    (ha : Tendsto (fun m : ℕ => Real.log (Nat.card (K m))/Real.log m) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => Real.log ((rank (K m) p q m:ℝ)-(p+q:ℝ)*m)/Real.log m)
      atTop (𝓝 (max ((1:ℝ)-1/((p*q-1:ℕ):ℝ)) (1-a))) :=
  log_excess_finite K hp hq hs ha

#print axioms MMField.Pencil.peel
#print axioms MMField.Pencil.budget
#print axioms MMField.Pencil.common_bound
#print axioms MMField.rank_full_four
#print axioms MMField.rank_full_many
#print axioms MMField.rank_sharp_bounds
#print axioms MMField.rank_sharp_infinite
#print axioms MMField.rank_uniform_sharp
#print axioms MMField.uniform_exponent_iff
#print axioms MMField.log_excess_finite
#print axioms MMField.log_excess_infinite

open Lean in
run_cmd
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let required := #[``MMField.rank, ``MMField.hasFormula_iff, ``MMField.rank_subadditive,
    ``MMField.rank_lower, ``MMField.rank_baseChange, ``MMField.rank_swap_first,
    ``MMField.tendsto_ratio, ``MMField.slope_eq_sInf, ``MMField.slope_outer,
    ``MMField.Growth.petridis, ``MMField.rank_power_lower, ``MMField.slope_power_lower,
    ``MMField.PartialBlock.monomial_count, ``MMField.samples, ``MMField.interpolation_algorithm,
    ``MMField.rank_full_layer, ``MMField.rank_interpolation, ``MMField.slope_le_infinite,
    ``MMField.slope_le_finite, ``MMField.gap_two, ``MMField.gap_two_sixtyfour,
    ``MMField.same_characteristic_example, ``MMField.same_characteristic_slope,
    ``MMField.gap_large_fields, ``MMField.separates_of_bounds, ``MMField.Cut.rank_two_layers,
    ``MMField.rank_uniform_finite, ``MMField.rank_scale_upper, ``MMField.signed_gap,
    ``MMField.rank_gap, ``MMField.slope_separation, ``MMField.separates,
    ``MMField.rank_baseline, ``MMField.rank_two, ``MMField.slope_two, ``MMField.slope_infinite,
    ``MMField.infinite_profile, ``MMField.classification, ``MMField.classification_eventually,
    ``MMField.recover_from_rank, ``MMField.recover_from_slope, ``MMField.rank_remainder_upper,
    ``MMField.rank_basic, ``MMField.rank_sandwich, ``MMField.rank_uniform_lower,
    ``MMField.rank_uniform_upper, ``MMField.HasFormula.specialize, ``MMField.rank_closed,
    ``MMField.slope_closed,
    ``MMField.Descent.transform, ``MMField.Descent.separates,
    ``MMField.Descent.product_mem, ``MMField.Descent.resample,
    ``MMField.Descent.combine, ``MMField.HasFormula.descend_block,
    ``MMField.HasFormula.descend_slope, ``MMField.slope_descent,
    ``MMField.slope_infinite_extension, ``MMField.rank_closed_same_char,
    ``MMField.slope_closed_same_char, ``MMField.slope_same_char,
    ``MMField.slope_finite_comparison, ``MMField.tendsto_slope_fields,
    ``MMField.tendsto_slope_galois, ``MMField.rank_delete,
    ``MMField.rank_delete_left, ``MMField.rank_block_power,
    ``MMField.rank_block_lower, ``MMField.slope_block_lower,
    ``MMField.rank_block_witness, ``MMField.rank_block_upper,
    ``MMField.slope_block_upper, ``MMField.Core.movement,
    ``MMField.Core.three_bounds, ``MMField.Core.two_bounds,
    ``MMField.Normal.orbit, ``MMField.HasFormula.detects,
    ``MMField.finite_four_two, ``MMField.finite_three_three,
    ``MMField.excess_mono, ``MMField.rank_finite_two,
    ``MMField.rank_finite_many, ``MMField.slope_finite_two,
    ``MMField.slope_finite_many, ``MMField.slope_finite_strict,
    ``MMField.fixed_pair_gap, ``MMField.finite_linear,
    ``MMField.rank_fixed_gap, ``MMField.fixed_pair_uniform,
    ``MMField.slope_finite_excess, ``MMField.Directions.stable,
    ``MMField.Directions.twins, ``MMField.Directions.obstruction,
    ``MMField.rank_strict_baseline, ``MMField.slope_not_attained,
    ``MMField.Operators.petridis, ``MMField.Jets.smaller_root, ``MMField.Jets.box_relation,
    ``MMField.Jets.test_mem, ``MMField.Jets.expansion, ``MMField.Jets.growth_of_maps,
    ``MMField.Core.three_small, ``MMField.Chart.positive, ``MMField.Chart.error_zero,
    ``MMField.HasFormula.power_budget, ``MMField.rank_power_budget,
    ``MMField.Core.gaps, ``MMField.Chart.stable_ready, ``MMField.Chart.square_complete,
    ``MMField.HasFormula.square_budget, ``MMField.rank_power_bound,
    ``MMField.rank_remainder_lower, ``MMField.rank_remainder_bounds,
    ``MMField.rank_remainder_theta, ``MMField.rank_remainder_infinite,
    ``MMField.tendsto_excess,
    ``MMField.Core.pivot_count, ``MMField.Core.single_direction,
    ``MMField.Normal.single_orbit, ``MMField.Normal.single_return,
    ``MMField.rank_finite_long, ``MMField.slope_finite_long,
    ``MMField.Scheme.normalize_all, ``MMField.diagonal_retraction,
    ``MMField.Normal.one_near, ``MMField.Scheme.narrow, ``MMField.Narrow.diff_eq,
    ``MMField.Narrow.P_center, ``MMField.Narrow.P_action, ``MMField.Narrow.budget,
    ``MMField.PowerBound.extract, ``MMField.rank_narrow_budget,
    ``MMField.rank_narrow_power, ``MMField.tendsto_narrow_excess,
    ``MMField.Core.uncross, ``MMField.Core.pair_gap, ``MMField.Core.triple_lift,
    ``MMField.Scheme.four, ``MMField.Four.good_large, ``MMField.Four.choose_corrector,
    ``MMField.Four.error_cross, ``MMField.Four.exact_large, ``MMField.Four.P_center,
    ``MMField.Four.P_action, ``MMField.Four.budget, ``MMField.rank_four_budget,
    ``MMField.rank_four_power, ``MMField.tendsto_four_excess, ``MMField.rank_uniform_excess,
    ``MMField.tendsto_excess_all, ``MMField.uniform_excess,
    ``MMField.Scheme.pencil, ``MMField.Pencil.small_many, ``MMField.Pencil.shift,
    ``MMField.Pencil.shift_separates, ``MMField.Jets.Spec.rank, ``MMField.OnLarge.specialize,
    ``MMField.Pencil.peel, ``MMField.Pencil.chain, ``MMField.Pencil.Frame.actionZ,
    ``MMField.Pencil.Frame.comm_zero, ``MMField.Pencil.Frame.TU, ``MMField.Pencil.Frame.CP,
    ``MMField.Pencil.Frame.cancelU, ``MMField.Pencil.Frame.EQ, ``MMField.Pencil.Frame.joint,
    ``MMField.Pencil.Frame.budget, ``MMField.Pencil.budget, ``MMField.rank_full_many,
    ``MMField.Core.alt_cost, ``MMField.Pencil.full_bound, ``MMField.Pencil.initial_bound,
    ``MMField.Pencil.motion, ``MMField.Pencil.Motion.iterY, ``MMField.Pencil.track_bound,
    ``MMField.Pencil.lifted, ``MMField.double_roots, ``MMField.observation_injective,
    ``MMField.Pencil.obs_independent, ``MMField.three_moments, ``MMField.Pencil.rho_bound,
    ``MMField.Pencil.common_bound, ``MMField.Pencil.small_four, ``MMField.rank_full_four,
    ``MMField.rank_four_sharp, ``MMField.rank_two_sharp, ``MMField.power_bound_all,
    ``MMField.rank_sharp_lower, ``MMField.rank_sharp_bounds, ``MMField.rank_sharp_theta,
    ``MMField.rank_sharp_infinite, ``MMField.rank_uniform_sharp, ``MMField.rank_four_upper,
    ``MMField.four_forces_exponent, ``MMField.uniform_exponent_iff,
    ``MMField.log_excess_uniform, ``MMField.log_excess_finite, ``MMField.log_excess_infinite,
    ``MMFieldClaims.attained,
    ``MMFieldClaims.limit,
    ``MMFieldClaims.same_characteristic_example,
    ``MMFieldClaims.separates,
    ``MMFieldClaims.signed_gap,
    ``MMFieldClaims.recover_order,
    ``MMFieldClaims.classification,
    ``MMFieldClaims.same_characteristic,
    ``MMFieldClaims.infinite_profile,
    ``MMFieldClaims.infinite_slope,
    ``MMFieldClaims.finite_slope,
    ``MMFieldClaims.infinite_bounds,
    ``MMFieldClaims.finite_bounds,
    ``MMFieldClaims.uniform_exponent]
  let mut seen : NameSet := {}
  let mut num : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mn := env.header.moduleNames[i]!
    unless mn == `Solution || mn == `GapArithmetic || mn == `PartialBlock || Name.isPrefixOf `MMField mn do continue
    for name in env.header.moduleData[i]!.constNames do
      if env.getModuleIdxFor? name != some i then continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      seen := seen.insert name
      num := num + 1
  for name in required do
    unless seen.contains name do
      throwError "The audit missed {name}"
  logInfo m!"Audited {num} declarations, including all {required.size} required entries."
