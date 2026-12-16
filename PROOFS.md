# Verifying the field separation theorems

[MMField.lean](MMField.lean) imports the full library. The theorem tables
use the namespace `MMField` unless otherwise indicated. The comparison
uses `MMFieldClaims` in [Solution.lean](Solution.lean).
In the library, `rank K p q m` is the minimum
number of bilinear products and `slope K p q` is the limiting rank per
column.

## How to verify

The project pins [Lean](lean-toolchain) and
[mathlib](lakefile.toml) at commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55` of mathlib.
The manifest pins the transitive dependencies. With elan, Git and a POSIX
shell available, run these commands from the extracted project directory.

```sh
sh cache.sh
sh check.sh
```

The first command fetches the compiled Mathlib dependencies used here.
The second treats build warnings as errors, runs the [axiom audit](Audit.lean)
and the [release checks](ReleaseCheck.lean), then runs
`lake env leanchecker --fresh -v Solution`. The replay in a fresh Lean
kernel environment can take several minutes.

The audit permits `propext`, `Classical.choice` and `Quot.sound`. It uses
`import all` to include private declarations from the library, the two
standalone helpers and `Solution`. The [clean project run](verification-clean.log)
checked 2,089 project declarations, including all 212 required names.
This run started without compiled project modules and reused the pinned
dependency checkouts and their caches. To check the files in an extracted
snapshot, run `sha256sum -c SHA256SUMS`.

## Statement comparison for Palomar

[Challenge.lean](Challenge.lean) imports only Mathlib and defines the rank
and slope explicitly. [Solution.lean](Solution.lean) imports the proof
library. Its two private lemmas `rank_eq` and `slope_eq` connect the
definitions to the library. Both modules declare the same names in
`MMFieldClaims`. They are built separately and should never be imported
together. Only the statement file contains `sorry`, one per theorem.

[comparator.json](comparator.json) selects 14 theorems and no definition
holes. The [alignment table in the metadata](formalization.yaml) identifies
the section of the notes, the precise Lean declaration and its scope for
each claim. The wider library has additional results, listed below.

On Linux, with bubblewrap available and permitted to create its sandbox,
run from the project root after fetching the dependencies

```sh
lake build Challenge
lake comparator --config comparator.json
```

The first command emits the 14 expected placeholder warnings. The default
proof build omits `Challenge`. The local [comparison log](verification.log)
records the exported modules, independent kernel runs, a negative control
and the sandbox limitation. The [axiom lists](verification-extra.log)
cover each compared theorem and the eight additional checks.
These local checks do not constitute a Palomar decision.

## Release checks

[ReleaseCheck.lean](ReleaseCheck.lean) is checked separately from the 2,089
declarations above. To run it alone after the proof build, use
`lake env lean -DwarningAsError=true ReleaseCheck.lean`.

In namespace `MMFieldReview`, `brent_iff` and
`R_eq` identify the minimum length of solutions of the six-index
coefficient equations with the project rank. The next five theorems
express convergence to the infimum, simultaneous separation using an
absolute difference of integers, the bounds separately for infinite
and finite fields, and the degree-48 example from Section 3 of the notes.
These are consequences of the main development. The example uses
$m=\binom{59}{11}$ and needs only 49 elements in the larger field.
The eighth theorem, `numerical_gap`, certifies a difference of at least
142,776,848 products between the fields of order 2 and 64 at this width.

## Main statements

| Result | Theorem | File |
| --- | --- | --- |
| Exact matrix interface and minimum length | `hasFormula_iff` | [Basic](MMField/Basic.lean) |
| Permutations and scalar extension | `rank_swap_first`, `rank_swap_last`, `rank_swap_outer`, `rank_baseChange` | [Coefficients](MMField/Coefficients.lean) |
| Injectivity, surjectivity and dimension bounds | `rank_lower`, `rank_outer` | [Diagonal](MMField/Diagonal.lean) |
| Subadditivity and monotonicity | `rank_subadditive`, `rank_mono_width` | [Blocks](MMField/Blocks.lean) |
| Convergence and the infimum over positive widths | `tendsto_ratio`, `slope_eq_sInf` | [Slope](MMField/Slope.lean) |
| Exact rank for $(2,2)$ and nonexceptional infinite-field limits | `rank_two`, `slope_outer`, `slope_two`, `slope_infinite` | [Slope](MMField/Slope.lean), [Baseline](MMField/Baseline.lean) |
| Every field of order 2 versus any field of order at least 50 | `gap_two` | [Example](MMField/Example.lean) |
| Explicit fields of orders 2 and 64 | `same_characteristic_example`, `same_characteristic_slope` | [Example](MMField/Example.lean), [Comparison](MMField/Comparison.lean) |
| Two-column bounds with real powers | `rank_uniform_lower`, `rank_uniform_upper` | [Statements](MMField/Statements.lean) |
| One format, every competing field | `signed_gap`, `rank_gap`, `separates` | [Separation](MMField/Separation.lean) |
| Gap of at least nine in the slopes | `signed_slope_gap`, `slope_separation` | [Separation](MMField/Separation.lean) |
| Classification by equality or eventual equality of the profiles | `classification`, `classification_eventually` | [Classification](MMField/Classification.lean) |
| Recovery of field size by logarithmic limits | `recover_from_slope`, `recover_from_rank` | [Recovery](MMField/Recovery.lean) |
| General finite-width upper bounds | `rank_interpolation`, `rank_remainder_upper`, `rank_sandwich` | [Upper](MMField/Upper.lean), [RemainderUpper](MMField/RemainderUpper.lean), [Statements](MMField/Statements.lean) |
| Finite specialization and extensions of an algebraically closed field | `HasFormula.specialize`, `rank_closed`, `slope_closed` | [Specialization](MMField/Specialization.lean) |
| A block of rows can be eliminated | `rank_delete`, `rank_delete_left`, `excess_mono` | [Deletion](MMField/Deletion.lean), [FiniteRemainder](MMField/FiniteRemainder.lean) |
| Bounds with arbitrary block size | `rank_block_power`, `rank_block_lower`, `slope_block_lower` | [BlockPower](MMField/BlockPower.lean), [BlockEstimates](MMField/BlockEstimates.lean) |
| Finite-width witness and resulting upper bounds | `rank_block_witness`, `rank_block_upper`, `slope_block_upper` | [BlockEstimates](MMField/BlockEstimates.lean) |
| Finite extension to a block over the base field | `HasFormula.descend_block`, `HasFormula.descend_slope` | [DescentBlock](MMField/DescentBlock.lean), [Descent](MMField/Descent.lean) |
| Descent and equality at fixed characteristic | `slope_infinite_extension`, `slope_same_char`, `rank_closed_same_char` | [Descent](MMField/Descent.lean) |
| Convergence at fixed characteristic | `slope_finite_comparison`, `tendsto_slope_fields`, `tendsto_slope_galois` | [FieldLimit](MMField/FieldLimit.lean) |
| Finite-field correction at each width | `rank_finite_two`, `rank_finite_many`, `slope_finite_strict` | [FiniteRemainder](MMField/FiniteRemainder.lean) |
| Improved linear correction for $p\ge5$, $q\ge2$ | `Core.single_direction`, `rank_finite_long`, `slope_finite_long` | [SingleDirection](MMField/SingleDirection.lean), [LongSide](MMField/LongSide.lean) |
| Fixed dimensions, uniform gap and order of the excess | `rank_fixed_gap`, `fixed_pair_uniform`, `slope_finite_excess` | [FixedGap](MMField/FixedGap.lean) |
| Strictness over every field and nonattainment over infinite fields | `rank_strict_baseline`, `slope_not_attained` | [Directions](MMField/Directions.lean), [Strict](MMField/Strict.lean) |
| Two-sided estimate for $p,q\ge2$, $p+q\ge6$ | `power_bound_all`, `rank_sharp_lower`, `rank_sharp_bounds` | [SharpPower](MMField/SharpPower.lean) |
| Order of the excess, including the field-size term | `rank_sharp_theta`, `rank_sharp_infinite` | [SharpPower](MMField/SharpPower.lean) |
| Integer bounds with all $2p-1$ directions for $q=2$ | `rank_full_four`, `rank_full_many` | [MinorBound](MMField/MinorBound.lean), [PencilGrowth](MMField/PencilGrowth.lean) |
| Specialized lower bounds for $(4,2)$ and $(p,2)$ with $p\ge5$ | `rank_four_sharp`, `rank_two_sharp` | [SharpPower](MMField/SharpPower.lean) |
| Optimal uniform exponent | `rank_uniform_sharp`, `rank_four_upper`, `four_forces_exponent`, `uniform_exponent_iff` | [BestExponent](MMField/BestExponent.lean) |
| Fields varying with the width | `log_excess_uniform`, `log_excess_finite`, `log_excess_infinite` | [ChangingFields](MMField/ChangingFields.lean) |
| Stronger constants for $p,q\ge3$ | `rank_remainder_bounds`, `rank_remainder_theta` | [Power](MMField/Power.lean) |
| Power law and divergence for $p,q\ge3$ | `rank_remainder_infinite`, `tendsto_excess` | [Power](MMField/Power.lean) |
| Integer inequality for $p,q\ge3$ | `rank_power_bound`, `HasFormula.power_budget`, `HasFormula.square_budget` | [Power](MMField/Power.lean), [PowerBudget](MMField/PowerBudget.lean), [SquareBudget](MMField/SquareBudget.lean) |
| Preliminary power correction for $p\ge5$, $q=2$ | `rank_narrow_budget`, `rank_narrow_power`, `tendsto_narrow_excess` | [NarrowPower](MMField/NarrowPower.lean) |
| Preliminary power correction at $(4,2)$ | `rank_four_budget`, `rank_four_power`, `tendsto_four_excess` | [FourPower](MMField/FourPower.lean) |
| Divergence uniform in both the field and the dimensions | `rank_uniform_excess`, `tendsto_excess_all`, `uniform_excess` | [UniformExcess](MMField/UniformExcess.lean) |

## What to check in the proofs

**The definition.** `HasFormula` quantifies over arbitrary linear functionals
on the two matrix inputs and arbitrary output matrices. The identity must
hold for every pair of inputs. There is a direct formula with $pqm$ products,
so a minimum exists. Zero dimensions are admitted. The limit theorem excludes
zero from the infimum, since Lean defines division by zero to give zero.

**The finite-field lower bound.** The denominator-free statement
`rank_power_lower` in [Frobenius](MMField/Frobenius.lean) writes the rank
as $pm+a$ and proves $p m^{|K|}\le a^{|K|}$ for every positive width.
It uses [minimal growth](MMField/Growth.lean) and a
[packing argument](MMField/Expansion.lean). The initial decomposition is
defined over the finite field. The parameter moved by Frobenius lives in
its algebraic closure.

**The upper bounds.** The [sample selection proof](MMField/Interpolation.lean)
extracts a basis of evaluations. [Leibniz](MMField/Leibniz.lean) constructs
matrix multiplication coefficients via partial derivatives. The
[monomial count](PartialBlock.lean) and [ordinary layers](MMField/Layers.lean)
give the estimate at any width, including a partial final block. Over a finite
field, [reduction](MMField/Truncated.lean) and
[two-degree interpolation](MMField/TwoLayers.lean) account for pure powers
that reach the field size. [LayerGrowth](MMField/LayerGrowth.lean) selects
the first sufficiently small ratio of consecutive layer sizes.
[Uniform](MMField/Uniform.lean) fills the remaining columns and proves the
upper bound used by separation.

**The quantifiers.** [GapArithmetic](GapArithmetic.lean) contains conditional
arithmetic lemmas. The public theorem `separates` proves their required
inequalities for the actual ranks. It chooses the dimensions before
quantifying over all competing fields, which may lie in another universe.
Its conclusion uses a disjunction of strict inequalities to avoid truncated
subtraction of natural numbers.

**The baseline.** [Normalize](MMField/Normalize.lean) chooses a generic
rank-one direction over an infinite extension. [Quotient](MMField/Quotient.lean)
constructs the four families of linear maps on a quotient of the decoder
kernel. [Core](MMField/Core.lean) proves the dimension inequalities for
one, two or three distinguished rows. [Baseline](MMField/Baseline.lean)
combines them with the ordinary interpolation upper bound and verifies
Strassen’s seven products directly.

**Descent.** Take a formula of width $m$ and length $r$ over an extension
of $K$. [Specialization](MMField/Specialization.lean) realizes it over a
finite extension $E/K$ of degree $e$. [Generic](MMField/Generic.lean)
changes a coefficient triple to

$$
(PUS,\ \mathrm{adj}(S)V,\ \mathrm{adj}(P)^{\mathsf T}W).
$$

The resulting coefficient equations have a common multiplier
$\det(P)\det(S)$. The proof that this is a nonzero polynomial evaluates
both matrices at the identity. [Grid](MMField/Grid.lean) pads $U$ by
zero blocks to a square matrix. Its rank normal form permits a separate
invertible linear substitution for each term so the entries of $PUS$
lie in $K$ on the selected grid.

[Boxes](MMField/Boxes.lean) allows $w=(p+q)^2$ variables, including the
padding, and caps each exponent at $n$. The coefficient space has
dimension $e(n+1)^w$ over $K$. For interpolation after a linear change
of variables the total degree is at most $w(n+q+1)$. If $K$ contains
more than this many elements, the grid separates the polynomials.
[Resampling](MMField/Resampling.lean) chooses evaluations followed by
$K$-linear functionals on $E$. Each such sample costs one product over
$K$. [DescentBlock](MMField/DescentBlock.lean) proves

$$
R_K\bigl(p,q,m e(n+1)^w\bigr)\le r e(n+q+2)^w.
$$

The degree $e$ cancels in the ratio. Infinite fields allow arbitrarily large
$n$. Algebraic closures of the prime field embed in both algebraic closures
when the characteristics agree. For finite $K$ and infinite $L$ of the same
characteristic, [FieldLimit](MMField/FieldLimit.lean) takes
$n=\lfloor |K|/(2w)\rfloor$ and obtains, for $|K|\ge4w^2(q+1)$,

$$
\lambda_L(p,q)\le\lambda_K(p,q)\le
\lambda_L(p,q)\left(1+\frac{4w^2(q+1)}{|K|}\right).
$$

**A finite-field correction.** [Defect](MMField/Defect.lean) and
[DefectBounds](MMField/DefectBounds.lean) count relations between the
maps on the quotient. [Orbit](MMField/Orbit.lean) bounds the loss of
dimension when a diagonal acts repeatedly. [FrobeniusReturn](MMField/FrobeniusReturn.lean)
uses the original coefficient field to detect a return after $|K|$ steps.
The last step need only land in the image of the input map. This leaves
$|K|-1$ steps to control. Section 4 of [ExplicitBounds](ExplicitBounds.md)
gives the argument and the improved constants.

**A single diagonal.** [SingleDirection](MMField/SingleDirection.lean)
uses two successive projections on the space of relations. When $p\ge5$
it proves $(p-3)\mathrm{rank}\,F_i\le(p-1)\Delta$ for each $i$,
where $\Delta=R_K(p,q,m)-(p+q)m$. For finite $K$,
[LongSide](MMField/LongSide.lean) iterates a single direction $|K|$
times, losing at most its rank at each step. The return test then
gives $(p-3)m\le(p-1)|K|\Delta$ for every $q\ge2$.
The audit also checks $29m\le4R_{\mathbb{F}_2}(5,2,m)$ directly.

**Strictness.** [Directions](MMField/Directions.lean) chooses two normalizations
with different first free coordinates and the same partition into level sets
of a diagonal. The second diagonal is a polynomial in the first.
[Strict](MMField/Strict.lean) shows that equality would force a common
invariant subspace too large for either base case. Thus at positive widths
and $p,q\ge2$, $p+q\ge6$, the integer excess is at least one.
This strengthens the non-strict baseline in `rank_sandwich`.

**The power lower bound.** For $p,q\ge3$ put $h=pq-1$. The unconditional
theorem `rank_power_bound` verifies the integer estimate

$$
R_K(p,q,m)<(n+1)^h\quad\Longrightarrow\quad
m\le65(pq)^6 n\bigl(R_K(p,q,m)-(p+q)m\bigr).
$$

The [real estimates](MMField/PowerLimit.lean) take
$n=\lfloor2m^{1/h}\rfloor$, then use the finite-field correction.
[Power](MMField/Power.lean) supplies the integer theorem to that argument.
The result holds for the actual minimum over all formulas, with no
assumptions on the decomposition. In Lean, `Nat.card K` and division
by that number both give zero for an infinite field.

The proof has two parts. The first is independent of matrix multiplication.

- [OperatorGrowth](MMField/OperatorGrowth.lean) proves the minimal growth
  estimate for commuting linear operators. [Vanishing](MMField/Vanishing.lean)
  and [Detector](MMField/Detector.lean) construct polynomials with nonzero
  first derivatives on successive subsets. [RationalJet](MMField/RationalJet.lean)
  combines them into one rational function.
  [SpecializeRank](MMField/SpecializeRank.lean) checks specialization by minors.
  [JetTest](MMField/JetTest.lean) places all the errors in a common subspace.
  [JetExpansion](MMField/JetExpansion.lean) and [JetGrowth](MMField/JetGrowth.lean)
  turn this into `Jets.growth_of_maps`.
- [MakeChart](MMField/MakeChart.lean) normalizes a given formula over the
  algebraic closure, preserving its length. [PositiveSlots](MMField/PositiveSlots.lean)
  and [AllSlots](MMField/AllSlots.lean) recover the actions on each input
  slot. [ChartJets](MMField/ChartJets.lean) builds the maps for the growth
  estimate. For $p\ge4$ and $3\le q\le p$ the parameter space has dimension
  $m$. For $(3,3)$, [TwoRows](MMField/TwoRows.lean) and
  [SquareChart](MMField/SquareChart.lean) find a smaller space.
  [SquareStart](MMField/SquareStart.lean) and
  [SquarePositive](MMField/SquarePositive.lean) control its stability.
  [SquarePair](MMField/SquarePair.lean) and [SquareFull](MMField/SquareFull.lean)
  recover the missing slot. Section 5 of the [proof notes](ExplicitBounds.md)
  gives the dimension estimates in both cases.

**The first directions.** A shorter argument gives a preliminary estimate for
$q=2$. [Narrow](MMField/Narrow.lean) selects coordinates where one
input map is invertible and subtracts a multiple of that map from
the other input. [NarrowFill](MMField/NarrowFill.lean) identifies
the coefficients modulo the first image. [NarrowJets](MMField/NarrowJets.lean)
proves that the corrections intertwine all $p-1$ selected directions
up to a bounded loss. For $p\ge5$ this gives the lower exponent
$1-1/(p-1)$ over any field.

At $(4,2)$ we restrict the first input to the common kernel.
[ThreeRelations](MMField/ThreeRelations.lean) and [PairLift](MMField/PairLift.lean)
use the small codimension of the known pair relations.
[Four](MMField/Four.lean) selects the coordinates on this smaller space.
[FourCorrection](MMField/FourCorrection.lean) constructs one correction
valid for all three rows. [FourCenter](MMField/FourCenter.lean)
puts the remaining errors in the restricted input image.
[FourPower](MMField/FourPower.lean) deduces an exponent of $2/3$.

**Recovering all directions at $q=2$.** [Pencil](MMField/Pencil.lean)
and [PencilShift](MMField/PencilShift.lean) change the first input
direction by a scalar parameter. The rank of the image of $D_i X$
modulo the image of $X$ must be small for every regular choice of
parameter. For $p\ge5$ this follows from `Core.single_direction`.

At $(4,2)$, [FullDecoder](MMField/FullDecoder.lean) and
[MinorSupport](MMField/MinorSupport.lean) relate the common kernel $N$
to the input vectors killed by a diagonal minor. [MinorMotion](MMField/MinorMotion.lean)
and [MinorTrack](MMField/MinorTrack.lean) follow 24 powers of one
diagonal on the space constructed by [FourCenter](MMField/FourCenter.lean).
[MinorChange](MMField/MinorChange.lean) and
[MinorObservations](MMField/MinorObservations.lean) compare these powers
at 12 distinct parameter values. [DoubleRoots](MMField/DoubleRoots.lean)
separates the resulting sequences in every characteristic.
[MinorBound](MMField/MinorBound.lean) concludes that
$m-\dim N\le2\,401\,989\Delta$.

For all $p\ge4$, [RankPencil](MMField/RankPencil.lean) specializes a rank
bound by minors. [PencilPeel](MMField/PencilPeel.lean) and
[PencilCoefficients](MMField/PencilCoefficients.lean) compare five successive
coefficients. [PencilFrame](MMField/PencilFrame.lean),
[PencilCommute](MMField/PencilCommute.lean) and
[PencilCancel](MMField/PencilCancel.lean) control the commutators.
[PencilTable](MMField/PencilTable.lean) gives the maps for all $2p-1$
directions. [PencilGrowth](MMField/PencilGrowth.lean) applies the same
growth estimate as for $p,q\ge3$. Section 7 of the
[proof notes](ExplicitBounds.md) gives the identities and constants.

**Optimality and varying fields.** [SharpPower](MMField/SharpPower.lean)
combines both ranges. [BestExponent](MMField/BestExponent.lean) uses row
deletion to transfer the exponent $6/7$ to all admissible pairs except
$(3,3)$, where the stronger exponent $7/8$ applies. A single pair
$(4,2)$ over the rationals rules out every larger uniform exponent.
[ChangingFields](MMField/ChangingFields.lean) treats arbitrary sequences of
fields. For finite fields with $\log |K_m|/\log m\to a$ it proves

$$
\lim_{m\to\infty}
\frac{\log(R_{K_m}(p,q,m)-(p+q)m)}{\log m}
=\max\left(1-\frac{1}{pq-1},1-a\right).
$$

**Uniform divergence.** [UniformExcess](MMField/UniformExcess.lean)
proves that for each integer $C\ge0$, there is a threshold on $m$
such that

$$
R_K(p,q,m)>(p+q)m+C
$$

for every larger width, every field $K$ and every pair $p,q\ge2$
with $p+q\ge6$. The threshold precedes all three universal quantifiers.
The underlying estimate $m^{2/3}/2\,000\,000$ applies at every positive
width. Section 6 of the [proof notes](ExplicitBounds.md) gives the argument.

**Two ways to separate fields.** `separates` allows the shorter dimensions
to depend on the finite field and tests against every nonisomorphic
field. `fixed_pair_uniform` instead keeps the shorter dimensions fixed
with $p,q\ge2$ and $p+q\ge6$. It gives a common threshold on the width
against all infinite fields and all sufficiently large finite fields.
Neither comparison assumes an embedding of the two fields.

## Checking the exponent for $(4,2)$

The following example works over every infinite field. No assumption
on the characteristic is needed.

```lean
import MMField
open MMField Filter Asymptotics

example (K : Type*) [Field K] [Infinite K] :
    (fun m : ℕ => (rank K 4 2 m:ℝ)-6*m) =Θ[atTop] (fun m : ℕ => (m:ℝ)^((6:ℝ)/7)) := by
  have he := rank_sharp_infinite K (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide)
  norm_num at he ⊢
  exact he
```

## Checking the lower bounds from the input matrices

These four examples start with arbitrary lists of linear forms and output
matrices. The hypotheses do not mention `rank`, `HasFormula`, the
normalization, or the choice of diagonal. All four examples compile with just
the main import.

```lean
import MMField
open MMField

example (K : Type*) [Field K] (p q m r : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m)
    (a : Fin r → (Matrix (Fin p) (Fin q) K →ₗ[K] K))
    (b : Fin r → (Matrix (Fin q) (Fin m) K →ₗ[K] K))
    (W : Fin r → Matrix (Fin p) (Fin m) K)
    (h : ∀ A B, A * B = ∑ i, (a i A * b i B) • W i) :
    (p+q)*m+1 ≤ r := by
  have formula : HasFormula K p q m r := ⟨a,b,W,h⟩
  exact Nat.succ_le_of_lt ((rank_strict_baseline K hp hq hs hm).trans_le formula.rank_le)

example (K : Type*) [Field K] (p q m r : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) (hm : 0 < m)
    (a : Fin r → (Matrix (Fin p) (Fin q) K →ₗ[K] K))
    (b : Fin r → (Matrix (Fin q) (Fin m) K →ₗ[K] K))
    (W : Fin r → Matrix (Fin p) (Fin m) K)
    (h : ∀ A B, A * B = ∑ i, (a i A * b i B) • W i) :
    (m:ℝ)^((6:ℝ)/7)/1000000000000000 ≤ (r:ℝ)-(p+q:ℝ)*m := by
  have formula : HasFormula K p q m r := ⟨a,b,W,h⟩
  exact (rank_uniform_sharp K hp hq hs hm).trans
    (sub_le_sub (Nat.cast_le.mpr formula.rank_le) le_rfl)

example (K : Type*) [Field K] (p q m r n : ℕ)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : r < (n+1)^(p*q-1))
    (a : Fin r → (Matrix (Fin p) (Fin q) K →ₗ[K] K))
    (b : Fin r → (Matrix (Fin q) (Fin m) K →ₗ[K] K))
    (W : Fin r → Matrix (Fin p) (Fin m) K)
    (h : ∀ A B, A * B = ∑ i, (a i A * b i B) • W i) :
    m ≤ 65*(p*q)^6*n*(r-(p+q)*m) := by
  have formula : HasFormula K p q m r := ⟨a,b,W,h⟩
  exact (rank_power_bound K hp hq m n (formula.rank_le.trans_lt hr)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right formula.rank_le _))

example (K : Type*) [Field K] [Finite K] (m r : ℕ)
    (a : Fin r → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (b : Fin r → (Matrix (Fin 3) (Fin m) K →ₗ[K] K))
    (W : Fin r → Matrix (Fin 3) (Fin m) K)
    (h : ∀ A B, A * B = ∑ i, (a i A * b i B) • W i) :
    3*m ≤ (16*Nat.card K - 7) * (r-6*m) := by
  have formula : HasFormula K 3 3 m r := ⟨a,b,W,h⟩
  exact (finite_three_three K m).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right formula.rank_le _))
```

## An integer threshold independent of the field and the format

The comparison $m^2>(2\,000\,000\,C)^3$ suffices for an excess greater
than $C$. Both integers can be chosen before the field and the two
other dimensions. This example gives the explicit version of
`uniform_excess` and was compiled against the same build.

```lean
import MMField
open MMField

example (C m : ℕ) (h : (2000000*C)^3 < m^2)
    (K : Type*) [Field K] (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 6 ≤ p+q) :
    (p+q)*m+C < rank K p q m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e] at h; simp at h)
  have he := rank_uniform_excess K hp hq hs hm
  have ht : (2000000*(C:ℝ))^3 < ((m:ℝ)^((2:ℝ)/3))^3 := by
    rw [← Real.rpow_natCast (x := (m:ℝ)^((2:ℝ)/3)), ← Real.rpow_mul (by positivity),
      show (2:ℝ)/3*((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact_mod_cast h
  have hc : (C:ℝ) < (m:ℝ)^((2:ℝ)/3) / 2000000 := by
    rw [lt_div_iff₀ (by norm_num),mul_comm]
    exact lt_of_not_ge (fun h' => ht.not_ge (pow_le_pow_left₀ (by positivity) h' 3))
  have hr := lt_sub_iff_add_lt.mp (hc.trans_le he)
  rw [add_comm] at hr
  exact_mod_cast hr
```

## A worked example at the fixed pair $(3,3)$

For the field with two elements the linear correction gives
$R_K(3,3,m)\ge6m+\lceil3m/25\rceil$. For the pair $(4,2)$ it gives
$R_K(4,2,m)\ge6m+\lceil m/23\rceil$. At a single width we can choose
a full layer and obtain a smaller threshold on the comparison field.
For $|K|=2$, $|L|\ge201$ and $m=\binom{208}{8}$,

$$
\frac{R_K(3,3,m)-R_L(3,3,m)}{m}
\ge \frac{3}{25}-\frac{24}{201}=\frac{1}{1675}.
$$

In particular one can take the field of order $256$ for $L$.
The following standalone example was compiled against the release. Save
it as `Example33.lean` in the project root and run
`lake env lean -DwarningAsError=true Example33.lean` after the build.

```lean
import MMField
open MMField

example (K L : Type*) [Field K] [Field L] [Finite K]
    (hK : Nat.card K = 2) (hL : (201 : Cardinal) ≤ Cardinal.mk L) :
    1675 * rank L 3 3 (Nat.choose 208 8) + Nat.choose 208 8 ≤
      1675 * rank K 3 3 (Nat.choose 208 8) := by
  have lower := rank_finite_many K (p := 3) (q := 3)
    (by decide) (by decide) (Nat.choose 208 8)
  rw [hK] at lower
  have base := rank_baseline K (p := 3) (q := 3)
    (by decide) (by decide) (by decide) (Nat.choose 208 8)
  have upper := rank_full_layer L (p := 3) (q := 3) (h := 8) (D := 200)
    (by decide) (by exact_mod_cast hL)
  rw [show 200+8 = 208 by decide, show 200+1+8 = 209 by decide] at upper
  have ratio := Nat.choose_mul_succ_eq 208 8
  rw [show 208+1-8 = 201 by decide,show 208+1 = 209 by decide] at ratio
  omega
```

## Scope of the results

The [draft paper](pdf/field_and_rank.pdf) ([source](pdf/field_and_rank.tex)) uses total-degree spaces for
descent and a different proof of the general block upper bound. The
[proof notes](ExplicitBounds.md) follow the checked arguments, including
the proof for two inner coordinates. The bounds determine the exponent
for every $p,q\ge2$ with $p+q\ge6$. Convergence of the normalized excess
to a constant over infinite fields is a separate open question.

The external bounds for $(3,2)$ linked in the README are not dependencies
of this project. The exact limiting value for that pair and its
independence of characteristic over infinite fields remain open here.
