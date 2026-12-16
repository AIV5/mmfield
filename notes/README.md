# MMField · Путеводитель по Lean / Lean source map

[Конспект](MMField-ru.pdf) · [TeX на русском](MMField-ru.tex) · [Lecture notes](MMField-en.pdf) · [English TeX](MMField-en.tex) · [Проект / Project](../README.md)

Автор промптов — Андрей Иванов. Текст и доказательства сгенерированы ИИ и не проверялись человеком. Ссылки ведут к строкам этой версии исходников Lean. Во всех именах ниже опущен начальный компонент `MMField.`. Номер печатной страницы на единицу больше номера раздела.

Prompts by Andrey Ivanov. AI generated the text and proofs. They have not been reviewed by a human. Each link points to the declaration in this source revision. Names omit the common prefix `MMField.`. The printed page number is the section number plus one.

```lean
import MMField
#check MMField.separates
#check MMField.rank_sharp_bounds
#check MMField.uniform_exponent_iff
```

Оба исходника самодостаточны. В этом каталоге выполните сборку дважды для каждого языка. Нужны XeLaTeX, Noto Serif, Noto Sans, DejaVu Sans Mono и Latin Modern Math.

The two sources are self-contained. Run XeLaTeX twice per language in this directory. The fonts are Noto Serif, Noto Sans, DejaVu Sans Mono and Latin Modern Math.

```sh
for lang in ru en
do
  xelatex -halt-on-error -interaction=nonstopmode "MMField-$lang.tex"
  xelatex -halt-on-error -interaction=nonstopmode "MMField-$lang.tex"
done
```

Внешние результаты в разделах 7, 19 и 20 снабжены ссылками. Уточнение коэффициента в сноске к §2 остаётся вне формализации. Сноску к §3 проверяет [дополнительная теорема](../ReleaseCheck.lean#L75) из пространства имён `MMFieldReview`.

Sections 7, 19 and 20 cite external results. The refined coefficient in the footnote to Section 2 remains outside the formalization. A [supplementary theorem](../ReleaseCheck.lean#L75) in the `MMFieldReview` namespace verifies the footnote to Section 3.

## 1. Что считает ранг / What the rank counts

- [`HasFormula`](../MMField/Basic.lean#L14) · `Basic.lean`
- [`hasFormula_iff`](../MMField/Basic.lean#L67) · `Basic.lean`
- [`rank_lower`](../MMField/Diagonal.lean#L84) · `Diagonal.lean`
- [`rank_swap_first`](../MMField/Coefficients.lean#L121) · `Coefficients.lean`
- [`rank_subadditive`](../MMField/Blocks.lean#L50) · `Blocks.lean`
- [`slope_eq_sInf`](../MMField/Slope.lean#L22) · `Slope.lean`
- [`rank_outer`](../MMField/Diagonal.lean#L93) · `Diagonal.lean`
- [`slope_outer`](../MMField/Slope.lean#L76) · `Slope.lean`
- [`rank_delete`](../MMField/Deletion.lean#L79) · `Deletion.lean`
- [`excess_mono`](../MMField/FiniteRemainder.lean#L39) · `FiniteRemainder.lean`

## 2. Столбцы как мономы / Columns as monomials

- [`interpolation_algorithm`](../MMField/Leibniz.lean#L56) · `Leibniz.lean`
- [`rank_partial_layer`](../MMField/Layers.lean#L103) · `Layers.lean`
- [`rank_interpolation`](../MMField/Upper.lean#L31) · `Upper.lean`
- [`layer_ratio`](../MMField/Upper.lean#L42) · `Upper.lean`

## 3. Что обнаруживает Фробениус / What Frobenius detects

- [`Operators.petridis`](../MMField/OperatorGrowth.lean#L118) · `OperatorGrowth.lean`
- [`Growth.petridis`](../MMField/Growth.lean#L119) · `Growth.lean`
- [`rank_power_lower`](../MMField/Frobenius.lean#L109) · `Frobenius.lean`
- [`rank_uniform_lower`](../MMField/Statements.lean#L28) · `Statements.lean`
- [`gap_two`](../MMField/Example.lean#L23) · `Example.lean`
- [`same_characteristic_example`](../MMField/Example.lean#L42) · `Example.lean`

- [`MMFieldReview.gap_at_degree_48`](../ReleaseCheck.lean#L75) · `ReleaseCheck.lean`
- [`MMFieldReview.numerical_gap`](../ReleaseCheck.lean#L98) · `ReleaseCheck.lean`

## 4. Почему нужны две степени / Why two degrees suffice

- [`Cut.rank_two_layers`](../MMField/TwoLayers.lean#L116) · `TwoLayers.lean`
- [`Cut.first_small`](../MMField/LayerGrowth.lean#L66) · `LayerGrowth.lean`
- [`block_finite`](../MMField/Uniform.lean#L70) · `Uniform.lean`
- [`fill_width`](../MMField/Uniform.lean#L99) · `Uniform.lean`
- [`rank_uniform_upper`](../MMField/Statements.lean#L46) · `Statements.lean`

## 5. Один формат против всех полей / One format against all other fields

- [`rank_gap`](../MMField/Separation.lean#L61) · `Separation.lean`
- [`separates`](../MMField/Separation.lean#L77) · `Separation.lean`
- [`recover_from_slope`](../MMField/Recovery.lean#L84) · `Recovery.lean`
- [`recover_from_rank`](../MMField/Recovery.lean#L90) · `Recovery.lean`
- [`classification_eventually`](../MMField/Classification.lean#L34) · `Classification.lean`

## 6. Что остаётся в ядре декодера / Inside the decoder kernel

- [`Normalize.normalizer`](../MMField/Normalize.lean#L69) · `Normalize.lean`
- [`Scheme.normalize`](../MMField/Quotient.lean#L82) · `Quotient.lean`
- [`Normal.core`](../MMField/Quotient.lean#L129) · `Quotient.lean`
- [`Core.covered`](../MMField/Core.lean#L102) · `Core.lean`

## 7. Линейный член и исключительная пара / The linear term and the exceptional pair

- [`rank_baseline`](../MMField/Baseline.lean#L41) · `Baseline.lean`
- [`slope_infinite`](../MMField/Baseline.lean#L59) · `Baseline.lean`
- [`rank_two`](../MMField/Baseline.lean#L89) · `Baseline.lean`
- [`slope_two`](../MMField/Baseline.lean#L98) · `Baseline.lean`
- [`Core.three`](../MMField/Core.lean#L122) · `Core.lean`
- [`Core.two`](../MMField/Core.lean#L133) · `Core.lean`
- [`Core.one`](../MMField/Core.lean#L167) · `Core.lean`

## 8. Как спустить алгоритм на меньшее поле / Descent to a smaller field

- [`slope_infinite_extension`](../MMField/Descent.lean#L44) · `Descent.lean`
- [`slope_same_char`](../MMField/Descent.lean#L89) · `Descent.lean`
- [`rank_closed`](../MMField/Specialization.lean#L63) · `Specialization.lean`
- [`rank_closed_same_char`](../MMField/Descent.lean#L70) · `Descent.lean`
- [`HasFormula.specialize`](../MMField/Specialization.lean#L27) · `Specialization.lean`
- [`HasFormula.descend_block`](../MMField/DescentBlock.lean#L61) · `DescentBlock.lean`
- [`Descent.transform`](../MMField/Generic.lean#L38) · `Generic.lean`
- [`Descent.resample`](../MMField/Resampling.lean#L40) · `Resampling.lean`

## 9. Оценки для конечного поля / Bounds over a finite field

- [`rank_block_power`](../MMField/BlockPower.lean#L122) · `BlockPower.lean`
- [`rank_block_lower`](../MMField/BlockEstimates.lean#L33) · `BlockEstimates.lean`
- [`slope_block_upper`](../MMField/BlockEstimates.lean#L168) · `BlockEstimates.lean`
- [`rank_block_upper`](../MMField/BlockEstimates.lean#L179) · `BlockEstimates.lean`
- [`slope_finite_comparison`](../MMField/FieldLimit.lean#L54) · `FieldLimit.lean`
- [`tendsto_slope_galois`](../MMField/FieldLimit.lean#L87) · `FieldLimit.lean`

## 10. Когда орбита возвращается / When an orbit returns

- [`rank_finite_two`](../MMField/FiniteRemainder.lean#L48) · `FiniteRemainder.lean`
- [`rank_finite_many`](../MMField/FiniteRemainder.lean#L53) · `FiniteRemainder.lean`
- [`rank_finite_long`](../MMField/LongSide.lean#L70) · `LongSide.lean`
- [`slope_finite_excess`](../MMField/FixedGap.lean#L94) · `FixedGap.lean`
- [`HasFormula.detects`](../MMField/FrobeniusReturn.lean#L105) · `FrobeniusReturn.lean`
- [`Core.single_direction`](../MMField/SingleDirection.lean#L101) · `SingleDirection.lean`
- [`Core.movement`](../MMField/Defect.lean#L74) · `Defect.lean`
- [`Normal.finite_four`](../MMField/Orbit.lean#L82) · `Orbit.lean`
- [`Normal.finite_three`](../MMField/Orbit.lean#L108) · `Orbit.lean`

## 11. Откуда берётся показатель / Where the exponent comes from

- [`rank_sharp_bounds`](../MMField/SharpPower.lean#L74) · `SharpPower.lean`
- [`rank_sharp_infinite`](../MMField/SharpPower.lean#L90) · `SharpPower.lean`
- [`rank_remainder_upper`](../MMField/RemainderUpper.lean#L134) · `RemainderUpper.lean`
- [`power_bound_all`](../MMField/SharpPower.lean#L47) · `SharpPower.lean`
- [`PowerBound.extract`](../MMField/PowerLimit.lean#L18) · `PowerLimit.lean`

## 12. Значения и первые производные / Values and first derivatives

- [`Jets.growth_of_maps`](../MMField/JetGrowth.lean#L97) · `JetGrowth.lean`
- [`Jets.expansion`](../MMField/JetExpansion.lean#L72) · `JetExpansion.lean`
- [`Jets.box_relation`](../MMField/Vanishing.lean#L113) · `Vanishing.lean`
- [`Jets.detector`](../MMField/RationalJet.lean#L52) · `RationalJet.lean`
- [`Jets.test_mem`](../MMField/JetTest.lean#L94) · `JetTest.lean`
- [`Jets.test_dimension`](../MMField/JetExpansion.lean#L45) · `JetExpansion.lean`

## 13. Как получить все направления / Recovering all directions

- [`Chart.positive`](../MMField/PositiveSlots.lean#L102) · `PositiveSlots.lean`
- [`Chart.P_action`](../MMField/AllSlots.lean#L55) · `AllSlots.lean`
- [`Chart.R_symm`](../MMField/AllSlots.lean#L85) · `AllSlots.lean`
- [`Chart.jets_joint`](../MMField/ChartJets.lean#L53) · `ChartJets.lean`

## 14. Сколько условий приходится наложить / Counting the constraints

- [`Core.three_bounds`](../MMField/DefectBounds.lean#L99) · `DefectBounds.lean`
- [`Core.two_bounds`](../MMField/DefectBounds.lean#L121) · `DefectBounds.lean`
- [`rank_power_bound`](../MMField/Power.lean#L22) · `Power.lean`
- [`HasFormula.power_budget`](../MMField/PowerBudget.lean#L73) · `PowerBudget.lean`
- [`HasFormula.square_budget`](../MMField/SquareBudget.lean#L59) · `SquareBudget.lean`
- [`Chart.square_complete`](../MMField/SquareFull.lean#L54) · `SquareFull.lean`

## 15. Когда внутренних координат всего две / When there are only two inner coordinates

- [`Pencil.shift`](../MMField/PencilShift.lean#L41) · `PencilShift.lean`
- [`Pencil.shift_minor`](../MMField/PencilShift.lean#L82) · `PencilShift.lean`
- [`OnLarge.specialize`](../MMField/RankPencil.lean#L49) · `RankPencil.lean`
- [`Pencil.peel`](../MMField/PencilPeel.lean#L35) · `PencilPeel.lean`
- [`Pencil.chain`](../MMField/PencilCoefficients.lean#L64) · `PencilCoefficients.lean`
- [`Pencil.fill`](../MMField/PencilCoefficients.lean#L16) · `PencilCoefficients.lean`

## 16. Восстановление недостающих действий / Recovering the missing actions

- [`Pencil.Frame.TU`](../MMField/PencilCommute.lean#L97) · `PencilCommute.lean`
- [`Pencil.Frame.cancelU`](../MMField/PencilCancel.lean#L42) · `PencilCancel.lean`
- [`Pencil.Frame.joint`](../MMField/PencilTable.lean#L92) · `PencilTable.lean`
- [`Pencil.budget`](../MMField/PencilGrowth.lean#L74) · `PencilGrowth.lean`

## 17. Четыре строки и двенадцать сдвигов / Four rows and twelve shifts

- [`Pencil.common_bound`](../MMField/MinorBound.lean#L54) · `MinorBound.lean`
- [`rank_full_four`](../MMField/MinorBound.lean#L78) · `MinorBound.lean`
- [`Pencil.full_bound`](../MMField/FullDecoder.lean#L59) · `FullDecoder.lean`
- [`Pencil.initial_bound`](../MMField/MinorSupport.lean#L106) · `MinorSupport.lean`
- [`Pencil.track_bound`](../MMField/MinorTrack.lean#L82) · `MinorTrack.lean`
- [`Pencil.lifted`](../MMField/MinorChange.lean#L101) · `MinorChange.lean`
- [`Pencil.obs_independent`](../MMField/MinorObservations.lean#L62) · `MinorObservations.lean`
- [`double_roots`](../MMField/DoubleRoots.lean#L19) · `DoubleRoots.lean`

## 18. Что означает точность показателя / What sharpness means

- [`rank_remainder_lower`](../MMField/Power.lean#L30) · `Power.lean`
- [`rank_two_sharp`](../MMField/SharpPower.lean#L23) · `SharpPower.lean`
- [`rank_uniform_sharp`](../MMField/BestExponent.lean#L24) · `BestExponent.lean`
- [`uniform_exponent_iff`](../MMField/BestExponent.lean#L61) · `BestExponent.lean`
- [`log_excess_finite`](../MMField/ChangingFields.lean#L59) · `ChangingFields.lean`
- [`log_excess_uniform`](../MMField/ChangingFields.lean#L35) · `ChangingFields.lean`

## 19. Границы результата и источники / Scope and references

- [`rank_fixed_gap`](../MMField/FixedGap.lean#L68) · `FixedGap.lean`
- [`fixed_pair_uniform`](../MMField/FixedGap.lean#L80) · `FixedGap.lean`

## Внешний пример / External example

[Justus42/matmul-rank-n2m · MatMulRank.rank_16, MatMulRank.limit_bounds](https://github.com/Justus42/matmul-rank-n2m/blob/3ec4ac620603c2f5143c1fea20c5d726b20598fb/lean/MatMulRank/SolutionPappus.lean)

[Дополнительные подсчёты / Detailed estimates](../ExplicitBounds.md) · [Формулировки / Statements](../Audit.lean) · [Проверка / Verification](../PROOFS.md)


## 20. Сравнение с другими работами / Comparison with prior work

- [Запись о паре (3,2) / Registry entry for (3,2)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000056&version=1)
- [Конечные поля, две внутренние координаты / Finite fields, two inner coordinates](https://github.com/Justus42/matmul-rank-n2m/blob/b8176e056a7cb7b63ba7fe602979ab104ae924f0/erkundung/n2n/chatgpt-produktvariante.md)
- [Черновик для (3,3) / Draft for (3,3)](https://github.com/Justus42/matmul-rank-n2m/blob/b8176e056a7cb7b63ba7fe602979ab104ae924f0/erkundung/chatgpt-dimension-drei-gesamtbericht.md)
- [Черновик для общих размеров / Draft for general dimensions](https://github.com/Justus42/matmul-rank-n2m/blob/b8176e056a7cb7b63ba7fe602979ab104ae924f0/erkundung/format-npm/chatgpt-stapleton-plus-eins.md)
