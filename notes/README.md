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

Внешние результаты в разделах 7, 19 и 20 снабжены ссылками. Уточнение коэффициента в сноске к §2 остаётся вне формализации. Сноску к §3 проверяет [дополнительная теорема](../ReleaseCheck.lean#L79) из пространства имён `MMFieldReview`.

Sections 7, 19 and 20 cite external results. The refined coefficient in the footnote to Section 2 remains outside the formalization. A [supplementary theorem](../ReleaseCheck.lean#L79) in the `MMFieldReview` namespace verifies the footnote to Section 3.

## 1. Что считает ранг / What the rank counts

- [`HasFormula`](../MMField/Basic.lean#L18) · `Basic.lean`
- [`hasFormula_iff`](../MMField/Basic.lean#L71) · `Basic.lean`
- [`rank_lower`](../MMField/Diagonal.lean#L88) · `Diagonal.lean`
- [`rank_swap_first`](../MMField/Coefficients.lean#L125) · `Coefficients.lean`
- [`rank_subadditive`](../MMField/Blocks.lean#L54) · `Blocks.lean`
- [`slope_eq_sInf`](../MMField/Slope.lean#L26) · `Slope.lean`
- [`rank_outer`](../MMField/Diagonal.lean#L97) · `Diagonal.lean`
- [`slope_outer`](../MMField/Slope.lean#L80) · `Slope.lean`
- [`rank_delete`](../MMField/Deletion.lean#L83) · `Deletion.lean`
- [`excess_mono`](../MMField/FiniteRemainder.lean#L43) · `FiniteRemainder.lean`

## 2. Столбцы как мономы / Columns as monomials

- [`interpolation_algorithm`](../MMField/Leibniz.lean#L60) · `Leibniz.lean`
- [`rank_partial_layer`](../MMField/Layers.lean#L107) · `Layers.lean`
- [`rank_interpolation`](../MMField/Upper.lean#L35) · `Upper.lean`
- [`layer_ratio`](../MMField/Upper.lean#L46) · `Upper.lean`

## 3. Что обнаруживает Фробениус / What Frobenius detects

- [`Operators.petridis`](../MMField/OperatorGrowth.lean#L122) · `OperatorGrowth.lean`
- [`Growth.petridis`](../MMField/Growth.lean#L123) · `Growth.lean`
- [`rank_power_lower`](../MMField/Frobenius.lean#L113) · `Frobenius.lean`
- [`rank_uniform_lower`](../MMField/Statements.lean#L32) · `Statements.lean`
- [`gap_two`](../MMField/Example.lean#L27) · `Example.lean`
- [`same_characteristic_example`](../MMField/Example.lean#L46) · `Example.lean`

- [`MMFieldReview.gap_at_degree_48`](../ReleaseCheck.lean#L79) · `ReleaseCheck.lean`
- [`MMFieldReview.numerical_gap`](../ReleaseCheck.lean#L102) · `ReleaseCheck.lean`

## 4. Почему нужны две степени / Why two degrees suffice

- [`Cut.rank_two_layers`](../MMField/TwoLayers.lean#L120) · `TwoLayers.lean`
- [`Cut.first_small`](../MMField/LayerGrowth.lean#L70) · `LayerGrowth.lean`
- [`block_finite`](../MMField/Uniform.lean#L74) · `Uniform.lean`
- [`fill_width`](../MMField/Uniform.lean#L103) · `Uniform.lean`
- [`rank_uniform_upper`](../MMField/Statements.lean#L50) · `Statements.lean`

## 5. Один формат против всех полей / One format against all other fields

- [`rank_gap`](../MMField/Separation.lean#L65) · `Separation.lean`
- [`separates`](../MMField/Separation.lean#L81) · `Separation.lean`
- [`recover_from_slope`](../MMField/Recovery.lean#L88) · `Recovery.lean`
- [`recover_from_rank`](../MMField/Recovery.lean#L94) · `Recovery.lean`
- [`classification_eventually`](../MMField/Classification.lean#L38) · `Classification.lean`

## 6. Что остаётся в ядре декодера / Inside the decoder kernel

- [`Normalize.normalizer`](../MMField/Normalize.lean#L73) · `Normalize.lean`
- [`Scheme.normalize`](../MMField/Quotient.lean#L86) · `Quotient.lean`
- [`Normal.core`](../MMField/Quotient.lean#L133) · `Quotient.lean`
- [`Core.covered`](../MMField/Core.lean#L106) · `Core.lean`

## 7. Линейный член и исключительная пара / The linear term and the exceptional pair

- [`rank_baseline`](../MMField/Baseline.lean#L45) · `Baseline.lean`
- [`slope_infinite`](../MMField/Baseline.lean#L63) · `Baseline.lean`
- [`rank_two`](../MMField/Baseline.lean#L93) · `Baseline.lean`
- [`slope_two`](../MMField/Baseline.lean#L102) · `Baseline.lean`
- [`Core.three`](../MMField/Core.lean#L126) · `Core.lean`
- [`Core.two`](../MMField/Core.lean#L137) · `Core.lean`
- [`Core.one`](../MMField/Core.lean#L171) · `Core.lean`

## 8. Как спустить алгоритм на меньшее поле / Descent to a smaller field

- [`slope_infinite_extension`](../MMField/Descent.lean#L48) · `Descent.lean`
- [`slope_same_char`](../MMField/Descent.lean#L93) · `Descent.lean`
- [`rank_closed`](../MMField/Specialization.lean#L67) · `Specialization.lean`
- [`rank_closed_same_char`](../MMField/Descent.lean#L74) · `Descent.lean`
- [`HasFormula.specialize`](../MMField/Specialization.lean#L31) · `Specialization.lean`
- [`HasFormula.descend_block`](../MMField/DescentBlock.lean#L65) · `DescentBlock.lean`
- [`Descent.transform`](../MMField/Generic.lean#L42) · `Generic.lean`
- [`Descent.resample`](../MMField/Resampling.lean#L44) · `Resampling.lean`

## 9. Оценки для конечного поля / Bounds over a finite field

- [`rank_block_power`](../MMField/BlockPower.lean#L126) · `BlockPower.lean`
- [`rank_block_lower`](../MMField/BlockEstimates.lean#L37) · `BlockEstimates.lean`
- [`slope_block_upper`](../MMField/BlockEstimates.lean#L172) · `BlockEstimates.lean`
- [`rank_block_upper`](../MMField/BlockEstimates.lean#L183) · `BlockEstimates.lean`
- [`slope_finite_comparison`](../MMField/FieldLimit.lean#L58) · `FieldLimit.lean`
- [`tendsto_slope_galois`](../MMField/FieldLimit.lean#L91) · `FieldLimit.lean`

## 10. Когда орбита возвращается / When an orbit returns

- [`rank_finite_two`](../MMField/FiniteRemainder.lean#L52) · `FiniteRemainder.lean`
- [`rank_finite_many`](../MMField/FiniteRemainder.lean#L57) · `FiniteRemainder.lean`
- [`rank_finite_long`](../MMField/LongSide.lean#L74) · `LongSide.lean`
- [`slope_finite_excess`](../MMField/FixedGap.lean#L98) · `FixedGap.lean`
- [`HasFormula.detects`](../MMField/FrobeniusReturn.lean#L109) · `FrobeniusReturn.lean`
- [`Core.single_direction`](../MMField/SingleDirection.lean#L105) · `SingleDirection.lean`
- [`Core.movement`](../MMField/Defect.lean#L78) · `Defect.lean`
- [`Normal.finite_four`](../MMField/Orbit.lean#L86) · `Orbit.lean`
- [`Normal.finite_three`](../MMField/Orbit.lean#L112) · `Orbit.lean`

## 11. Откуда берётся показатель / Where the exponent comes from

- [`rank_sharp_bounds`](../MMField/SharpPower.lean#L78) · `SharpPower.lean`
- [`rank_sharp_infinite`](../MMField/SharpPower.lean#L94) · `SharpPower.lean`
- [`rank_remainder_upper`](../MMField/RemainderUpper.lean#L138) · `RemainderUpper.lean`
- [`power_bound_all`](../MMField/SharpPower.lean#L51) · `SharpPower.lean`
- [`PowerBound.extract`](../MMField/PowerLimit.lean#L22) · `PowerLimit.lean`

## 12. Значения и первые производные / Values and first derivatives

- [`Jets.growth_of_maps`](../MMField/JetGrowth.lean#L101) · `JetGrowth.lean`
- [`Jets.expansion`](../MMField/JetExpansion.lean#L76) · `JetExpansion.lean`
- [`Jets.box_relation`](../MMField/Vanishing.lean#L117) · `Vanishing.lean`
- [`Jets.detector`](../MMField/RationalJet.lean#L56) · `RationalJet.lean`
- [`Jets.test_mem`](../MMField/JetTest.lean#L98) · `JetTest.lean`
- [`Jets.test_dimension`](../MMField/JetExpansion.lean#L49) · `JetExpansion.lean`

## 13. Как получить все направления / Recovering all directions

- [`Chart.positive`](../MMField/PositiveSlots.lean#L106) · `PositiveSlots.lean`
- [`Chart.P_action`](../MMField/AllSlots.lean#L59) · `AllSlots.lean`
- [`Chart.R_symm`](../MMField/AllSlots.lean#L89) · `AllSlots.lean`
- [`Chart.jets_joint`](../MMField/ChartJets.lean#L57) · `ChartJets.lean`

## 14. Сколько условий приходится наложить / Counting the constraints

- [`Core.three_bounds`](../MMField/DefectBounds.lean#L103) · `DefectBounds.lean`
- [`Core.two_bounds`](../MMField/DefectBounds.lean#L125) · `DefectBounds.lean`
- [`rank_power_bound`](../MMField/Power.lean#L26) · `Power.lean`
- [`HasFormula.power_budget`](../MMField/PowerBudget.lean#L77) · `PowerBudget.lean`
- [`HasFormula.square_budget`](../MMField/SquareBudget.lean#L63) · `SquareBudget.lean`
- [`Chart.square_complete`](../MMField/SquareFull.lean#L58) · `SquareFull.lean`

## 15. Когда внутренних координат всего две / When there are only two inner coordinates

- [`Pencil.shift`](../MMField/PencilShift.lean#L45) · `PencilShift.lean`
- [`Pencil.shift_minor`](../MMField/PencilShift.lean#L86) · `PencilShift.lean`
- [`OnLarge.specialize`](../MMField/RankPencil.lean#L53) · `RankPencil.lean`
- [`Pencil.peel`](../MMField/PencilPeel.lean#L39) · `PencilPeel.lean`
- [`Pencil.chain`](../MMField/PencilCoefficients.lean#L68) · `PencilCoefficients.lean`
- [`Pencil.fill`](../MMField/PencilCoefficients.lean#L20) · `PencilCoefficients.lean`

## 16. Восстановление недостающих действий / Recovering the missing actions

- [`Pencil.Frame.TU`](../MMField/PencilCommute.lean#L101) · `PencilCommute.lean`
- [`Pencil.Frame.cancelU`](../MMField/PencilCancel.lean#L46) · `PencilCancel.lean`
- [`Pencil.Frame.joint`](../MMField/PencilTable.lean#L96) · `PencilTable.lean`
- [`Pencil.budget`](../MMField/PencilGrowth.lean#L78) · `PencilGrowth.lean`

## 17. Четыре строки и двенадцать сдвигов / Four rows and twelve shifts

- [`Pencil.common_bound`](../MMField/MinorBound.lean#L58) · `MinorBound.lean`
- [`rank_full_four`](../MMField/MinorBound.lean#L82) · `MinorBound.lean`
- [`Pencil.full_bound`](../MMField/FullDecoder.lean#L63) · `FullDecoder.lean`
- [`Pencil.initial_bound`](../MMField/MinorSupport.lean#L110) · `MinorSupport.lean`
- [`Pencil.track_bound`](../MMField/MinorTrack.lean#L86) · `MinorTrack.lean`
- [`Pencil.lifted`](../MMField/MinorChange.lean#L105) · `MinorChange.lean`
- [`Pencil.obs_independent`](../MMField/MinorObservations.lean#L66) · `MinorObservations.lean`
- [`double_roots`](../MMField/DoubleRoots.lean#L23) · `DoubleRoots.lean`

## 18. Что означает точность показателя / What sharpness means

- [`rank_remainder_lower`](../MMField/Power.lean#L34) · `Power.lean`
- [`rank_two_sharp`](../MMField/SharpPower.lean#L27) · `SharpPower.lean`
- [`rank_uniform_sharp`](../MMField/BestExponent.lean#L28) · `BestExponent.lean`
- [`uniform_exponent_iff`](../MMField/BestExponent.lean#L65) · `BestExponent.lean`
- [`log_excess_finite`](../MMField/ChangingFields.lean#L63) · `ChangingFields.lean`
- [`log_excess_uniform`](../MMField/ChangingFields.lean#L39) · `ChangingFields.lean`

## 19. Границы результата и источники / Scope and references

- [`rank_fixed_gap`](../MMField/FixedGap.lean#L72) · `FixedGap.lean`
- [`fixed_pair_uniform`](../MMField/FixedGap.lean#L84) · `FixedGap.lean`

## Внешний пример / External example

[Justus42/matmul-rank-n2m · MatMulRank.rank_16, MatMulRank.limit_bounds](https://github.com/Justus42/matmul-rank-n2m/blob/3ec4ac620603c2f5143c1fea20c5d726b20598fb/lean/MatMulRank/SolutionPappus.lean)

[Дополнительные подсчёты / Detailed estimates](../ExplicitBounds.md) · [Формулировки / Statements](../Audit.lean) · [Проверка / Verification](../PROOFS.md)


## 20. Сравнение с другими работами / Comparison with prior work

- [Запись о паре (3,2) / Registry entry for (3,2)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000056&version=1)
- [Конечные поля, две внутренние координаты / Finite fields, two inner coordinates](https://github.com/Justus42/matmul-rank-n2m/blob/b8176e056a7cb7b63ba7fe602979ab104ae924f0/erkundung/n2n/chatgpt-produktvariante.md)
- [Черновик для (3,3) / Draft for (3,3)](https://github.com/Justus42/matmul-rank-n2m/blob/b8176e056a7cb7b63ba7fe602979ab104ae924f0/erkundung/chatgpt-dimension-drei-gesamtbericht.md)
- [Черновик для общих размеров / Draft for general dimensions](https://github.com/Justus42/matmul-rank-n2m/blob/b8176e056a7cb7b63ba7fe602979ab104ae924f0/erkundung/format-npm/chatgpt-stapleton-plus-eins.md)
