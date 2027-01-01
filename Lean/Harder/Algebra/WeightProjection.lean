import Harder.Algebra.WeightProjection.Basic
import Harder.Algebra.WeightProjection.Ideal
import Harder.Algebra.WeightProjection.Localization
import Harder.Algebra.WeightProjection.Exactness

/-! # Z01: 逐权投影、齐次商与齐次分母局部化

本入口汇总 Z01 的四部分结论。设 `ι` 为有限变量集，`Γ` 为加法群（取 `ℤ` 或 `ℤ × ℤ`），
`χ : ι → Γ` 为带符号的权表，`R` 为交换环（允许零因子），`A = MvPowerSeries ι R`。

1. `Harder.monoWeight`、`Harder.projWeight`：单项式的权与逐系数的逐权投影。
   `projWeight_idem`、`projWeight_orthogonal`、`projWeight_add`、`projWeight_smul` 给出幂等、
   两两正交与 `R`-线性；`eq_of_projWeight_eq` 按所有权检测相等。
   `IsHomogeneousWeight` 刻画齐次元素，齐次元素对乘法封闭且权相加。
2. `projWeight_mul_left`、`projWeight_mul_right`：齐次因子的卷积权移
   `pr_γ (f * g) = f * pr_{γ - δ} g`（`f` 齐次权 `δ`），对每个系数只需对有限集
   `Finsupp.antidiagonal` 求和。
3. `projWeight_mem_ideal_span`、`projWeight_mem_ideal_span_finset`：齐次生成（特别地有限齐次生成）
   的理想在所有权投影下稳定；`projWeightQuotient`、`projWeightQuotientSpan` 给出商环上的
   诱导 `R`-线性投影，与商映射交换并保持幂等、正交。
4. `projLocalization`：齐次分母局部化上的投影，分子取权 `γ + σ s`，分母不变，用局部化等值关系
   证明良定义，允许零因子；`projLocalization_common_denominator` 给出共同分母与一致的负指数下界；
   `monomialDenominators`、`monomialWeight`、`projMonomialLocalization` 处理单项式分母。
   `exists_homogeneous_weight_preimage` 及其自由模实例 `exists_homogeneous_preimage_vec`、
   `exists_homogeneous_preimage_locVec` 证明逐权正合：循环的权 `γ` 分量仍是循环，
   且有权 `γ` 的齐次原像。

本文件不断言完备环是各权空间的代数直和，也不在所有权上作无限求和。
-/
