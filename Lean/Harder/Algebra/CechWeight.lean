import Harder.Algebra.CechWeight.Koszul
import Harder.Algebra.CechWeight.Cech
import Harder.Algebra.CechWeight.WeightBound
import Harder.Algebra.CechWeight.Support
import Harder.Algebra.CechWeight.Freeness

/-! # Z03: 逐权 Čech、Koszul 与有限自由判据

本入口汇总 Z03 的五部分结论。设 `R` 为交换环，`ι` 为有限变量集（取线性序以定义位置符号），
`w : ι → ℤ` 为变量权，`A = MvPowerSeries ι R`。

1. `invSubmonoid S`、`Laurent S`、`expOf`、`psExt`、`laurentCoeff`：对 `S` 中变量的单项式局部化，
   Laurent 分式在整数指数处的系数 `mk F s ↦ psExt F (β + expOf s)`，良定义性直接由局部化等值关系验证。
   `projLaurent` 是 Z01 的逐权投影在 `Laurent S` 上的实例，`laurentIncl` 是分母扩大时的典范包含。
2. `cechTerm R S p`、`cechD`：坐标 Čech 复形，`cechD_cechD` 给出 `d² = 0`，
   `projLaurent_cechD` 给出逐权基变换（投影与微分交换），`projLaurent_laurentIncl` 给出投影与包含交换，
   `cechTermFreeEquiv` 给出自由模上的同基比较，`cechTerm_subsingleton` 给出总次数有界。
3. `mono`、`koszulD`、`koszulD_koszulD`、`projK`、`projK_koszulD`：单项式与带权 Koszul 复形，
   Koszul 符号与外幂基的权移 `γ ↦ γ - wt(e_S)`。
4. `intWeight`、`intWeight_le_neg_support`、`neg_support_le_intWeight`：Čech 局部化中每个反转变量的指数
   有下界（`laurentCoeff_mk_of_lt`），`a` 侧（非负权）与 `b` 侧（非正权）的权界，以及计入 Koszul 向量后的
   合计权（≤ 0 / ≥ 2）。
5. `topBoundaries`、`topLocalCohomology`、`cechTopD`、`range_cechTopD`：`S` 处的顶次局部上同调，
   其边界恰是 Čech 微分在顶次前的像；单项式描述 `mem_topBoundaries_iff`（边界 = 在所有 `S`-指数
   严格负处系数为零的元素）；`topCoeff`、`projTop`、`topCoeff_projTop` 给出商上的系数与权分次；
   `projTop_eq_zero_of_gt`、`projTop_eq_zero_of_lt` 及 `projTop_weightOne_eq_zero`、`projTop_weightOne_eq_zero'`
   证明两侧的权 1 分量为零（支集计算）。
6. `torOne`、`free_of_torOne_eq_bot`：一阶 Tor 作为 `k ⊗ f` 的核，局部环上 Tor 消失推出自由；
   `free_of_weightOne_vanishing` 是逐权上同调消失到自由性的共用接口。
7. `KoszulWeightOneVanishing`：带支撑复形的 Mayer–Vietoris 本身未证明，只以接口假设的形式陈述
   （Koszul 复形在权 1 的负一次上同调消失），`lowest_supported_degree` 记录有界总次数估计。
-/
