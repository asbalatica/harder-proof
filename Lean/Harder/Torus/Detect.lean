import Harder.Torus.Detect.Alternative
import Harder.Torus.Detect.Rational
import Harder.Torus.Detect.Nilpotent

/-!
# Z09 · 环面闭轨道、非约化支撑与表示重构

入口文件，汇总 `Harder/Torus/Detect/` 下的三个模块（论文 §8.4"不能丢失幂零方向"与 §6.9 的
权锥部分）：

* `Harder.Torus.Detect.Alternative`：实系数的 Stiemke 与 Gordan 二择一
  （`strict_alternative`、`stiemke_iff`、`gordan_real`）。
* `Harder.Torus.Detect.Rational`：有理核中有理点稠密（`exists_rat_mem_open_of_mem_ker`），
  ℚ 与 ℤ 系数的二择一（`gordan_rat`、`stiemke_rat`、`gordan_int`、`stiemke_int`），
  以及权锥判据 `weightCone_criterion`。
* `Harder.Torus.Detect.Nilpotent`：Krull 交定理的忠实检测、零化子与局部化非零、
  幂零加厚；有限商中分次分支由平衡单项式重构（`gradedPiece_map_eq_span`、
  `linearIndependent_monomial_quotient`、`exists_quotientBasis`）。

## 与论文的对应

权的指标集 `ι`（活跃坐标）与环面的秩 `κ` 都是抽象有限集；权 `w : ι → (κ → ℤ)` 把每个活跃坐标
送到其特征向量，`pairingZ (w i) dir` 是权与一参数子群 `dir : κ → ℤ` 的配对。
§8.4 的"所有赋值可同时调正"即 `weightCone_criterion` 的右支，"平衡单项式"即左支的非零非负
整系数权关系（权为 `0` 的单项式）。闭轨道取为原点，其理想为 `MvPolynomial.idealOfVars`，
幂零邻域即 `A ⧸ J^{n+1}`。

## 接续起点（下游 Z24、Z32、Z34）

* 零权支撑点（Z24）：取 `χ = 0`，`gradedPiece k w 0` 由平衡单项式张成；调用
  `stiemke_int`/`gordan_int`（κ 的秩由具体权系统给出）判定支撑是否为空，用
  `mem_gradedPiece_mul` 把单项式相乘。级数求值的收敛性目前只对幂零元给出
  （`sum_range_eq_of_pow_eq_zero`、`prod_eq_zero_of_mem_of_pow_eq_bot`），解析收敛仍是输入。
* Artin 邻域中的支撑检测（Z32）：`exists_notMem_pow_of_ne_zero`、`exists_notMem_smul_pow_of_ne_zero`
  与 `localizedModule_mk_ne_zero_of_annihilator_le` 说明非零齐次元在某个有限阶邻域
  `A ⧸ J^{n+1}` 及素理想局部化中仍非零；排除"仅在约化点消失"时用
  `notMem_pow_idealOfVars_of_support_degreeLE`。
* 权 `2e₁` 的边映射（Z34）：`weightCone_criterion` 与 `gordan_int` 对任意有限权系统适用，
  令 `ι`、`κ` 为实际权系统即可；尚需把论文中的具体权系统识别为 `w : ι → (κ → ℤ)`。

仍需落实的输入：论文中具体权系统与本文件抽象权 `w` 的识别；有限零权代数到多项式环的商映射
（本文件只处理原点理想的幂 `J^{n+1}` 给出的有限商）；矩阵级数的解析收敛。
-/
