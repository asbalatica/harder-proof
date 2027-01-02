import Harder.Torus.Detect.Alternative
import Harder.Torus.Detect.Rational
import Harder.Torus.Detect.Nilpotent

/-!
# Z09 · 环面闭轨道、非约化支撑与表示重构

入口文件，汇总 `Harder/Torus/Detect/` 下的三个模块：

* `Harder.Torus.Detect.Alternative`：实系数的 Stiemke 与 Gordan 二择一
  （`strict_alternative`、`stiemke_iff`、`gordan_real`）。
* `Harder.Torus.Detect.Rational`：有理核中有理点稠密（`exists_rat_mem_open_of_mem_ker`），
  ℚ 与 ℤ 系数的二择一（`gordan_rat`、`stiemke_rat`、`gordan_int`、`stiemke_int`），
  以及权锥判据 `weightCone_criterion`。
* `Harder.Torus.Detect.Nilpotent`：Krull 交定理的忠实检测、零化子与局部化非零、
  幂零加厚；有限商中分次分支由平衡单项式重构（`gradedPiece_map_eq_span`、
  `linearIndependent_monomial_quotient`、`exists_quotientBasis`）。
-/
