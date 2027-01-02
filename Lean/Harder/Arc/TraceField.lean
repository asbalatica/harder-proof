import Harder.Arc.TraceField.Euler
import Harder.Arc.TraceField.Adjoint
import Harder.Arc.TraceField.Projection

/-!
# Z07 · Pink 迹域、连续导数与投影

* `Harder.Arc.TraceField.Euler`：等特征局部域 `k₀⟦Xˣ⟧` 上的欧拉导子 `∂ = X d/dX`（`eulerFun`），
  系数公式、无赋值损失、特征 `p` 下的核、任意导子在 `X` 的幂上的倍性、可分延拓的唯一性。
* `Harder.Arc.TraceField.Adjoint`：伴随迹域 `adjointTraceField`、Pink 开像模型的代数内容
  `PinkOpenImage`、`ad` 的等变性与单射性、`End(W)` 上的逐项导子 `endDeriv`、对数导数余循环
  `logDeriv` 及非零检测（上边界 ⇒ 全部伴随迹被消灭）。
* `Harder.Arc.TraceField.Projection`：迹配对、到 `ad W` 的正交投影 `projAd`（等变）、投影余循环
  `projLogDeriv`。
-/
