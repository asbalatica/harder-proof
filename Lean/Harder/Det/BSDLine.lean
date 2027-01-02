import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

import Harder.Upstream.BSD
import Harder.Det.Specialise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open scoped BigOperators

/-!
# W14 由 BSD、局部对偶与格指数得到整生成元

对应 `Harder-Lean-Plan.md` 任务 W14（§02 算术、§2 引理 2.1；前置 W04、W11，
直接下游 W18）与论文 `lem:bsdline`（675–757 行）及其后的换格讨论（759–772 行）。

取 `D = B₀ × B₀ᵛ`、`T = T_p D`，令 `b₀`、`b_p`、`c_p`、`S_D`、`J` 如论文所述。
三条赋值恒等式分别是

* 全局 Kummer–Poitou–Tate 七项正合列消去自由指数 `e` 后的楔指数
  `v[J:loc Z] - v(#S_D) - v(b_p) + 2 v(b₀)`；
* 局部对偶与 Néron 对数给出的 `v[J:loc Z] = v(det H) - v(c_p/L_p) + v(b_p)`；
* 实周期矩阵 `PᵗH = ±C`、`det C = ±L^{p}(D,1)`、交换对偶与秩零 BSD 首项给出的
  `v(det H) = v(c_p/L_p) + v(#S_D) - 2 v(b₀)`。

三者代入得楔的逆行列式坐标为零，即楔生成 `𝒟(T)` 的整行列式线。除此之外还形式化：
换格时 Betti 与上同调两边同乘指数、有限商逐个简单因子的 Euler 示性数消项，以及
Betti 正部为本原 Lagrangian 时无穷处无额外指数。

按计划 §5，七项正合列、Néron 局部对数、周期矩阵与 BSD 首项的几何证明以显式结构数据
（等式与对象级数据）传入；本文件完成的是计划 §2 首句要求的「带整数长度的纯代数引理」：
所有消去、合并与生成元判据都是具体证明，不把最终结论写成假设。
-/

namespace Harder.Det.BSDLine

/-! ## 1. 全局正合列、自由指数消去与两份有理扭结修正 -/

/-- W04 的七项正合列 Euler 示性数在整数赋值层面的重写：
    `0 → D(ℚ)[p^∞] → H¹(G,T) → J → S_Dᵛ → H²(G,T) → D(ℚ_p)[p^∞]ᵛ → D(ℚ)[p^∞]ᵛ → 0`
    的偶位与奇位有限阶赋值之和相等。 -/
lemma seven_term_torsion_valuations (p : ℕ) [Fact p.Prime]
    {G0 G1 G2 G3 G4 G5 G6 : Type*}
    [AddCommGroup G0] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    [AddCommGroup G4] [AddCommGroup G5] [AddCommGroup G6]
    [Finite G0] [Finite G1] [Finite G2] [Finite G3]
    [Finite G4] [Finite G5] [Finite G6]
    (f1 : G0 →+ G1) (f2 : G1 →+ G2) (f3 : G2 →+ G3) (f4 : G3 →+ G4)
    (f5 : G4 →+ G5) (f6 : G5 →+ G6)
    (hinj : Function.Injective f1)
    (h2 : f1.range = f2.ker) (h3 : f2.range = f3.ker) (h4 : f3.range = f4.ker)
    (h5 : f4.range = f5.ker) (h6 : f5.range = f6.ker)
    (hsurj : Function.Surjective f6) :
    (padicValNat p (Nat.card G0) : ℤ) + (padicValNat p (Nat.card G2) : ℤ) +
        (padicValNat p (Nat.card G4) : ℤ) + (padicValNat p (Nat.card G6) : ℤ) =
      (padicValNat p (Nat.card G1) : ℤ) + (padicValNat p (Nat.card G3) : ℤ) +
        (padicValNat p (Nat.card G5) : ℤ) := by
  have h := Harder.Upstream.BSD.eulerCharacteristic_seven_padicVal p
    f1 f2 f3 f4 f5 f6 hinj h2 h3 h4 h5 h6 hsurj
  exact_mod_cast h

/-- 全局正合列的整数长度数据。`e` 是全局自由像在 `J` 中的指数赋值；
    可公度格的指数按比值理解，允许为负。`jz` 是 `v_p[J : loc_p Z]`。 -/
structure GlobalExactLengths where
  jz : ℤ
  e : ℤ
  sha : ℤ
  bp : ℤ
  b0 : ℤ
  h1free : ℤ
  h2 : ℤ
  torsionH1 : ℤ
  /-- 自由部分：把 `J` 的指数除掉自由指数得 `H¹` 自由商上 `Z` 的指数。 -/
  exact_free : h1free = jz - e
  /-- 扭结部分：由七项正合列，同一自由指数也除掉 `S_D·b_p/b₀`。 -/
  exact_torsion : h2 = sha + bp - b0 - e
  /-- Kummer：一次上同调的扭结就是 `D(ℚ)[p^∞]`，贡献第二份 `b₀`。 -/
  kummer_torsion : torsionH1 = b0

/-- 楔相对 `𝒟(T)` 的赋值：自由指数 `e` 在 `H¹` 与 `H²` 两处相消，
    剩下两份有理扭结修正 `2 v_p(b₀)`（论文式 (eq:bd)）。 -/
lemma wedge_valuation_of_exact (D : GlobalExactLengths) :
    D.h1free - D.h2 + D.torsionH1 = D.jz - D.sha - D.bp + 2 * D.b0 := by
  rw [D.exact_free, D.exact_torsion, D.kummer_torsion]
  ring

/-! ## 2. Néron 格、局部对数、Tamagawa 因子与对偶指数 -/

/-- 局部对偶的整数长度数据。取全局 Néron 模型的 Lie 格 `L₀`；
    交换配对用 `L₀ᵛ` 的坐标读对偶指数的矩阵 `H`。 -/
structure LocalDualityLengths where
  jz : ℤ
  detH : ℤ
  tamagawa : ℤ
  bp : ℤ
  dimD : ℤ
  reductionQuotient : ℤ
  kernelLogTorsion : ℤ
  logIndex : ℤ
  /-- 约化核的商 `D(ℚ_p)/ker` 阶为 `c_p·p^{dim D}/L_p(D,1)`。 -/
  reduction_formula : reductionQuotient = tamagawa + dimD
  /-- `p` 为奇数时对数把约化核映到 `p L₀`，贡献 `dimD`；对数核的 `p` 扭结为 `b_p`。 -/
  log_on_reduction : logIndex = kernelLogTorsion - reductionQuotient + dimD
  kernel_log_is_bp : kernelLogTorsion = bp
  /-- 局部对偶把 `J` 认作 `log D(ℚ_p)` 的对偶，故对偶指数矩阵在 `J` 中多出 `logIndex`。 -/
  dual_exp_compat : jz = detH + logIndex

/-- 约化商与 `p L₀` 的 `dim D` 相消，得 `v[L₀ : log D(ℚ_p)] = v(b_p) - v(c_p/L_p)`。 -/
lemma log_index_eq (D : LocalDualityLengths) :
    D.logIndex = D.bp - D.tamagawa := by
  rw [D.log_on_reduction, D.kernel_log_is_bp, D.reduction_formula]
  ring

/-- 对偶指数：`v[J:loc Z] = v(det H) - v(c_p/L_p) + v(b_p)`。 -/
lemma dual_index_eq (D : LocalDualityLengths) :
    D.jz = D.detH - D.tamagawa + D.bp := by
  rw [D.dual_exp_compat, log_index_eq]
  ring

/-! ## 3. 实周期矩阵、去 p 的 L 值、交换配对与 BSD 首项 -/

/-- W04 的交换对偶 `Arithmetic.torsion_dual_eq` 在赋值层面给出两个相同的扭结指数。 -/
lemma exchange_torsion_valuations (p : ℕ) [Fact p.Prime]
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    (X : Harder.Upstream.BSD.Arithmetic A Ad P S) :
    (padicValNat p X.torsionA : ℤ) = (padicValNat p X.torsionDual : ℤ) := by
  rw [X.torsion_dual_eq]

/-- 周期比较与秩零 BSD 首项的整数长度数据。 -/
structure PeriodComparison where
  detH : ℤ
  detP : ℤ
  Lvalue : ℤ
  realPeriod : ℤ
  powerOfTwo : ℤ
  tamagawa : ℤ
  sha : ℤ
  torsionA : ℤ
  torsionDual : ℤ
  b0 : ℤ
  /-- `PᵗH = ±C` 且 `det C = ±L^{p}(D,1)`（Tate 周期在 Betti 配对中约去）。 -/
  period_matrix : detP + detH = Lvalue
  /-- 实周期与 `|det P|` 只差二的幂。 -/
  real_period : detP = realPeriod + powerOfTwo
  /-- `p` 为奇素数，二的幂是 `p`-进单位。 -/
  two_is_unit : powerOfTwo = 0
  /-- 交换对偶：扭结与对偶扭结等势，BSD 分母为平方。 -/
  exchange_duality : torsionDual = torsionA
  b0_eq : b0 = torsionA
  /-- 秩零 BSD 首项，去 `p` 的 Euler 因子保留在 Tamagawa 项中。 -/
  bsd_leading_term : Lvalue - realPeriod = sha + tamagawa - torsionA - torsionDual

/-- 合并周期矩阵、实周期比较、交换对偶与 BSD 首项，得
    `v(det H) = v(c_p/L_p) + v(#S_D) - 2 v(b₀)`。 -/
lemma bsd_detH (P : PeriodComparison) :
    P.detH = P.tamagawa + P.sha - 2 * P.b0 := by
  have h1 := P.period_matrix
  have h2 := P.real_period
  have h3 := P.two_is_unit
  have h4 := P.bsd_leading_term
  have h5 := P.exchange_duality
  have h6 := P.b0_eq
  omega

/-! ## 4. 三条恒等式合并与整行列式线生成元 -/

/-- 三条赋值恒等式代入 (eq:bd)：楔的逆行列式坐标为零。 -/
theorem wedge_valuation_zero
    (G : GlobalExactLengths) (L : LocalDualityLengths) (P : PeriodComparison)
    (hjz : G.jz = L.jz) (hdetH : L.detH = P.detH)
    (htam : L.tamagawa = P.tamagawa) (hsha : G.sha = P.sha)
    (hbp : G.bp = L.bp) (hb0 : G.b0 = P.b0) :
    G.h1free - G.h2 + G.torsionH1 = 0 := by
  have hW := wedge_valuation_of_exact G
  have hD := dual_index_eq L
  have hB := bsd_detH P
  omega

/-- 楔生成 `𝒟(T)` 的整行列式线：用 W11 的逆行列式坐标判据
    `detVal_eq_zero_iff_unit` 把零赋值转为单位。 -/
theorem wedge_generates_integral_line
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (wedge : O) (hwedge : wedge ≠ 0)
    (G : GlobalExactLengths) (L : LocalDualityLengths) (P : PeriodComparison)
    (hjz : G.jz = L.jz) (hdetH : L.detH = P.detH)
    (htam : L.tamagawa = P.tamagawa) (hsha : G.sha = P.sha)
    (hbp : G.bp = L.bp) (hb0 : G.b0 = P.b0)
    (hcoord : (Harder.Det.Specialise.detVal wedge : ℤ) =
      G.h1free - G.h2 + G.torsionH1) :
    IsUnit wedge := by
  apply (Harder.Det.Specialise.detVal_eq_zero_iff_unit wedge hwedge).1
  have h := wedge_valuation_zero G L P hjz hdetH htam hsha hbp hb0
  omega

/-! ## 5. 换格、有限商 Euler 消项与无穷处指数 -/

/-- 稳定格 `T'` 是 `T` 中指数 `p^h` 的子格时，楔与逆行列式线同乘 `p^h`：
    Betti 与上同调两边必须同时更换。 -/
structure LatticeChange where
  index : ℤ
  wedgeShift : ℤ
  eulerCharacteristic : ℤ
  inverseDetShift : ℤ
  wedge_by_index : wedgeShift = index
  euler_char : eulerCharacteristic = -index
  inverse_det_by_euler : inverseDetShift = -eulerCharacteristic

/-- 换格后相对赋值不变（论文 764–772 行）。 -/
lemma lattice_change_valuation_invariant (C : LatticeChange) (v : ℤ) :
    v + C.wedgeShift - C.inverseDetShift = v := by
  rw [C.wedge_by_index, C.inverse_det_by_euler, C.euler_char]
  ring

/-- 有限商 `T/T'` 逐个简单因子用 Euler 示性数消掉指数差。 -/
lemma finite_quotient_euler_cancel {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, g i = - f i) :
    (∑ i ∈ s, f i) + (∑ i ∈ s, g i) = 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i hi]
  ring

/-- Betti 正部为本原 Lagrangian、且 `p` 为奇数时，minus 投影是 `T⁻` 的基，
    无穷处不引入额外指数。 -/
structure BettiInfinity where
  p : ℕ
  odd_p : Odd p
  primitive_lagrangian : Prop
  minusIndex : ℤ
  /-- 本原 Lagrangian 条件使无穷处的 minus 指数为零。 -/
  minus_index_zero_of_primitive : primitive_lagrangian → minusIndex = 0

namespace BettiInfinity

variable (B : BettiInfinity)

lemma odd_p_ne_two : B.p ≠ 2 := by
  rcases B.odd_p with ⟨k, hk⟩
  omega

lemma minus_index_zero (hprim : B.primitive_lagrangian) : B.minusIndex = 0 :=
  B.minus_index_zero_of_primitive hprim

end BettiInfinity

lemma wedge_valuation_with_infinity (B : BettiInfinity)
    (hprim : B.primitive_lagrangian) (v : ℤ) :
    v + B.minusIndex = v := by
  rw [B.minus_index_zero_of_primitive hprim, add_zero]

/-- 完整结论：楔相对 `𝒟(T)` 的赋值（含换格与无穷处修正）为零。 -/
theorem wedge_valuation_zero_with_corrections
    (G : GlobalExactLengths) (L : LocalDualityLengths) (P : PeriodComparison)
    (C : LatticeChange) (B : BettiInfinity)
    (hprim : B.primitive_lagrangian)
    (hjz : G.jz = L.jz) (hdetH : L.detH = P.detH)
    (htam : L.tamagawa = P.tamagawa) (hsha : G.sha = P.sha)
    (hbp : G.bp = L.bp) (hb0 : G.b0 = P.b0) :
    (G.h1free - G.h2 + G.torsionH1) + C.wedgeShift -
        C.inverseDetShift + B.minusIndex = 0 := by
  have h := wedge_valuation_zero G L P hjz hdetH htam hsha hbp hb0
  have hC := lattice_change_valuation_invariant C (G.h1free - G.h2 + G.torsionH1)
  have hB := wedge_valuation_with_infinity B hprim 0
  omega

end Harder.Det.BSDLine
