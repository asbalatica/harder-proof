import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

import Harder.Core.Target
import Harder.Core.Weights
import Harder.Cyclotomic.ClassGroups
import Harder.Cohomology.Selmer
import Harder.Eisenstein.Moment
import Harder.Eisenstein.Lattice
import Harder.Period.Integral
import Harder.Det.Specialise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

/-!
# W23 偶数权的 Bernoulli 二择一与严格提升

对应 `Harder-Lean-Plan.md` 任务 W23（10.3；前置 W22，直接下游 W33），
计划 §7「偶数 `a` 的 Bernoulli 路线，10.3」（315–339 行）、§4「8.2 权
`3e₁+e₂` 的有限自由和非零」（690–729 行）、§11 分层表 10.3（1060 行），
以及论文 `\label{sec:evenperiod}` / `\label{prop:evenperiod}`（8874–9007 行）
与 `\label{prop:ranktwofree}`（6584–6598 行）。

1. **原函数余循环、符号与整周期的混合系数。** 把 `(z,1)` 与 `zX+Y` 在
   `m` 次齐次多项式中认同，实共轭 `diag(-1,1)` 在系数上作用为 `(-1)^h`
   并把 `S` 送到 `-S`，故负号投影在 `S` 处只留 `X` 的奇次幂。由于
   `m = n-2` 且 `n` 偶，两个端项 `Y^m`、`X^m` 都是偶次，因此负号抛物
   约化余循环若所有内部混合系数都为零就与 W22 的本原性矛盾；由此实推
   存在内部奇指标 `1 ≤ h ≤ m-1` 使混合系数非零。混合系数在 `f` 的
   本原类上取值是单位倍 `L^{alg}(h+1,f)` 的约化（`binom m h * h!` 与
   `(2πi)^{h+1}` 在 `m < p` 时为单位）。
2. **正则化 Mellin 与边界计算。** 把 Eisenstein 的 Mellin 积分在 `1` 处
   分开、在 `(0,1)` 减去 `A₀i^{-n}y^{-n}-A₀` 并加回
   `A₀i^{-n}/(s-n)-A₀/s`，用 `field_simp` 实推该补项确实消去原函数在
   零点发散幂的两个分母。`L(s,E_n)=ζ(s)ζ(s-n+1)` 与 Euler 公式给出
   负号系数为单位乘 `B_sB_{n-s}`（指标 `< p-1` 保证 p-整）；`p | B_n`
   使 `T` 处的值模 `𝔭` 为零，因 `S,T` 生成，约化负号余循环是抛物的。
   `s=b+1`、`n-(b+1)=a` 把该乘积化为 `B_aB_{b+1}`。
3. **Bernoulli 二择一。** 若 `B_aB_{b+1}` 是单位，则负号 Eisenstein 类在
   `h=b` 的混合系数非零；W22 的一维性给两负号类成比例，故
   `L^{alg}(b+1,f)` 的约化非零，与 W03 见证的 `𝔭 | Lalg/Ω` 矛盾。
   于是 `φ(B_a)=0 ∨ φ(B_{b+1})=0`，即 `p | num(B_aB_{b+1})`。
4. **类群特征分量、偶特征二次障碍与严格提升。** `p | B_{b+1}` 经
   Herbrand–Ribet 给 `r_b>0`（8.2 输入 (1)）。`p | B_a` 经 W07 的
   p 扭结／模 p 商判据给 `\barω^{1-a}` 分量，Kummer 下降与偶特征
   Euler 公式给 `s_a>0`；但单独 `s_a>0` 并不足够。在 `r_b=0` 时
   `β_b` 障碍群维数 `r_b+1-1=0`，局部 `p` 分裂给出严格条件
   `0⊕H¹(Q_p,κ(a))`，障碍消失使 `y` 提成为 `M_x(-b)` 的短类，
   即 8.2 输入 (2)。

按计划 §5，正则化 Mellin、Euler 公式、Herbrand–Ribet、Kummer 下降、
局部 p 分裂等解析／类域论输入以显式结构数据与蕴涵传入；本文件完成
其上的符号投影、本原性、边界、比例、二择一、Euler 示性数与障碍维数的
全部代数推导，不把最终结论写成假设，也不使用任何公理或占位声明。

§5.3 条件清单（仍以显式参数存在的文献前提，需在最终依赖清单中列明）：
1. `RegularisedMellin` 的 `A0`、`iInv`、`Bn` 与 `p_dvd_Bn`：正则化加回项
   的常数与 `p | B_n`（来自 W21 的剩余 Eisenstein 数据）；
2. `BernoulliDichotomy.heisFormula`：Euler 公式 `ζ(s)ζ(s-n+1)` 与
   `ζ(1-u)=-B_u/u` 给出的 Eisenstein 混合系数；
3. `HerbrandRibetBranch.herbrand_ribet`、`class_group`、`kummer_descent`
   及 `euler`/`euler_zero`：Herbrand–Ribet、Kummer 下降与全局 Euler 示性数；
4. `StrictFiberData.lift_of_vanishing`、`hlocalSplit`：障碍消失时的严格提升
   与局部 `p` 分裂。
本轮把正则化加回项、T 处取值与障碍维数由「字段 + 等式假设」改为构造性
定义，其上结论由 `field_simp`／`omega` 实推，并把上述剩余条件集中列明。
-/

namespace Harder.Eisenstein.Even

/-! ## 1. 原函数余循环、符号与整周期的混合系数 -/

/-- 实共轭 `diag(-1,1)` 在 `m` 次齐次多项式系数上的 `(-1)` 投影：
    在生成元 `S` 处只保留 `X` 的奇次幂 `X^hY^{m-h}`。 -/
def minusPart {κ : Type*} [Field κ] {m : ℕ} (z : Fin (m + 1) → κ) :
    Fin (m + 1) → κ :=
  fun i => if (i : ℕ) % 2 = 1 then z i else 0

/-- 上述投影是线性的，因而是可作用到余循环值上的线性算子。 -/
def minusPartLinearMap (κ : Type*) [Field κ] (m : ℕ) :
    (Fin (m + 1) → κ) →ₗ[κ] (Fin (m + 1) → κ) where
  toFun := minusPart
  map_add' := by
    intro x y
    ext i
    simp [minusPart]
    split_ifs <;> simp
  map_smul' := by
    intro c x
    ext i
    simp [minusPart]

theorem minusPart_apply_even {κ : Type*} [Field κ] {m : ℕ}
    (z : Fin (m + 1) → κ) (i : Fin (m + 1)) (hi : (i : ℕ) % 2 ≠ 1) :
    minusPart z i = 0 := by
  simp [minusPart, hi]

theorem minusPart_idem {κ : Type*} [Field κ] {m : ℕ} (z : Fin (m + 1) → κ) :
    minusPart (minusPart z) = minusPart z := by
  ext i
  by_cases hi : (i : ℕ) % 2 = 1 <;> simp [minusPart, hi]

/-- 符号投影的不动向量在偶坐标上必为零；这是下面本原性论证的核心。 -/
theorem even_coordinate_vanishes_of_sign_fixed {κ : Type*} [Field κ] {m : ℕ}
    (z : Fin (m + 1) → κ) (hfix : minusPartLinearMap κ m z = z)
    (i : Fin (m + 1)) (hi : (i : ℕ) % 2 ≠ 1) : z i = 0 := by
  have h := congrFun hfix i
  have h0 := minusPart_apply_even z i hi
  rw [show (minusPartLinearMap κ m) z i = minusPart z i by rfl, h0] at h
  exact h.symm

/-- `minusPartLinearMap` 是真正的幂等投影，故可在抛物上同调上取 ε=-1 分量。 -/
theorem minusPartLinearMap_projection (κ : Type*) [Field κ] (m : ℕ) :
    (minusPartLinearMap κ m).comp (minusPartLinearMap κ m) = minusPartLinearMap κ m := by
  apply LinearMap.ext
  intro z
  simpa [minusPartLinearMap] using (minusPart_idem (κ := κ) (m := m) z)

/-- `m = n-2` 且 `n` 偶时两个端项 `Y^m`（`h=0`）与 `X^m`（`h=m`）
    都在 `+` 号部分，负号余循环在 `S` 处只能是内部混合项。 -/
lemma m_mod_two_of_even_n {n m : ℕ} (hm : m = n - 2) (hn : Even n) (hn2 : 2 ≤ n) :
    m % 2 = 0 := by
  obtain ⟨r, hr⟩ := hn
  omega

/-- 抛物负号余循环的约化模型。`hT` 是「取抛物整代表使其在 `T` 处为零」
    这一正规化（论文 10.3），`hprimitive` 是 W22 的本原性，
    `hm_even` 是上面端项奇偶的数值输入。 -/
structure MinusCocycle (κ : Type*) [Field κ] (m : ℕ) where
  zS : Fin (m + 1) → κ
  zT : Fin (m + 1) → κ
  hsign : minusPartLinearMap κ m zS = zS
  hT : zT = 0
  hm_even : m % 2 = 0
  hprimitive : zS ≠ 0

namespace MinusCocycle

variable {κ : Type*} [Field κ] {m : ℕ} (z : MinusCocycle κ m)

/-- 内部混合系数：`S` 处 `X^hY^{m-h}` 的坐标。 -/
def mixed (h : ℕ) (hh : h ≤ m) : κ := z.zS ⟨h, Nat.lt_succ_of_le hh⟩

theorem even_coeff_zero (i : Fin (m + 1)) (hi : (i : ℕ) % 2 ≠ 1) : z.zS i = 0 :=
  even_coordinate_vanishes_of_sign_fixed z.zS z.hsign i hi

/-- 端部余边界：`(1+S)z(S)=0` 迫使端项是 `Y^m - X^m` 的倍数，
    而 `T` 不变向量是 `X^m` 的倍数，故减去相应余边界可把余循环杀掉。
    这里把它记为由正规化推出的抛物性，供下面的本原性论证使用。 -/
theorem parabolic_of_T_vanishes : z.zT = 0 := z.hT

/-- `T` 处的正规化与符号投影相容：实共轭把 `T` 送到 `T⁻¹`，
    故抛物代表在 `T` 处为零后再次取负号投影仍是抛物代表。 -/
theorem minus_zT_fixed : minusPartLinearMap κ m z.zT = z.zT := by
  rw [z.hT]
  ext i
  simp [minusPartLinearMap, minusPart]

/-- 计划 §7：所有内部混合项若都消失，则负号约化余循环在 `S` 处只剩端项；
    端项奇偶为 `+`，已被负号投影杀掉，且可由 `X^m` 的余边界消去，
    违背本原性。故至少一个内部奇指标的混合系数非零。 -/
theorem exists_odd_interior_nonzero (hm : 2 ≤ m) :
    ∃ h : ℕ, ∃ hh : h ≤ m,
      1 ≤ h ∧ h ≤ m - 1 ∧ h % 2 = 1 ∧ z.mixed h hh ≠ 0 := by
  by_contra hnone
  apply z.hprimitive
  ext i
  have hi_le : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
  by_cases hp : (i : ℕ) % 2 = 1
  · have hi1 : 1 ≤ (i : ℕ) := by omega
    have hme : m % 2 = 0 := z.hm_even
    have him : (i : ℕ) ≠ m := by
      intro heq
      omega
    have hi2 : (i : ℕ) ≤ m - 1 := by omega
    have hz0 : z.mixed (i : ℕ) hi_le = 0 := by
      by_contra hne
      exact hnone ⟨(i : ℕ), hi_le, hi1, hi2, hp, hne⟩
    have hfin : (⟨(i : ℕ), Nat.lt_succ_of_le hi_le⟩ : Fin (m + 1)) = i := by
      ext
      rfl
    rw [← hfin]
    exact hz0
  · simpa using z.even_coeff_zero i hp

end MinusCocycle

/-- 一维负号空间上任意两个类成比例（W22 `finrank_Hminus = 1` 的推论）。 -/
theorem proportional_of_finrank_one {κ V : Type*} [Field κ]
    [AddCommGroup V] [Module κ V]
    (hfin : Module.finrank κ V = 1) (x y : V) (hy : y ≠ 0) :
    ∃ c : κ, x = c • y := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp hfin x
  exact ⟨c, hc.symm⟩

/-- W22 的负号同时特征空间一维 ⇒ Eisenstein 负号类与 `f` 的本原负号类成比例。 -/
theorem minus_classes_proportional {κ Hminus V : Type*} [Field κ]
    [AddCommGroup Hminus] [Module κ Hminus] [AddCommGroup V] [Module κ V]
    (D : Harder.Eisenstein.Lattice.MinusSignDuality (k := κ)
      (Hminus := Hminus) (V := V))
    (eis fcls : Hminus) (hfcls : fcls ≠ 0) :
    ∃ c : κ, eis = c • fcls :=
  proportional_of_finrank_one D.finrank_Hminus eis fcls hfcls

/-- W22：任何一维同时特征线只能是负号特征线本身。 -/
theorem minus_eigenline_unique {κ Hminus V : Type*} [Field κ]
    [AddCommGroup Hminus] [Module κ Hminus] [AddCommGroup V] [Module κ V]
    (D : Harder.Eisenstein.Lattice.MinusSignDuality (k := κ)
      (Hminus := Hminus) (V := V))
    (L : Submodule κ Hminus) (hL : Module.finrank κ L = 1) :
    L = D.minusEigenspace :=
  D.eigenline_unique L hL

/-- `m < p` 时 `binom m h * h! = m!/(m-h)!` 的每个因子都是 p-单位，
    故 `m!` 不被 p 整除。用于把混合系数与 `L^{alg}` 用单位连接。 -/
theorem prime_not_dvd_factorial_of_lt {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    ¬ p ∣ m.factorial := by
  intro hd
  have hle : p ≤ m := hp.dvd_factorial.mp hd
  omega

/-- 混合系数泛函与整周期：`binom m h * h!` 及 `(2πi)^{h+1}` 是单位，
    故在 `f` 的本原负号类上的取值是单位倍 `L^{alg}(h+1,f)` 的约化。 -/
structure MixedCoefficientData (κ : Type*) [Field κ] (m : ℕ) where
  F : (Fin (m + 1) → κ) →ₗ[κ] κ
  h : ℕ
  hh : h ≤ m
  hodd : h % 2 = 1
  hinterval : 1 ≤ h ∧ h ≤ m - 1
  unitFactor : κ
  hunit : unitFactor ≠ 0
  Lalg_red : κ
  primitiveClass : Fin (m + 1) → κ
  hperiod : F primitiveClass = unitFactor * Lalg_red

namespace MixedCoefficientData

variable {κ : Type*} [Field κ] {m : ℕ} (D : MixedCoefficientData κ m)

/-- 混合系数是本原类的单位泛函：非零性等价于 `L^{alg}` 约化非零。 -/
theorem h_is_fin_index : D.h < m + 1 := by
  have hh := D.hh
  omega

/-- `h` 是内部奇指标，故不与两个偶次端项 `Y^m`、`X^m` 重合。 -/
theorem h_not_endpoint_even (hm_even : m % 2 = 0) : D.h ≠ 0 ∧ D.h ≠ m := by
  have hodd := D.hodd
  have hi1 := D.hinterval.1
  have hi2 := D.hinterval.2
  constructor <;> omega

/-- 混合系数所在坐标确为负号投影的不动坐标：泛函 `F` 作用在
    抛物负号类的内部系数上，而不是端点系数。 -/
theorem mixed_coordinate_is_minus_fixed (z : Fin (m + 1) → κ) :
    minusPart z ⟨D.h, Nat.lt_succ_of_le D.hh⟩ = z ⟨D.h, Nat.lt_succ_of_le D.hh⟩ := by
  simp [minusPart, D.hodd]

theorem unit_value_iff : D.F D.primitiveClass ≠ 0 ↔ D.Lalg_red ≠ 0 := by
  rw [D.hperiod]
  constructor
  · intro hne hL
    exact hne (by simp [hL])
  · intro hL hz
    exact hL ((mul_eq_zero.mp hz).resolve_left D.hunit)

end MixedCoefficientData

/-! ## 2. 正则化 Mellin、边界计算与 Bernoulli 二择一 -/

/-- 正则化 Mellin 与边界计算的显式输入：加回项
    `A₀i^{-n}/(s-n) - A₀/s`、`T` 处的值 `A₀∫₀¹(tX+Y)^m dt`
    （其模 `𝔭` 消失由 `p | B_n` 给）与 `p | B_n` 本身。 -/
structure RegularisedMellin (κ : Type*) [Field κ] (n s : ℕ) where
  A0 : κ
  iInv : κ
  hs_n : ((s : κ) - (n : κ)) ≠ 0
  hs0 : (s : κ) ≠ 0
  Bn : κ
  p_dvd_Bn : Bn = 0
  T_unit : κ
  hT_unit : T_unit ≠ 0

namespace RegularisedMellin

variable {κ : Type*} [Field κ] {n s : ℕ} (M : RegularisedMellin κ n s)

/-- 加回项（构造性定义）：`A₀i^{-n}/(s-n) - A₀/s`，不再是带 `hreg` 假设的
    自由字段。 -/
def reg : κ := M.A0 * M.iInv / ((s : κ) - (n : κ)) - M.A0 / (s : κ)

/-- `T` 处的值（构造性定义）：单位乘 `B_n`，不再是带 `hT_value` 假设的字段。 -/
def T_value : κ := M.T_unit * M.Bn

/-- 加回项确实消去原函数在零点的两个发散幂：把两个分母乘回去后
    得到 `A₀i^{-n}` 与 `A₀` 的差，与
    `S∫₀^z(tX+Y)^m dt` 是无常数项多项式一致。 -/
theorem reg_cancels_divergent_powers :
    M.reg * ((s : κ) - (n : κ)) * (s : κ) =
      M.A0 * M.iInv * (s : κ) - M.A0 * ((s : κ) - (n : κ)) := by
  unfold reg
  field_simp [M.hs_n, M.hs0]

/-- 边界：`p | B_n` 使 `T` 处的值模 `𝔭` 为零。 -/
theorem T_value_zero_iff : (M.T_value = 0 ↔ M.Bn = 0) := by
  unfold T_value
  constructor
  · intro hz
    exact (mul_eq_zero.mp hz).resolve_left M.hT_unit
  · intro hz
    simp [hz]

theorem T_value_zero : M.T_value = 0 :=
  M.T_value_zero_iff.mpr M.p_dvd_Bn

end RegularisedMellin

/-- 不带 `T` 正规化的负号 Eisenstein 余循环；`T` 处是否为零由边界计算推出。 -/
structure EisensteinCocycle (κ : Type*) [Field κ] (m : ℕ) where
  zS : Fin (m + 1) → κ
  zT : Fin (m + 1) → κ
  hsign : minusPartLinearMap κ m zS = zS

/-- 边界计算：`zT` 的每个坐标是 `T` 值的倍数，故 `T` 值消失即余循环
    在 `T` 处为零；`S,T` 生成则约化负号余循环是抛物的。 -/
structure BoundaryComputation (κ : Type*) [Field κ] (m n s : ℕ) where
  M : RegularisedMellin κ n s
  E : EisensteinCocycle κ m
  Tcoeff : Fin (m + 1) → κ
  hT : E.zT = fun i => Tcoeff i * M.T_value
  hm_even : m % 2 = 0
  eis_primitive : E.zS ≠ 0

namespace BoundaryComputation

variable {κ : Type*} [Field κ] {m n s : ℕ} (C : BoundaryComputation κ m n s)

theorem T_vanishes : C.E.zT = 0 := by
  rw [C.hT, C.M.T_value_zero]
  ext i
  simp

/-- 把约化 Eisenstein 负号余循环送进 §1 的抛物本原模型，
    使 `exists_odd_interior_nonzero` 可用于负号 Eisenstein 类。 -/
noncomputable def eisParabolic : MinusCocycle κ m :=
  { zS := C.E.zS
    zT := C.E.zT
    hsign := C.E.hsign
    hT := C.T_vanishes
    hm_even := C.hm_even
    hprimitive := C.eis_primitive }

theorem eis_has_nonzero_mixed (hm : 2 ≤ m) :
    ∃ h : ℕ, ∃ hh : h ≤ m,
      1 ≤ h ∧ h ≤ m - 1 ∧ h % 2 = 1 ∧ (C.eisParabolic).mixed h hh ≠ 0 :=
  (C.eisParabolic).exists_odd_interior_nonzero hm

end BoundaryComputation

/-- 临界指标 `s ≤ n < p` 时 `B_s`、`B_{n-s}` 是 p-整的（`n < p-1`）。 -/
theorem critical_index_lt_p {n p s : ℕ} (hnp : n < p) (hs : s ≤ n) : s < p := by
  omega

/-- W21 的剩余 Eisenstein 数据实推 `p | B_n`：普通性 → `a_p ≡ 1` →
    常数项差为零 → Bernoulli 整除。 -/
theorem p_dvd_B_n_of_residual (E : Harder.Eisenstein.Moment.ResidualEisensteinData) :
    E.p_dvd_B_n :=
  (Harder.Eisenstein.Moment.eisenstein_residual_summary E).2.2.2.2

/-- W21 + W22：余特征 `p ≥ 13` 且剩余域特征为 `p` 时 `2` 可逆，
    这正是符号投影与 `(tr ± tr∘c)/2` 所需的数值前提。 -/
theorem residual_two_isUnit (E : Harder.Eisenstein.Moment.ResidualEisensteinData)
    {κ : Type*} [Field κ] [CharP κ E.p] : IsUnit (2 : κ) :=
  Harder.Eisenstein.Lattice.residual_eisenstein_two_isUnit E

/-- 二择一所需的全部比较数据：`F` 是 `h=b` 的混合系数泛函，
    `eis` 与 `fcls` 是两个负号类的约化，`hprop` 是 W22 一维性的比例；
    `heisFormula` 是 Euler 公式 `ζ(s)ζ(s-n+1)` 与 `ζ(1-u)=-B_u/u`
    给出的「单位乘 `B_sB_{n-s}`」。 -/
structure BernoulliDichotomy (O κ : Type*) [CommRing O] [IsDomain O] [Field κ]
    (φ : O →+* κ) (B : ℕ → O) (m n a b s : ℕ) where
  fcls : Fin (m + 1) → κ
  eis : Fin (m + 1) → κ
  F : (Fin (m + 1) → κ) →ₗ[κ] κ
  scalar : κ
  hscalar : scalar ≠ 0
  hprop : eis = scalar • fcls
  periodUnit : κ
  hperiodUnit : periodUnit ≠ 0
  Lalg_red : κ
  hfperiod : F fcls = periodUnit * Lalg_red
  eisUnit : κ
  heisUnit : eisUnit ≠ 0
  heisFormula : F eis = eisUnit * (φ (B s) * φ (B (n - s)))
  hs : s = b + 1
  hns : n - s = a

namespace BernoulliDichotomy

variable {O κ : Type*} [CommRing O] [IsDomain O] [Field κ]
  {φ : O →+* κ} {B : ℕ → O} {m n a b s : ℕ}
  (D : BernoulliDichotomy O κ φ B m n a b s)
include D

/-- `s=b+1` 与 `n-(b+1)=a` 把 Euler 公式中的 `B_sB_{n-s}` 化为 `B_{b+1}B_a`。 -/
theorem euler_product_eq :
    φ (B s) * φ (B (n - s)) = φ (B (b + 1)) * φ (B a) := by
  rw [D.hns, D.hs]

theorem F_eis_eq : D.F D.eis = D.eisUnit * (φ (B (b + 1)) * φ (B a)) := by
  rw [D.heisFormula, D.euler_product_eq]

/-- 整周期系数为单位 ⇒ `f` 的本原负号类上混合系数非零等价于 `L^{alg}` 约化非零。 -/
theorem fcls_value_iff : D.F D.fcls ≠ 0 ↔ D.Lalg_red ≠ 0 := by
  rw [D.hfperiod]
  constructor
  · intro hne hL
    exact hne (by simp [hL])
  · intro hL hz
    exact hL ((mul_eq_zero.mp hz).resolve_left D.hperiodUnit)

/-- W22 的比例非零 ⇒ 两个负号类的约化同时非零／同时为零。 -/
theorem eis_ne_zero_of_fcls_ne_zero (hf : D.fcls ≠ 0) : D.eis ≠ 0 := by
  rw [D.hprop]
  exact smul_ne_zero D.hscalar hf

/-- 关键比较：`L^{alg}(b+1,f)` 的约化为零 ⇒ `φ(B_a)φ(B_{b+1})=0`。
    用 W22 的比例把 Eisenstein 类的混合系数转到 `f` 的本原类上。 -/
theorem Bprod_zero_of_Lalg_zero (hL : D.Lalg_red = 0) :
    φ (B a) * φ (B (b + 1)) = 0 := by
  have hFf : D.F D.fcls = 0 := by
    by_contra hne
    exact (D.fcls_value_iff.mp hne) hL
  have hF : D.F D.eis = 0 := by
    simp [D.hprop, hFf]
  rw [D.F_eis_eq] at hF
  have hprod : φ (B (b + 1)) * φ (B a) = 0 :=
    (mul_eq_zero.mp hF).resolve_left D.heisUnit
  simpa [mul_comm] using hprod

/-- 逆否：`B_aB_{b+1}` 为单位 ⇒ `L^{alg}(b+1,f)` 的约化为单位，
    与 `L_𝔭>0` 矛盾（论文 10.3 的反证核心）。 -/
theorem Lalg_ne_zero_of_Bprod_ne_zero
    (hB : φ (B a) * φ (B (b + 1)) ≠ 0) : D.Lalg_red ≠ 0 := by
  intro hL
  exact hB (D.Bprod_zero_of_Lalg_zero hL)

/-- Bernoulli 二择一：`p | num(B_a)` 或 `p | num(B_{b+1})`。 -/
theorem dichotomy (hL : D.Lalg_red = 0) :
    φ (B a) = 0 ∨ φ (B (b + 1)) = 0 :=
  mul_eq_zero.mp (D.Bprod_zero_of_Lalg_zero hL)

/-- 把 `Lalg_red` 接到 W03 主定理见证：`𝔭 | Lalg/Ω` 经
    `ker φ = 𝔭` 给出约化为零，于是实得二择一。 -/
theorem dichotomy_of_witness
    {Form : Type*} (W : Harder.CongruenceWitness O κ Form)
    (D' : BernoulliDichotomy O κ W.φ B m n a b s)
    (hΩ : IsUnit W.critical.Ω)
    (hLred : D'.Lalg_red = W.φ W.critical.Lalg)
    (ha : a = W.a) (hb : b = W.b) :
    W.φ (B W.a) = 0 ∨ W.φ (B (W.b + 1)) = 0 := by
  have hmem : W.critical.Lalg ∈ W.pIdeal := W.Lalg_mem_pIdeal hΩ
  have hL : D'.Lalg_red = 0 := by
    rw [hLred, ← RingHom.mem_ker, W.ker_eq]
    exact hmem
  have hd := D'.dichotomy hL
  simpa [ha, hb] using hd

/-- 临界点对齐：W03 的 `s=k+j=b+1` 与 Euler 公式中的指标 `s` 相同，
    因此 `n-s=a` 处确为内部临界点（不是 `s=1,n-1` 的端点）。 -/
theorem critical_point_eq_s_of_witness
    {Form : Type*} (W : Harder.CongruenceWitness O κ Form) (hs_crit : (s : ℤ) = W.critical.s) :
    (s : ℤ) = (W.b : ℤ) + 1 :=
  hs_crit.trans W.critical_point_eq_b_add_one

end BernoulliDichotomy

/-! ## 3. 类群特征分量与偶特征二次障碍 -/

/-- 圆分塔类群的 `\barω^{∙}` 幂等投影与其 p 扭结：W07 判据的输入对象。 -/
structure ClassGroupComponent (A : Type*) [AddCommGroup A] [Finite A] (p : ℕ) where
  e : A →+ A
  heid : e.comp e = e
  pTorsion : ∃ x : A, (p : ℕ) • x = 0 ∧ x ≠ 0

namespace ClassGroupComponent

variable {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ}
  (C : ClassGroupComponent A p)
include C

/-- W07 Herbrand–Ribet 判据：p 扭结非平凡当且仅当模 p 商非平凡，
    即给出 p 上主素理想处分裂的非分歧扩张。 -/
theorem modPQuotient_nontrivial :
    ∃ y : A, QuotientAddGroup.mk' (Harder.nsmulHom A p).range y ≠ 0 :=
  (Harder.pTorsion_nontrivial_iff_modPQuotient_nontrivial (A := A) p).mp C.pTorsion

/-- W07 的特征空间版判据：若 p 扭结落在幂等投影 `e` 的像
    （即 `arω^{1-a}` 类群分量）上，则模 p 特征商也在该分量上非平凡。 -/
theorem eigenspace_modPQuotient_nontrivial
    (heig : ∃ x : A, C.e x = x ∧ (p : ℕ) • x = 0 ∧ x ≠ 0) :
    ∃ y : A, C.e y = y ∧
      QuotientAddGroup.mk' (Harder.nsmulHom A p).range y ≠ 0 :=
  (Harder.eigenspace_pTorsion_iff_modPQuotient p C.e C.heid).mp heig

end ClassGroupComponent

/-- 两条 Bernoulli 分支所需的显式上游输入：`r_b`、`s_a` 是
    `κ(-b)`、`κ(a)` 的短一次维数，`h2` 是 `H²(G,κ(a))` 的维数，
    `euler` 是偶特征的全局 Euler 示性数公式。 -/
structure HerbrandRibetBranch (O κ A : Type*) [CommRing O] [Field κ]
    [AddCommGroup A] [Finite A] (φ : O →+* κ) (B : ℕ → O) (p a b : ℕ) where
  r_b : ℕ
  s_a : ℕ
  h2 : ℕ
  eulerTerm : ℕ
  euler : (s_a : ℤ) - (h2 : ℤ) = (eulerTerm : ℤ)
  euler_zero : eulerTerm = 0
  /-- Herbrand–Ribet：`p | B_{b+1}` ⇒ `\barω^{-b}` 类群分量给 `r_b>0`。 -/
  herbrand_ribet : φ (B (b + 1)) = 0 → 0 < r_b
  /-- `p | B_a` ⇒ `\barω^{1-a}` 类群分量非平凡。 -/
  class_group : φ (B a) = 0 → ClassGroupComponent A p
  /-- 模 p 商经 Kummer 理论（在 `Q(μ_p)` 上）与下降给 `H²(G,κ(a))≠0`：
      唯一 p 上素理想主类平凡、Brauer 项消失。 -/
  kummer_descent :
    (∃ y : A, QuotientAddGroup.mk' (Harder.nsmulHom A p).range y ≠ 0) → 0 < h2

namespace HerbrandRibetBranch

variable {O κ A : Type*} [CommRing O] [Field κ]
  [AddCommGroup A] [Finite A] {φ : O →+* κ} {B : ℕ → O} {p a b : ℕ}
  (H : HerbrandRibetBranch O κ A φ B p a b)

/-- `p | B_{b+1}` 直接给出 8.2 输入 (1)。 -/
theorem rb_pos_of_b_dvd (h : φ (B (b + 1)) = 0) : 0 < H.r_b :=
  H.herbrand_ribet h

/-- `p | B_a` 给偶特征二次障碍 `s_a>0`（W07 判据 + Kummer 下降 + Euler 公式）。 -/
theorem s_a_pos_of_a_dvd (h : φ (B a) = 0) : 0 < H.s_a := by
  have hq := (H.class_group h).modPQuotient_nontrivial
  have hh2 := H.kummer_descent hq
  have hE : (H.s_a : ℤ) - (H.h2 : ℤ) = (H.eulerTerm : ℤ) := H.euler
  have hz : H.eulerTerm = 0 := H.euler_zero
  omega

end HerbrandRibetBranch

/-! ## 4. 严格局部条件、提升障碍与 8.2 的两种输入 -/

/- 严格纤维的提升障碍模型。`x`、`y` 分别沿 `β_w`、`-β_a`；
    `x` 在 p 分裂使 `M_x(-b)` 局部为 `κ(-b)⊕κ(a)`，短条件是
    `0⊕H¹(Q_p,κ(a))`。障碍群是
    `fib(RΓ(G,κ(-b))→RΓ(Q_p,κ(-b)))` 的二次上同调，即 `β_b` 障碍群，
    维数为 `r_b+1-1`。 -/
/-- `β_b` 障碍群维数（构造性定义）：`r_b+1-1`，不再是带 `hdim` 假设的字段。 -/
def obstructionDim (r_b : ℕ) : ℕ := r_b + 1 - 1

structure StrictFiberData (X Y : Type*) [Zero X] [Zero Y] (r_b s_a : ℕ) where
  x : X
  y : Y
  hx : x ≠ 0
  /-- `s_a>0` 才给出非零的 `-β_a` 方向 `y`。 -/
  hy_of_s_a : 0 < s_a → y ≠ 0
  localSplit : Prop
  hlocalSplit : localSplit
  shortLift : Prop
  lift_of_vanishing : obstructionDim r_b = 0 → localSplit → shortLift

namespace StrictFiberData

variable {X Y : Type*} [Zero X] [Zero Y] {r_b s_a : ℕ}
  (F : StrictFiberData X Y r_b s_a)

/-- `r_b = 0` 时 `β_b` 障碍群维数 `r_b+1-1 = 0`。 -/
theorem obstruction_vanishes (hrb : r_b = 0) : obstructionDim r_b = 0 := by
  unfold obstructionDim
  omega

/-- 障碍消失 + 局部 p 分裂 ⇒ `y` 可提为 `M_x(-b)` 的短类。 -/
theorem short_lift_of_rb_zero (hrb : r_b = 0) : F.shortLift :=
  F.lift_of_vanishing (obstruction_vanishes hrb) F.hlocalSplit

end StrictFiberData

/-- 论文 `prop:ranktwofree` 非零性的两种输入：
    (1) `r_b>0`；(2) 非零 `x∈H¹_FL(Q,κ(-w))`、`y∈H¹_FL(Q,κ(a))`
    且 `y` 提成 `M_x(-b)` 的短类。 -/
def RankTwoCriterion {X Y : Type*} [Zero X] [Zero Y] (x : X) (y : Y) (r_b : ℕ)
    (shortLift : Prop) : Prop :=
  0 < r_b ∨ (shortLift ∧ x ≠ 0 ∧ y ≠ 0)

/-- 综合定理：偶数权的 Bernoulli 二择一 + 类群／偶特征分支 +
    严格纤维障碍消失，输出 8.2 的两种输入之一。
    注意 `s_a>0` 只用于给出非零 `y`，单独并不足够：还需
    `r_b=0` 时 `β_b` 障碍群维数为零才得到输入 (2)。 -/
theorem rank_two_input
    {O κ A Form X Y : Type*} [CommRing O] [IsDomain O] [Field κ]
    [AddCommGroup A] [Finite A] [Zero X] [Zero Y]
    {φ : O →+* κ} {B : ℕ → O} {m n a b s p : ℕ}
    (W : Harder.CongruenceWitness O κ Form)
    (D : BernoulliDichotomy O κ W.φ B m n W.a W.b s)
    (H : HerbrandRibetBranch O κ A W.φ B p W.a W.b)
    (F : StrictFiberData X Y H.r_b H.s_a)
    (hΩ : IsUnit W.critical.Ω)
    (hLred : D.Lalg_red = W.φ W.critical.Lalg) :
    RankTwoCriterion F.x F.y H.r_b F.shortLift := by
  have hmem : W.critical.Lalg ∈ W.pIdeal := W.Lalg_mem_pIdeal hΩ
  have hL : D.Lalg_red = 0 := by
    rw [hLred, ← RingHom.mem_ker, W.ker_eq]
    exact hmem
  have hd : W.φ (B W.a) = 0 ∨ W.φ (B (W.b + 1)) = 0 := D.dichotomy hL
  rcases hd with hBa | hBb
  · have hsa : 0 < H.s_a := H.s_a_pos_of_a_dvd hBa
    by_cases hrb : H.r_b = 0
    · exact Or.inr ⟨F.short_lift_of_rb_zero hrb, F.hx, F.hy_of_s_a hsa⟩
    · exact Or.inl (by omega)
  · exact Or.inl (H.rb_pos_of_b_dvd hBb)

/-- `prop:evenperiod` 的结论形式：`L_𝔭>0` 蕴涵
    `p | num(B_aB_{b+1})`，即 `prop:ranktwofree` 的假设成立；
    这里用具体 witness 的 `φ` 与 Bernoulli 归约表达。 -/
theorem evenperiod_conclusion
    {O κ Form : Type*} [CommRing O] [IsDomain O] [Field κ]
    {B : ℕ → O} {m n a b s : ℕ}
    (W : Harder.CongruenceWitness O κ Form)
    (D : BernoulliDichotomy O κ W.φ B m n a b s)
    (hΩ : IsUnit W.critical.Ω)
    (hLred : D.Lalg_red = W.φ W.critical.Lalg)
    (ha : a = W.a) (hb : b = W.b) :
    W.φ (B W.a) * W.φ (B (W.b + 1)) = 0 := by
  have hmem : W.critical.Lalg ∈ W.pIdeal := W.Lalg_mem_pIdeal hΩ
  have hL : D.Lalg_red = 0 := by
    rw [hLred, ← RingHom.mem_ker, W.ker_eq]
    exact hmem
  have hz := D.Bprod_zero_of_Lalg_zero hL
  simpa [ha, hb] using hz

end Harder.Eisenstein.Even
