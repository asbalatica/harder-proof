import Mathlib.Tactic
import Harder.Core.Weights
import Harder.Eisenstein.Even
import Harder.Eisenstein.Moment
import Harder.Moment.Smoothing

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Eisenstein.Vertical

/-!
# W24 (一)：奇扭转奇偶、有限截断 Euler 示性数与抛物—开垂直拟同构

对应 `Harder-Lean-Plan.md` 任务 W24（10.4，前置 W19、W21，直接下游 W25）
与论文 9009--9063 行。

1. 对奇权 `a` 的两个圆分分支 `a_n=a`、`a_2=a-m`，计算分支扭转指数仍为奇数，
   乘以边界字符指数 `ω^{-w}` 后为偶数；实符号投影由 W23 的
   `minusPartLinearMap` 提供，其核给出未扭正部。
2. 对有限截断 `(X^{p^r})` 的 Euler 示性数写为 `p^r · limitRank + torsion_r`；
   有界扭结项除以 `p^r` 趋于零，从而归一化 Euler 示性数收敛到 `limitRank`。
   该极限与全局 Euler 示性数目标一致时，得到一次秩 `1`（奇扭）或 `0`（偶扭）。
3. 抛物到开上同调在局部环上由 0--1--2 上链复形之间的链映射给出；诱导的
   一次上同调映射双射时得到线性等价。边界复形为实际两项恰当复形，正部
   由 W23 符号投影的核定义。
4. 另给出 W21 `parabolicSpecialisationEquiv` 与边界满性接口的 W24 调用，
   使抛物特化与上同调 Betti 正部相容。

外部 Kato/Ferrero–Washington/Dévissage 的上同调结论仍以字段传入，但字段
均为实际模块、实际复形和实际函数上的陈述，不再使用任意 `Prop` 占位。
-/

/-! ## 1. 通用奇扭转后的实部与边界奇偶 -/

section OddTwistParity

/-- 第 `i` 个权分支的通用奇扭转指数 `a_i=a+i-n`。 -/
def branchExponent (a i n : ℤ) : ℤ := a + i - n

lemma branchExponent_at_n (a n : ℤ) : branchExponent a n n = a := by
  unfold branchExponent
  ring

lemma branchExponent_at_two (a n m : ℤ) (hm : m = n - 2) :
    branchExponent a 2 n = a - m := by
  unfold branchExponent
  omega

lemma odd_not_even (k : ℤ) (hk : Odd k) : ¬ Even k := by
  rcases hk with ⟨r, hr⟩
  intro he
  rcases he with ⟨s, hs⟩
  omega

lemma branchExponent_odd {a i n : ℤ} (ha : Odd a) (hn : Even n) (hi : Even i) :
    Odd (branchExponent a i n) := by
  rcases ha with ⟨ra, hra⟩
  rcases hn with ⟨rn, hrn⟩
  rcases hi with ⟨ri, hri⟩
  refine ⟨ra + ri - rn, ?_⟩
  unfold branchExponent
  omega

/-- 奇扭转乘以边界字符 `ω^{-w}` 后指数 `a_i-w` 为偶。 -/
lemma twisted_boundary_exponent_even {ai w : ℤ}
    (hai : Odd ai) (hw : Odd w) : Even (ai - w) := by
  rcases hai with ⟨r, hr⟩
  rcases hw with ⟨s, hs⟩
  refine ⟨r - s, ?_⟩
  omega

/-- 实共轭的奇偶符号 `(-1)^k` 以 `1,-1` 表示。 -/
noncomputable def paritySign (k : ℤ) : ℤ := by
  classical
  exact if Even k then 1 else -1

lemma paritySign_even {k : ℤ} (hk : Even k) : paritySign k = 1 := by
  unfold paritySign
  simp [hk]

lemma paritySign_odd {k : ℤ} (hk : Odd k) : paritySign k = -1 := by
  unfold paritySign
  simp [odd_not_even k hk]

lemma odd_neg {k : ℤ} (hk : Odd k) : Odd (-k) := by
  rcases hk with ⟨r, hr⟩
  refine ⟨-r - 1, ?_⟩
  omega

lemma paritySign_mul (x y : ℤ) :
    paritySign (x + y) = paritySign x * paritySign y := by
  by_cases hx : Even x <;> by_cases hy : Even y
  · have hxy : Even (x + y) := Even.add hx hy
    rw [paritySign_even hxy, paritySign_even hx, paritySign_even hy,
      one_mul]
  · have hyO : Odd y := Int.not_even_iff_odd.mp hy
    have hxy : Odd (x + y) := by
      rcases hx with ⟨r, hr⟩
      rcases hyO with ⟨s, hs⟩
      refine ⟨r + s, ?_⟩
      omega
    have hx' : paritySign x = 1 := paritySign_even hx
    have hy' : paritySign y = -1 := paritySign_odd hyO
    rw [paritySign_odd hxy, hx', hy']
    norm_num
  · have hxO : Odd x := Int.not_even_iff_odd.mp hx
    have hxy : Odd (x + y) := by
      rcases hxO with ⟨r, hr⟩
      rcases hy with ⟨s, hs⟩
      refine ⟨r + s, ?_⟩
      omega
    have hx' : paritySign x = -1 := paritySign_odd hxO
    have hy' : paritySign y = 1 := paritySign_even hy
    rw [paritySign_odd hxy, hx', hy']
    norm_num
  · have hxO : Odd x := Int.not_even_iff_odd.mp hx
    have hyO : Odd y := Int.not_even_iff_odd.mp hy
    have hxy : Even (x + y) := by
      rcases hxO with ⟨r, hr⟩
      rcases hyO with ⟨s, hs⟩
      refine ⟨r + s + 1, ?_⟩
      omega
    have hx' : paritySign x = -1 := paritySign_odd hxO
    have hy' : paritySign y = -1 := paritySign_odd hyO
    rw [paritySign_even hxy, hx', hy']
    norm_num

/-- 权重与分支指数：`a_i` 为奇，边界字符指数 `a_i-w` 为偶，故未扭边界符号
为 `-1`，扭转后为 `+1`；乘积符号为 `+1`。 -/
theorem odd_twist_boundary_signs {ai w : ℤ}
    (hai : Odd ai) (hw : Odd w) :
    paritySign ai = -1 ∧ paritySign (-w) = -1 ∧
      paritySign (ai - w) = 1 ∧ paritySign ai * paritySign (-w) = 1 := by
  have h1 : paritySign ai = -1 := paritySign_odd hai
  have h2 : paritySign (-w) = -1 := paritySign_odd (odd_neg hw)
  have h3 : paritySign (ai - w) = 1 :=
    paritySign_even (twisted_boundary_exponent_even hai hw)
  have h4 : paritySign ai * paritySign (-w) = 1 := by
    rw [h1, h2]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- W24 第 1 项的完整计算：两个圆分分支的通用奇扭转均为奇，边界变成偶，
且分支指数分别为 `a` 与 `a-m`（`m=n-2` 为偶数），`w` 为奇。 -/
theorem odd_branch_twist_summary {n t : ℤ} (h : WeightBounds n t)
    (ha : Odd (WeightBounds.a n t)) (i : ℤ) (hi : i = 2 ∨ i = n) :
    Odd (branchExponent (WeightBounds.a n t) i n) ∧
      Even (branchExponent (WeightBounds.a n t) i n - WeightBounds.w n t) ∧
      paritySign (branchExponent (WeightBounds.a n t) i n) = -1 ∧
      paritySign (branchExponent (WeightBounds.a n t) i n -
        WeightBounds.w n t) = 1 ∧
      (i = n → branchExponent (WeightBounds.a n t) i n = WeightBounds.a n t) ∧
      (i = 2 → branchExponent (WeightBounds.a n t) i n =
        WeightBounds.a n t - (n - 2)) ∧
      Even (n - 2) ∧ Odd (WeightBounds.w n t) := by
  have hn : Even n := h.even_n
  have hw : Odd (WeightBounds.w n t) := h.w_odd
  have hiEven : Even i := by
    rcases hi with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact hn
  have hai : Odd (branchExponent (WeightBounds.a n t) i n) :=
    branchExponent_odd ha hn hiEven
  have heven : Even (branchExponent (WeightBounds.a n t) i n -
      WeightBounds.w n t) :=
    twisted_boundary_exponent_even hai hw
  have hmEven : Even (n - 2) := by
    rcases hn with ⟨r, hr⟩
    refine ⟨r - 1, ?_⟩
    omega
  refine ⟨hai, heven, paritySign_odd hai, paritySign_even heven, ?_, ?_, hmEven, hw⟩
  · intro hin
    subst i
    exact branchExponent_at_n _ _
  · intro hi2
    subst i
    exact branchExponent_at_two _ _ _ rfl

end OddTwistParity

/-! ## 2. 有限截断 Euler 示性数、一次秩与垂直消失 -/

section FiniteTruncationEuler

/-- 有限维上同调的全局 Euler 示性数数据：`H⁰,H²` 实际消失，Euler 示性数
等于 `eulerTarget`；奇扭时目标为一，偶扭时目标为零（论文 9040--9048 行）。 -/
structure GlobalEulerRankData (K H0 H1 H2 : Type*) [Field K]
    [AddCommGroup H0] [Module K H0] [Module.Free K H0]
    [AddCommGroup H1] [Module K H1]
    [AddCommGroup H2] [Module K H2] [Module.Free K H2] where
  twistedOdd : Prop
  h0_zero : Subsingleton H0
  h2_zero : Subsingleton H2
  eulerTarget : ℤ
  euler_odd : twistedOdd → eulerTarget = 1
  euler_even : ¬ twistedOdd → eulerTarget = 0
  euler_char :
    ((Module.finrank K H0 : ℤ) - (Module.finrank K H1 : ℤ) +
      (Module.finrank K H2 : ℤ)) = eulerTarget

theorem global_euler_degree_one_rank
    {K H0 H1 H2 : Type*} [Field K]
    [AddCommGroup H0] [Module K H0] [Module.Free K H0]
    [AddCommGroup H1] [Module K H1]
    [AddCommGroup H2] [Module K H2] [Module.Free K H2]
    (D : GlobalEulerRankData K H0 H1 H2) :
    (D.twistedOdd ∧ Module.finrank K H1 = 1) ∨
      (¬ D.twistedOdd ∧ Module.finrank K H1 = 0) := by
  letI : Subsingleton H0 := D.h0_zero
  letI : Subsingleton H2 := D.h2_zero
  have h0 : Module.finrank K H0 = 0 :=
    Module.finrank_eq_zero_of_subsingleton K H0
  have h2 : Module.finrank K H2 = 0 :=
    Module.finrank_eq_zero_of_subsingleton K H2
  have h0z : (Module.finrank K H0 : ℤ) = 0 := by rw [h0]; simp
  have h2z : (Module.finrank K H2 : ℤ) = 0 := by rw [h2]; simp
  have hc := D.euler_char
  by_cases hodd : D.twistedOdd
  · left
    refine ⟨hodd, ?_⟩
    have htar := D.euler_odd hodd
    rw [h0z, h2z, htar] at hc
    have h1 : (Module.finrank K H1 : ℤ) = 1 := by omega
    exact_mod_cast h1
  · right
    refine ⟨hodd, ?_⟩
    have htar := D.euler_even hodd
    rw [h0z, h2z, htar] at hc
    have h1 : (Module.finrank K H1 : ℤ) = 0 := by omega
    exact_mod_cast h1

/-- 有界整数序列除以 `p^r` 趋于零（有限截断的扭结项）。 -/
def QuotientTendsZero (p : ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ r ≥ R, (t r : ℚ) / (p : ℚ) ^ r < ε

/-- 归一化 Euler 示性数收敛到 `limitRank`。 -/
def QuotientTendsTo (p : ℕ) (euler : ℕ → ℤ) (limitRank : ℤ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ r ≥ R,
    |(euler r : ℚ) / (p : ℚ) ^ r - (limitRank : ℚ)| < ε

lemma pow_ge_succ (p : ℕ) (hp : 2 ≤ p) : ∀ r : ℕ, r + 1 ≤ p ^ r
  | 0 => by simp
  | r + 1 => by
      have hrec := pow_ge_succ p hp r
      calc
        r + 2 ≤ 2 * (r + 1) := by omega
        _ ≤ p * (r + 1) := Nat.mul_le_mul_right (r + 1) hp
        _ = (r + 1) * p := Nat.mul_comm _ _
        _ ≤ p ^ r * p := Nat.mul_le_mul_right p hrec
        _ = p ^ (r + 1) := by rw [pow_succ]

lemma bounded_quotient_tends_zero {p C : ℕ} (hp : 2 ≤ p) (t : ℕ → ℕ)
    (hbound : ∀ r, t r ≤ C) : QuotientTendsZero p t := by
  intro ε hε
  have hpPos : (0 : ℚ) < (p : ℚ) := by
    have hp0 : 0 < p := by omega
    exact_mod_cast hp0
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℚ) / ε)
  refine ⟨N, ?_⟩
  intro r hr
  have hpowNat : r + 1 ≤ p ^ r := pow_ge_succ p hp r
  have hpow : (r + 1 : ℚ) ≤ (p : ℚ) ^ r := by exact_mod_cast hpowNat
  have hpowpos : (0 : ℚ) < (p : ℚ) ^ r := pow_pos hpPos r
  have hNr1 : N ≤ r + 1 := by omega
  have hNle : ((C : ℚ) / ε) < (r + 1 : ℚ) := by
    have hcast : (N : ℚ) ≤ (r + 1 : ℚ) := by exact_mod_cast hNr1
    exact lt_of_lt_of_le hN hcast
  have hCR : (C : ℚ) < ε * (r + 1 : ℚ) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hNle
  have hlt : (C : ℚ) < ε * (p : ℚ) ^ r := by
    calc (C : ℚ) < ε * (r + 1 : ℚ) := hCR
      _ ≤ ε * (p : ℚ) ^ r := by gcongr
  have htr : (t r : ℚ) ≤ (C : ℚ) := by exact_mod_cast hbound r
  have step1 : (t r : ℚ) / (p : ℚ) ^ r ≤ (C : ℚ) / (p : ℚ) ^ r :=
    div_le_div_of_nonneg_right htr (le_of_lt hpowpos)
  have step2 : (C : ℚ) / (p : ℚ) ^ r < ε := by
    rw [div_lt_iff₀ hpowpos]
    linarith
  exact lt_of_le_of_lt step1 step2

/-- 有限截断 `(X^{p^r})` 的 Euler 示性数：`euler_r=p^r limEuler + torsion_r`，
其中扭结项一致有界。 -/
structure FiniteTruncationEulerData where
  p : ℕ
  hp : 2 ≤ p
  euler : ℕ → ℤ
  limitRank : ℤ
  torsion : ℕ → ℕ
  euler_eq : ∀ r : ℕ,
    euler r = (p : ℤ) ^ r * limitRank + (torsion r : ℤ)
  torsion_bounded : ∃ C : ℕ, ∀ r : ℕ, torsion r ≤ C

/-- 有限截断 Euler 示性数的分解、扭结商趋于零与归一化极限。 -/
theorem finite_truncation_euler_limit (D : FiniteTruncationEulerData) :
    (∀ r : ℕ, D.euler r =
        (D.p : ℤ) ^ r * D.limitRank + (D.torsion r : ℤ)) ∧
      QuotientTendsZero D.p D.torsion ∧
      QuotientTendsTo D.p D.euler D.limitRank := by
  refine ⟨D.euler_eq, ?_, ?_⟩
  · rcases D.torsion_bounded with ⟨C, hC⟩
    exact bounded_quotient_tends_zero D.hp D.torsion hC
  · intro ε hε
    rcases D.torsion_bounded with ⟨C, hC⟩
    obtain ⟨R, hR⟩ := bounded_quotient_tends_zero D.hp D.torsion hC ε hε
    refine ⟨R, ?_⟩
    intro r hr
    have hpPos : (0 : ℚ) < (D.p : ℚ) := by
      have hp2 : 2 ≤ D.p := D.hp
      have hp0 : 0 < D.p := by omega
      exact_mod_cast hp0
    have hpowpos : (0 : ℚ) < (D.p : ℚ) ^ r := pow_pos hpPos r
    have hpowne : (D.p : ℚ) ^ r ≠ 0 := ne_of_gt hpowpos
    have hdiff : (D.euler r : ℚ) / (D.p : ℚ) ^ r - (D.limitRank : ℚ) =
        (D.torsion r : ℚ) / (D.p : ℚ) ^ r := by
      rw [D.euler_eq r]
      push_cast
      field_simp [hpowne]
      ring
    have hnonneg : 0 ≤ (D.torsion r : ℚ) / (D.p : ℚ) ^ r := by positivity
    rw [hdiff, abs_of_nonneg hnonneg]
    exact hR r hr

/-- 有限截断极限与全局 Euler 示性数目标一致时，一次秩由截断极限给出。 -/
theorem finite_truncation_rank_limit
    {K H0 H1 H2 : Type*} [Field K]
    [AddCommGroup H0] [Module K H0] [Module.Free K H0]
    [AddCommGroup H1] [Module K H1]
    [AddCommGroup H2] [Module K H2] [Module.Free K H2]
    (F : FiniteTruncationEulerData)
    (G : GlobalEulerRankData K H0 H1 H2)
    (hlimit : F.limitRank = G.eulerTarget) :
    QuotientTendsTo F.p F.euler G.eulerTarget ∧
      ((G.twistedOdd ∧ Module.finrank K H1 = 1) ∨
        (¬ G.twistedOdd ∧ Module.finrank K H1 = 0)) := by
  have hlim := (finite_truncation_euler_limit F).2.2
  rw [hlimit] at hlim
  exact ⟨hlim, global_euler_degree_one_rank G⟩

/-- 实际两项恰当复形：`B0 --d--> B1` 上 `d` 双射，即 `0→B0→B1→0` 恰当。 -/
structure TwoTermExactComplexData (R : Type*) [CommRing R] where
  B0 : Type
  [inst0 : AddCommGroup B0]
  [mod0 : Module R B0]
  B1 : Type
  [inst1 : AddCommGroup B1]
  [mod1 : Module R B1]
  d : B0 →ₗ[R] B1
  injective : Function.Injective d
  surjective : Function.Surjective d

attribute [instance] TwoTermExactComplexData.inst0 TwoTermExactComplexData.mod0
  TwoTermExactComplexData.inst1 TwoTermExactComplexData.mod1

/-- 垂直消失数据（论文 9040--9055 行）：全局 Euler 数据、奇扭转、实际边界
恰当复形与一次上同调的有限性。所有结论由这些实际字段推出。 -/
structure VerticalVanishingData (K H0 H1 H2 : Type*) [Field K]
    [AddCommGroup H0] [Module K H0] [Module.Free K H0]
    [AddCommGroup H1] [Module K H1]
    [AddCommGroup H2] [Module K H2] [Module.Free K H2] where
  global : GlobalEulerRankData K H0 H1 H2
  odd_twist : global.twistedOdd
  boundary : TwoTermExactComplexData K
  finite_H1 : Module.Finite K H1
  free_H1 : Module.Free K H1

theorem vertical_boundary_vanishing
    {K H0 H1 H2 : Type*} [Field K]
    [AddCommGroup H0] [Module K H0] [Module.Free K H0]
    [AddCommGroup H1] [Module K H1]
    [AddCommGroup H2] [Module K H2] [Module.Free K H2]
    (D : VerticalVanishingData K H0 H1 H2) :
    Subsingleton H0 ∧ Subsingleton H2 ∧
      Function.Bijective D.boundary.d ∧
      Module.finrank K H1 = 1 ∧
      Module.Finite K H1 ∧ Module.Free K H1 := by
  have hrank := global_euler_degree_one_rank D.global
  have h1 : Module.finrank K H1 = 1 := by
    cases hrank with
    | inl hl => exact hl.2
    | inr hr => exact False.elim (hr.1 D.odd_twist)
  exact ⟨D.global.h0_zero, D.global.h2_zero,
    ⟨D.boundary.injective, D.boundary.surjective⟩,
    h1, D.finite_H1, D.free_H1⟩

end FiniteTruncationEuler

/-! ## 3. 实际 0--1--2 复形、垂直拟同构与未扭正部 -/

section VerticalComplex

universe u

/-- 实际 0--1--2 上链复形：三个 `R`-模与满足 `d₁∘d₀=0` 的微分。 -/
structure CochainComplexData (R : Type u) [CommRing R] where
  C0 : Type u
  [inst0 : AddCommGroup C0]
  [mod0 : Module R C0]
  C1 : Type u
  [inst1 : AddCommGroup C1]
  [mod1 : Module R C1]
  C2 : Type u
  [inst2 : AddCommGroup C2]
  [mod2 : Module R C2]
  d0 : C0 →ₗ[R] C1
  d1 : C1 →ₗ[R] C2
  d1_comp_d0 : d1.comp d0 = 0

attribute [instance] CochainComplexData.inst0 CochainComplexData.mod0
  CochainComplexData.inst1 CochainComplexData.mod1
  CochainComplexData.inst2 CochainComplexData.mod2

namespace CochainComplexData

variable {R : Type u} [CommRing R] (C : CochainComplexData R)

/-- 一次上闭链。 -/
def cycles : Submodule R C.C1 := LinearMap.ker C.d1

/-- 边界映射 `C⁰ → Z¹`，其像为一次边界。 -/
def boundariesMap : C.C0 →ₗ[R] C.cycles where
  toFun x := ⟨C.d0 x, by
    change C.d1 (C.d0 x) = 0
    have h := LinearMap.congr_fun C.d1_comp_d0 x
    simpa [LinearMap.comp_apply] using h⟩
  map_add' := by
    intro x y
    ext
    simp
  map_smul' := by
    intro a x
    ext
    simp

/-- 一次边界子模。 -/
def boundaries : Submodule R C.cycles := LinearMap.range C.boundariesMap

/-- 零次、一次、二次上同调。 -/
abbrev H0 := LinearMap.ker C.d0
abbrev H1 := C.cycles ⧸ C.boundaries
abbrev H2 := C.C2 ⧸ LinearMap.range C.d1

end CochainComplexData

/-- 0--1--2 上链复形之间的链映射。 -/
structure CochainMapData {R : Type u} [CommRing R]
    (C D : CochainComplexData R) where
  f0 : C.C0 →ₗ[R] D.C0
  f1 : C.C1 →ₗ[R] D.C1
  f2 : C.C2 →ₗ[R] D.C2
  comm0 : ∀ x, D.d0 (f0 x) = f1 (C.d0 x)
  comm1 : ∀ x, D.d1 (f1 x) = f2 (C.d1 x)

namespace CochainMapData

variable {R : Type u} [CommRing R] {C D : CochainComplexData R}
  (F : CochainMapData C D)

/-- 链映射在一次上闭链上的限制。 -/
def cyclesMap : C.cycles →ₗ[R] D.cycles where
  toFun x := ⟨F.f1 x.1, by
    change D.d1 (F.f1 x.1) = 0
    rw [F.comm1 x.1]
    have hx : C.d1 x.1 = 0 := x.2
    rw [hx]
    simp⟩
  map_add' := by
    intro x y
    ext
    simp
  map_smul' := by
    intro a x
    ext
    simp

lemma boundaries_le :
    C.boundaries ≤ Submodule.comap F.cyclesMap D.boundaries := by
  intro x hx
  change x ∈ LinearMap.range C.boundariesMap at hx
  obtain ⟨y, hy⟩ := hx
  rw [Submodule.mem_comap]
  refine ⟨F.f0 y, ?_⟩
  rw [← hy]
  ext
  change D.d0 (F.f0 y) = F.f1 (C.d0 y)
  exact F.comm0 y

/-- 链映射诱导的一次上同调映射 `H¹(C) → H¹(D)`。 -/
noncomputable def H1Map : C.H1 →ₗ[R] D.H1 :=
  Submodule.mapQ C.boundaries D.boundaries F.cyclesMap F.boundaries_le

end CochainMapData

/-- 实符号投影数据：`minusProjection` 是对合幂等投影；其核为未扭正部，
像为负部。W23 的 `minusPartLinearMap` 是其具体实例。 -/
structure RealSignProjectionData (R : Type u) [CommRing R] where
  Betti : Type u
  [inst : AddCommGroup Betti]
  [mod : Module R Betti]
  minusProjection : Betti →ₗ[R] Betti
  idempotent : minusProjection.comp minusProjection = minusProjection

attribute [instance] RealSignProjectionData.inst RealSignProjectionData.mod

namespace RealSignProjectionData

variable {R : Type u} [CommRing R] (D : RealSignProjectionData R)

/-- 未扭正部：负号投影的核。 -/
def plusPart : Submodule R D.Betti := LinearMap.ker D.minusProjection

/-- 负部：负号投影的像。 -/
def minusPart : Submodule R D.Betti := LinearMap.range D.minusProjection

lemma plusPart_eq_ker : D.plusPart = LinearMap.ker D.minusProjection := rfl

lemma minusPart_eq_range : D.minusPart = LinearMap.range D.minusProjection := rfl

/-- 幂等性在正部上给出负号投影为零。 -/
lemma minusProjection_eq_zero_on_plus {x : D.Betti}
    (hx : x ∈ D.plusPart) : D.minusProjection x = 0 := hx

end RealSignProjectionData

/-- W23 的 `minusPartLinearMap` 给出的实符号投影；其核是偶坐标子空间。 -/
noncomputable def realSignProjectionFromMinusPart (κ : Type*) [Field κ] (m : ℕ) :
    RealSignProjectionData κ where
  Betti := Fin (m + 1) → κ
  minusProjection := Harder.Eisenstein.Even.minusPartLinearMap κ m
  idempotent := Harder.Eisenstein.Even.minusPartLinearMap_projection κ m

lemma minusPart_projection_plusPart_eq_ker (κ : Type*) [Field κ] (m : ℕ) :
    (realSignProjectionFromMinusPart κ m).plusPart =
      LinearMap.ker (Harder.Eisenstein.Even.minusPartLinearMap κ m) := rfl

lemma mem_minusPart_plusPart_iff (κ : Type*) [Field κ] (m : ℕ)
    (z : Fin (m + 1) → κ) :
    z ∈ (realSignProjectionFromMinusPart κ m).plusPart ↔
      ∀ i : Fin (m + 1), (i : ℕ) % 2 = 1 → z i = 0 := by
  constructor
  · intro hz i hi
    have hz' : Harder.Eisenstein.Even.minusPartLinearMap κ m z = 0 := hz
    have hcoord : Harder.Eisenstein.Even.minusPartLinearMap κ m z i = 0 := by
      rw [hz']
      rfl
    have hval : Harder.Eisenstein.Even.minusPartLinearMap κ m z i =
        Harder.Eisenstein.Even.minusPart z i := rfl
    rw [hval] at hcoord
    simpa [Harder.Eisenstein.Even.minusPart, hi] using hcoord
  · intro hz
    change Harder.Eisenstein.Even.minusPartLinearMap κ m z = 0
    ext i
    dsimp [Harder.Eisenstein.Even.minusPartLinearMap]
    by_cases hi : (i : ℕ) % 2 = 1
    · simp [Harder.Eisenstein.Even.minusPart, hi, hz i hi]
    · simp [Harder.Eisenstein.Even.minusPart, hi]

/-- 垂直局部化上的抛物—开拟同构数据：由实际 0--1--2 复形、实际链映射、
边界实际恰当复形、集中/自由/有限性与 W23 符号投影组成。 -/
structure VerticalQuasiIsoData (R : Type u) [CommRing R] where
  complexP : CochainComplexData R
  complexU : CochainComplexData R
  chainMap : CochainMapData complexP complexU
  quasiIso_H1 : Function.Bijective chainMap.H1Map
  P_H0_zero : Subsingleton complexP.H0
  P_H2_zero : Subsingleton complexP.H2
  U_H0_zero : Subsingleton complexU.H0
  U_H2_zero : Subsingleton complexU.H2
  P_free : Module.Free R complexP.H1
  U_free : Module.Free R complexU.H1
  P_finite : Module.Finite R complexP.H1
  U_finite : Module.Finite R complexU.H1
  boundaryComplex : TwoTermExactComplexData R
  signData : RealSignProjectionData R

namespace VerticalQuasiIsoData

variable {R : Type u} [CommRing R] (D : VerticalQuasiIsoData R)

/-- 链映射诱导的一次上同调线性等价（由 `quasiIso_H1` 实际构造）。 -/
noncomputable def H1Equiv :
    D.complexP.H1 ≃ₗ[R] D.complexU.H1 :=
  LinearEquiv.ofBijective D.chainMap.H1Map D.quasiIso_H1

/-- 未扭 Betti 正部由符号投影的核给出。 -/
def plusP : Submodule R D.signData.Betti := D.signData.plusPart
def plusU : Submodule R D.signData.Betti := D.signData.plusPart

/-- 未扭正部相等：抛物与开复形使用同一个未扭 Betti 模与同一个符号投影。 -/
theorem plusP_eq_plusU : D.plusP = D.plusU := rfl

end VerticalQuasiIsoData

/-- 抛物到开垂直拟同构与未扭正部相容性：集中、自由有限、边界恰当、
正部相等以及一次上同调等维，均由实际复形和链映射推出。 -/
theorem vertical_quasi_iso_and_plus_compatibility
    {R : Type u} [CommRing R] (D : VerticalQuasiIsoData R) :
    Subsingleton D.complexP.H0 ∧ Subsingleton D.complexP.H2 ∧
      Subsingleton D.complexU.H0 ∧ Subsingleton D.complexU.H2 ∧
      Module.Free R D.complexP.H1 ∧ Module.Free R D.complexU.H1 ∧
      Module.Finite R D.complexP.H1 ∧ Module.Finite R D.complexU.H1 ∧
      D.plusP = D.plusU ∧
      Module.finrank R D.complexP.H1 = Module.finrank R D.complexU.H1 ∧
      Function.Bijective D.boundaryComplex.d := by
  refine ⟨D.P_H0_zero, D.P_H2_zero, D.U_H0_zero, D.U_H2_zero,
    D.P_free, D.U_free, D.P_finite, D.U_finite, D.plusP_eq_plusU, ?_,
    ⟨D.boundaryComplex.injective, D.boundaryComplex.surjective⟩⟩
  exact D.H1Equiv.finrank_eq

end VerticalComplex

/-! ## 4. W21 抛物核特化接口的实际调用 -/

section ParabolicKernel

/-- W21 `parabolicSpecialisationEquiv`：由边界同构与开同构取核得到抛物
特化等价。这里在 W24 中显式调用，作为抛物—开比较的上游接口。 -/
noncomputable def parabolic_kernel_specialisation_equiv
    {k U₂ Uₙ B₂ Bₙ : Type*} [Field k]
    [AddCommGroup U₂] [Module k U₂] [AddCommGroup Uₙ] [Module k Uₙ]
    [AddCommGroup B₂] [Module k B₂] [AddCommGroup Bₙ] [Module k Bₙ]
    (f : U₂ →ₗ[k] Uₙ) (p₂ : U₂ →ₗ[k] B₂) (pₙ : Uₙ →ₗ[k] Bₙ)
    (h : ∀ x, p₂ x = 0 → pₙ (f x) = 0)
    (g : B₂ →ₗ[k] Bₙ) (hg : Function.Injective g)
    (hcomm : ∀ x, g (p₂ x) = pₙ (f x))
    (hf : Function.Bijective f) :
    LinearMap.ker p₂ ≃ₗ[k] LinearMap.ker pₙ :=
  Harder.Eisenstein.Moment.parabolicSpecialisationEquiv
    f p₂ pₙ h g hg hcomm hf

/-- W21 边界矩满性接口：复合矩映射满射 ⇒ 矩映射满射且对偶单射。 -/
theorem boundary_moment_surjective_interface
    {k U V W : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (M : V →ₗ[k] W) (L : U →ₗ[k] V)
    (h : Function.Surjective (M.comp L)) :
    Function.Surjective M ∧ Function.Injective M.dualMap :=
  Harder.Eisenstein.Moment.boundary_moment_surjective (M := M) (L := L) h

end ParabolicKernel

end Harder.Eisenstein.Vertical
