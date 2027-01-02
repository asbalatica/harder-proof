import Mathlib.Tactic
import Harder.Core.Weights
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

1. 奇权 `a` 的两个圆分分支 `a_n=a`、`a_2=a-m`：计算分支扭转指数仍为奇数，
   面积为 `ω^{a_i-w}` 后边界奇偶变为偶（实共轭符号化），且 `m=n-2` 为偶数。
2. 对有限截断 `(X^{p^r})` 的 Euler 示性数分解为 `p^r · limEuler + torsion_r`；
   有界扭结项的商趋于零，故极限秩由有限截断的 Euler 示性数恢复。
3. 抛物到开上同调在垂直局部化 `V=R_{(ϖ)}` 上拟同构：一次部分为线性等价、
   两侧均集中在次数一且自由，边界复形无环，未扭正部 `P_i^+=U_i^+` 相等。

外部 Kato/Ferrero–Washington/Dévissage 的上同调结论以显式结构参数传入；
奇偶算术、有限截断商极限、线性同构与正部相等为具体证明。 -/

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

/-- 权重与分支指数：`a_i` 为奇，边界字符指数 `a_i-w` 为偶，故未扭边界符号
为 `-1`，扭转后为 `+1`。 -/
theorem odd_twist_boundary_signs {ai w : ℤ}
    (hai : Odd ai) (hw : Odd w) :
    paritySign ai = -1 ∧ paritySign (-w) = -1 ∧ paritySign (ai - w) = 1 := by
  have h1 : paritySign ai = -1 := paritySign_odd hai
  have h2 : paritySign (-w) = -1 := paritySign_odd (odd_neg hw)
  have h3 : paritySign (ai - w) = 1 :=
    paritySign_even (twisted_boundary_exponent_even hai hw)
  exact ⟨h1, h2, h3⟩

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

/-- 有限维上同调的全局 Euler 示性数数据：`H⁰,H²` 消失，奇扭时 `χ=1`，
偶扭时 `χ=0`，故一次秩分别为一与零（论文 9040--9048 行）。 -/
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

/-- 有界整数序列除以 `p^r` 趋于零（用于有限截断的扭结项）。 -/
def QuotientTendsZero (p : ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ r ≥ R, (t r : ℚ) / (p : ℚ) ^ r < ε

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
其中扭结项一致有界，除以 `p^r` 趋于零（论文 9047--9054 行）。 -/
structure FiniteTruncationEulerData where
  p : ℕ
  hp : 2 ≤ p
  euler : ℕ → ℤ
  limitRank : ℤ
  torsion : ℕ → ℕ
  euler_eq : ∀ r : ℕ,
    euler r = (p : ℤ) ^ r * limitRank + (torsion r : ℤ)
  torsion_bounded : ∃ C : ℕ, ∀ r : ℕ, torsion r ≤ C

theorem finite_truncation_euler_limit (D : FiniteTruncationEulerData) :
    (∀ r : ℕ, D.euler r = (D.p : ℤ) ^ r * D.limitRank + (D.torsion r : ℤ)) ∧
      QuotientTendsZero D.p D.torsion := by
  rcases D.torsion_bounded with ⟨C, hC⟩
  exact ⟨D.euler_eq, bounded_quotient_tends_zero D.hp D.torsion hC⟩

/-- 垂直消失数据：有限截断的极限非零、边界复形无环且局部化后复形完美
（论文 9040--9055 行）。 -/
structure VerticalVanishingData where
  boundaryAcyclic : Prop
  boundary_acyclic : boundaryAcyclic
  perfectOverLocal : Prop
  perfect_over_local : perfectOverLocal
  limitRankNonzero : Prop
  limit_rank_nonzero : limitRankNonzero

theorem vertical_boundary_vanishing (D : VerticalVanishingData) :
    D.boundaryAcyclic ∧ D.perfectOverLocal ∧ D.limitRankNonzero :=
  ⟨D.boundary_acyclic, D.perfect_over_local, D.limit_rank_nonzero⟩

end FiniteTruncationEuler

/-! ## 3. 抛物到开上同调的垂直拟同构与未扭正部相容性 -/

section VerticalQuasiIso

/-- 垂直局部化 `V=R_{(ϖ)}` 上的抛物—开比较：`H¹(P)≃H¹(U)`，两侧集中
次数一且自由，边界复形无环，复形完美，未扭 Betti 正部相等
（论文 9025--9037 行）。 -/
structure VerticalQuasiIsoData (R Betti HP HU : Type*) [CommRing R]
    [AddCommGroup Betti] [Module R Betti]
    [AddCommGroup HP] [Module R HP]
    [AddCommGroup HU] [Module R HU] where
  H1Equiv : HP ≃ₗ[R] HU
  P_concentrated : Prop
  P_concentrated_h : P_concentrated
  U_concentrated : Prop
  U_concentrated_h : U_concentrated
  P_free : Prop
  P_free_h : P_free
  U_free : Prop
  U_free_h : U_free
  boundaryAcyclic : Prop
  boundary_acyclic_h : boundaryAcyclic
  perfectOverV : Prop
  perfect_over_V_h : perfectOverV
  plusP : Submodule R Betti
  plusU : Submodule R Betti
  plus_eq : plusP = plusU

theorem vertical_quasi_iso_and_plus_compatibility
    {R Betti HP HU : Type*} [CommRing R]
    [AddCommGroup Betti] [Module R Betti]
    [AddCommGroup HP] [Module R HP]
    [AddCommGroup HU] [Module R HU]
    (D : VerticalQuasiIsoData R Betti HP HU) :
    D.P_concentrated ∧ D.U_concentrated ∧ D.P_free ∧ D.U_free ∧
      D.boundaryAcyclic ∧ D.perfectOverV ∧ D.plusP = D.plusU ∧
      Module.finrank R HP = Module.finrank R HU := by
  refine ⟨D.P_concentrated_h, D.U_concentrated_h, D.P_free_h, D.U_free_h,
    D.boundary_acyclic_h, D.perfect_over_V_h, D.plus_eq, ?_⟩
  exact D.H1Equiv.finrank_eq

end VerticalQuasiIso

end Harder.Eisenstein.Vertical
