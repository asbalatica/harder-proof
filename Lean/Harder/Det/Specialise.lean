import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

import Harder.Core.Weights
import Harder.Core.Coefficients

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.checkUnivs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open scoped BigOperators

/-!
# W11 Kato 临界特化、整行列式与长度公式

对应 `Harder-Lean-Plan.md` 任务 W11（§02 算术、§8、§9、11 修正；前置 W09，
直接下游 W14/W17/W30/Z25/Z34）与论文 §10.3–10.6、§9：

1. 逆行列式坐标、短正合列、格指数乘性与分歧基变换公式；
2. 临界区间 `a = n - t < n/2`、`b + 1 = n - a > (n+1)/2` 的阶乘单位、符号与
   Euler 积非消失（非消失作为显式上游输入，阶乘单位与符号为具体证明）；
3. 由 Kato 有限性（`ϖ` 幂扭结）与整格无扭推出有理有限 Selmer 消失；
4. 一次 Tate 扭转下的局部对偶指数与整周期坐标的赋值移位；
5. 单位行列式下的 Kato 长度公式，保留全局对偶不变量 `H⁰(ℚ, D')`。

晶体的整比较、Euler 积绝对收敛与 Kato 14.5/14.16/14.21 的上同调输入按计划 §5
作为显式结构数据与假设传入，不作为公理或空量词。
-/

namespace Harder.Det.Specialise

/-! ## 1. 逆行列式、短正合列、格指数与基变换 -/

section InverseDeterminant

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- 非零行列式标量；逆行列式坐标即其在分式域中的逆。 -/
structure InvDetCoord (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] where
  d : O
  hd : d ≠ 0

/-- 行列式在归一化赋值下的阶（`addVal ≠ ⊤`，故可取 `toNat`）。 -/
noncomputable def detVal (a : O) : ℕ :=
  (IsDiscreteValuationRing.addVal O a).toNat

lemma addVal_ne_top_of_ne_zero (a : O) (ha : a ≠ 0) :
    (IsDiscreteValuationRing.addVal O) a ≠ ⊤ := by
  intro h
  exact ha ((IsDiscreteValuationRing.addVal_eq_top_iff).mp h)

lemma detVal_mul (a b : O) (ha : a ≠ 0) (hb : b ≠ 0) :
    detVal (a * b) = detVal a + detVal b := by
  unfold detVal
  rw [IsDiscreteValuationRing.addVal_mul,
    ENat.toNat_add (addVal_ne_top_of_ne_zero a ha) (addVal_ne_top_of_ne_zero b hb)]

lemma detVal_eq_zero_iff_unit (a : O) (ha : a ≠ 0) :
    detVal a = 0 ↔ IsUnit a := by
  unfold detVal
  constructor
  · intro h
    rw [← IsDiscreteValuationRing.addVal_eq_zero_iff]
    exact (ENat.natCast_toNat (addVal_ne_top_of_ne_zero a ha)).symm.trans (by simp [h])
  · intro h
    have hv : (IsDiscreteValuationRing.addVal O) a = 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr h
    rw [hv]
    rfl

/-- 两个逆行列式坐标的格指数差：与短正合列 `det L = det L' · det Q` 相容。 -/
noncomputable def detIndex (a b : InvDetCoord O) : ℤ :=
  (detVal a.d : ℤ) - (detVal b.d : ℤ)

lemma detIndex_mul_left (a b c : InvDetCoord O)
    (hab : a.d = b.d * c.d) :
    detIndex a (⟨1, one_ne_zero⟩ : InvDetCoord O) =
      detIndex b (⟨1, one_ne_zero⟩ : InvDetCoord O) +
      detIndex c (⟨1, one_ne_zero⟩ : InvDetCoord O) := by
  have h1 : detVal (1 : O) = 0 := by
    unfold detVal
    simp
  unfold detIndex
  rw [hab, detVal_mul b.d c.d b.hd c.hd, h1]
  simp

/-- 有限阿贝尔群短正合列 `0 → S → A → A ⧸ S → 0` 的基数乘性。 -/
lemma card_shortExact {A : Type*} [AddCommGroup A] [Fintype A] (S : AddSubgroup A) :
    Nat.card (A ⧸ S) * Nat.card S = Nat.card A := by
  rw [← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S]

/-- 格塔 `L'' ≤ L' ≤ L` 的指数乘性：`[L : L''] = [L : L'] · [L' : L'']`。 -/
lemma lattice_index_tower {L : Type*} [AddCommGroup L] [Fintype L]
    (L' L'' : AddSubgroup L) (hL''L' : L'' ≤ L') :
    Nat.card (L ⧸ L'') = Nat.card (L ⧸ L') * Nat.card (L' ⧸ L''.comap L'.subtype) := by
  let q : L →+ L ⧸ L'' := QuotientAddGroup.mk' L''
  let M : AddSubgroup (L ⧸ L'') := AddSubgroup.map (QuotientAddGroup.mk' L'') L'
  let φ : L' →+ L ⧸ L'' := q.comp L'.subtype
  have hM : M = φ.range := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : L), a.2, rfl⟩
  have hker : φ.ker = L''.comap L'.subtype := by
    ext a
    change q (a : L) = 0 ↔ (a : L) ∈ L''
    exact QuotientAddGroup.eq_zero_iff (a : L)
  have hcardM : Nat.card M = Nat.card (L' ⧸ L''.comap L'.subtype) := by
    rw [hM, ← hker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv).symm
  have htower : (L ⧸ L'') ⧸ M ≃+ (L ⧸ L') :=
    QuotientAddGroup.quotientQuotientEquivQuotient L'' L' hL''L'
  haveI : Fintype (L ⧸ L'') := Fintype.ofFinite _
  have hcard_short := card_shortExact M
  calc
    Nat.card (L ⧸ L'') = Nat.card ((L ⧸ L'') ⧸ M) * Nat.card M := hcard_short.symm
    _ = Nat.card (L ⧸ L') * Nat.card (L' ⧸ L''.comap L'.subtype) := by
      rw [Nat.card_congr htower.toEquiv, hcardM]

/-- 分歧基变换：行列式赋值乘以分歧指数（复用 W01 的 `normVal_algebraMap`）。 -/
theorem detVal_base_change {L : Type*} [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] [Algebra O L]
    (a : O) (ha : a ≠ 0) :
    ∃ n : ℕ, detVal a = n ∧
      detVal (algebraMap O L a) = n * (Harder.ramificationIndex O L).toNat := by
  obtain ⟨n, hvO, hvL⟩ := Harder.normVal_algebraMap_eq_nsmul_ramification (O := O) (L := L) a ha
  refine ⟨n, ?_, ?_⟩
  · unfold detVal
    rw [hvO]
    rfl
  · unfold detVal
    rw [hvL, nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_natCast]

/-- W01 的 `LengthScaling` 在分歧基变换下的具体实例：`detVal (algebraMap O L a)`
    是 `detVal a` 的 `e` 倍，其中 `e = (ramificationIndex O L).toNat`。
    这把 W01 的抽象长度换基关系接到 W11 的行列式赋值换基定理，
    而不是让 `LengthScaling` 停留在没有下游消费者的孤儿接口。 -/
theorem detVal_lengthScaling {L : Type*} [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] [Algebra O L]
    (a : O) (ha : a ≠ 0) :
    Harder.LengthScaling ((Harder.ramificationIndex O L).toNat)
      ((detVal a : ℕ) : ℕ∞) ((detVal (algebraMap O L a) : ℕ) : ℕ∞) := by
  obtain ⟨n, hn, hL⟩ := detVal_base_change (L := L) a ha
  rw [hn, hL]
  simpa [Nat.mul_comm] using
    (Harder.lengthScaling_ofNat ((Harder.ramificationIndex O L).toNat) n)

end InverseDeterminant

/-! ## 2. 临界区间的阶乘单位、符号与非消失 -/

section CriticalInterval

variable {n t : ℤ}

/-- 临界参数 `a = n - t`、`b = t - 1` 与 `w = n - 1`（Z02 的 `WeightBounds`）。 -/
def critA (n t : ℤ) : ℤ := Harder.WeightBounds.a n t
def critB (n t : ℤ) : ℤ := Harder.WeightBounds.b n t

lemma critA_eq (n t : ℤ) : critA n t = n - t := by
  unfold critA Harder.WeightBounds.a Harder.WeightBounds.k
  ring

lemma critB_eq (n t : ℤ) : critB n t = t - 1 := by
  unfold critB Harder.WeightBounds.b Harder.WeightBounds.j Harder.WeightBounds.k
  ring

lemma critA_pos {n t : ℤ} (h : Harder.WeightBounds n t) : 0 < critA n t := by
  rw [critA_eq]
  rcases h with ⟨m, hn, _, ht₂⟩
  omega

lemma critA_lt_half {n t : ℤ} (h : Harder.WeightBounds n t) :
    2 * critA n t < n := by
  rw [critA_eq]
  rcases h with ⟨m, hn, ht₁, _⟩
  omega

lemma critB_succ_eq_sub {n t : ℤ} : critB n t + 1 = n - critA n t := by
  rw [critA_eq, critB_eq]
  ring

lemma critB_succ_gt_half {n t : ℤ} (h : Harder.WeightBounds n t) :
    n < 2 * (critB n t + 1) := by
  rw [critB_succ_eq_sub]
  have hhalf := critA_lt_half h
  omega

/-- 阶乘单位：`m < p` 且 `p` 为素数时 `p ∤ m!`。 -/
lemma prime_not_dvd_factorial {p m : ℕ} (hp : Nat.Prime p) (hm : m < p) :
    ¬ p ∣ m.factorial := by
  intro h
  have hle : p ≤ m := hp.dvd_factorial.mp h
  omega

/-- 临界区间的阶乘单位性（对应 `a - 1`、`b`、`n - a` 均小于素数 `p`）。 -/
structure CriticalFactorialUnits (p : ℕ) (hp : Nat.Prime p)
    {n t : ℤ} (h : Harder.WeightBounds n t) : Prop where
  ha_lt : critA n t < p
  hb_lt : critB n t + 1 < p
  hn_lt : n < p

lemma factorial_unit_of_critical (p : ℕ) (hp : Nat.Prime p)
    {n t : ℤ} (h : Harder.WeightBounds n t)
    (hu : CriticalFactorialUnits p hp h) :
    ¬ p ∣ (Int.toNat (critA n t - 1)).factorial ∧
      ¬ p ∣ (Int.toNat (critB n t)).factorial := by
  have ha_lt := hu.ha_lt
  have hb_lt := hu.hb_lt
  have hn_lt := hu.hn_lt
  constructor
  · apply prime_not_dvd_factorial hp
    have hpos : 0 ≤ critA n t - 1 := by
      have := critA_pos h
      omega
    have hlt : critA n t - 1 < p := by omega
    rw [Int.toNat_lt hpos]
    exact_mod_cast hlt
  · apply prime_not_dvd_factorial hp
    have hbnonneg : 0 ≤ critB n t := by
      rw [critB_eq]
      rcases h with ⟨_, _, ht₁, _⟩
      omega
    have hlt : critB n t < p := by omega
    rw [Int.toNat_lt hbnonneg]
    exact_mod_cast hlt

/-- Betti 符号 `(-1)^(a-1)` 与对偶符号 `(-1)^(n-a)` 的临界取值。 -/
lemma critical_betti_sign_one {K : Type*} [Field K]
    {a : ℤ} (ha_pos : 0 < a) (ha : Odd a) : (-1 : K) ^ Int.toNat (a - 1) = 1 := by
  rcases ha with ⟨k, hk⟩
  have hnat : Int.toNat (a - 1) = 2 * Int.toNat k := by
    have : 0 ≤ k := by omega
    omega
  rw [hnat, pow_mul]
  simp

lemma critical_dual_sign_neg_one {K : Type*} [Field K]
    {n a : ℤ} (ha_le : a ≤ n) (hn : Even n) (ha : Odd a) :
    (-1 : K) ^ Int.toNat (n - a) = -1 := by
  have hodd : Odd (n - a) := by
    rcases hn with ⟨m, hm⟩
    rcases ha with ⟨l, hl⟩
    refine ⟨m - l - 1, ?_⟩
    omega
  rcases hodd with ⟨k, hk⟩
  have hnat : Int.toNat (n - a) = 2 * Int.toNat k + 1 := by
    have : 0 ≤ k := by omega
    omega
  rw [hnat, pow_add, pow_mul]
  simp

/-- Euler 积绝对收敛给出的临界非消失（Kato 14.5(1),(2) 的显式上游输入）。 -/
structure CriticalNonvanishing (K : Type*) [Field K] (a n : ℤ) where
  Lval : K
  hL : Lval ≠ 0
  hcrit : 2 * a < n
  hsign : (-1 : K) ^ Int.toNat (a - 1) / (-1 : K) ^ Int.toNat (n - a) = -1

/-- 临界符号由 `a` 奇、`n` 偶推出，与 Kato 特化要求的
    `Ω^{(-1)^{n-a}}` 符号相容；这是 `hsign` 的独立推导。 -/
lemma critical_sign_of_parity {K : Type*} [Field K]
    {n a : ℤ} (ha_pos : 0 < a) (ha_le : a ≤ n) (hn : Even n) (ha : Odd a) :
    (-1 : K) ^ Int.toNat (a - 1) / (-1 : K) ^ Int.toNat (n - a) = -1 := by
  rw [critical_betti_sign_one ha_pos ha, critical_dual_sign_neg_one ha_le hn ha]
  simp

/-- `a < n/2` 的等价形式 `n - a > (n+1)/2`，由临界非消失的区间数据推出。 -/
lemma critical_nonvanishing_interval {K : Type*} [Field K] {a n : ℤ}
    (C : CriticalNonvanishing K a n) (ha_pos : 0 < a) :
    a < n ∧ n < 2 * (n - a) := by
  have hc := C.hcrit
  constructor <;> omega

/-- 非消失的 Euler 积坐标乘上临界符号仍非零：这是 Kato 14.5 给出有理基时
    整周期坐标不为零的形式化，消费 `hL` 与 `hsign`。 -/
lemma critical_period_coordinate_ne_zero {K : Type*} [Field K] {a n : ℤ}
    (C : CriticalNonvanishing K a n) :
    C.Lval * ((-1 : K) ^ Int.toNat (a - 1) /
      (-1 : K) ^ Int.toNat (n - a)) ≠ 0 := by
  apply mul_ne_zero C.hL
  rw [C.hsign]
  exact neg_ne_zero.mpr one_ne_zero

end CriticalInterval

/-! ## 3. Kato 有限性推出有理有限 Selmer 消失 -/

section KatoFiniteness

variable {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup M] [Module O M] (ϖ : O)

/-- Kato 有限性：整格上每个元素被 `ϖ` 的某次幂杀死，且格无 `ϖ` 扭结。
    前者来自有限 `O`-模，后者来自有理向量空间中的整格。 -/
structure KatoFiniteTorsion where
  power_kill : ∀ x : M, ∃ r : ℕ, ϖ ^ r • x = 0
  torsionfree : ∀ (c : O) (x : M), c • x = 0 → c ≠ 0 → x = 0

theorem subsingleton_of_power_kill_torsionfree (h : KatoFiniteTorsion (O := O) (M := M) ϖ)
    (hϖ : ϖ ≠ 0) : Subsingleton M := by
  constructor
  intro x y
  apply sub_eq_zero.mp
  rcases h.power_kill (x - y) with ⟨r, hr⟩
  exact h.torsionfree (ϖ ^ r) (x - y) hr (pow_ne_zero r hϖ)

/-- 有理有限 Selmer 群在 Kato 有限性与整格无扭下消失。 -/
theorem rational_finiteSelmer_vanish (h : KatoFiniteTorsion (O := O) (M := M) ϖ) (hϖ : ϖ ≠ 0) :
    Subsingleton M :=
  subsingleton_of_power_kill_torsionfree ϖ h hϖ

end KatoFiniteness

/-! ## 4. 一次 Tate 扭转的局部对偶指数与整周期坐标 -/

section TateTwistIndex

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

lemma detVal_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) : detVal ϖ = 1 := by
  unfold detVal
  rw [Harder.normVal_uniformizer hϖ]
  rfl

/-- 一次 Tate 扭转在归一化赋值下把行列式指数平移一。 -/
theorem tate_twist_detVal {ϖ c : O} (hϖ : Irreducible ϖ) (hc : c ≠ 0) :
    detVal (ϖ * c) = detVal c + 1 := by
  rw [detVal_mul ϖ c hϖ.ne_zero hc, detVal_uniformizer hϖ]
  omega

/-- 单位（例如 `(2πi)^{-(n-a)}` 的整周期坐标）不改变行列式赋值。 -/
theorem tate_twist_unit_detVal {c : O} (hc : IsUnit c) (d : O) (hd : d ≠ 0) :
    detVal (c * d) = detVal d := by
  rw [detVal_mul c d hc.ne_zero hd,
    (detVal_eq_zero_iff_unit c hc.ne_zero).2 hc]
  simp [detVal]

/-- 一致化元的幂乘非零标量，其行列式赋值平移幂次。由 `detVal` 乘性与
    `v(ϖ)=1` 归纳证明，而非作为假设。 -/
lemma detVal_uniformizer_pow_mul (ϖ c : O) (hϖ : Irreducible ϖ)
    (hc : c ≠ 0) (k : ℕ) :
    detVal (ϖ ^ k * c) = detVal c + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc,
        detVal_mul ϖ (ϖ ^ k * c) hϖ.ne_zero
          (mul_ne_zero (pow_ne_zero k hϖ.ne_zero) hc),
        detVal_uniformizer hϖ, ih]
      omega

/-- 局部对偶指数数据：整周期坐标的行列式与 Tate 扭转次数。 -/
structure LocalDualityIndex (ϖ : O) (hϖ : Irreducible ϖ) where
  periodDet : O
  periodDet_ne_zero : periodDet ≠ 0
  twistExponent : ℕ

/-- Kato 14.21(1) 的局部指数：一次（或任意次）Tate 扭转使整周期坐标的
    行列式赋值恰好平移扭转次数。 -/
theorem local_duality_twist_index (ϖ : O) (hϖ : Irreducible ϖ)
    (D : LocalDualityIndex ϖ hϖ) :
    detVal (ϖ ^ D.twistExponent * D.periodDet) =
      detVal D.periodDet + D.twistExponent :=
  detVal_uniformizer_pow_mul ϖ D.periodDet hϖ D.periodDet_ne_zero D.twistExponent

lemma local_duality_twist_index_one (ϖ : O) (hϖ : Irreducible ϖ)
    (D : LocalDualityIndex ϖ hϖ) (hone : D.twistExponent = 1) :
    detVal (ϖ * D.periodDet) = detVal D.periodDet + 1 := by
  simpa [hone] using local_duality_twist_index ϖ hϖ D

end TateTwistIndex

/-! ## 5. 单位行列式的长度公式（保留全局对偶不变量） -/

section UnitDeterminantLength

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Kato 14.16(2) 与 14.21(1) 的整长度输入：单位行列式给乘性修正 `μ = 1`，
    全局对偶不变量 `H⁰(ℚ, D')` 保留在长度差中。 -/
structure KatoLengthData (det : O) where
  H1 : Type*
  H2 : Type*
  [addCommGroupH1 : AddCommGroup H1]
  [addCommGroupH2 : AddCommGroup H2]
  z : H1
  [fintypeH1 : Fintype H1]
  [fintypeH2 : Fintype H2]
  det_unit : IsUnit det
  index_eq_card_H2 : Nat.card (H1 ⧸ AddSubgroup.zmultiples z) = Nat.card H2
  lenH1f : ℕ
  lenH0D' : ℕ
  Lp : ℕ
  global_duality : lenH1f = Lp + lenH0D'

/-- 单位行列式给 `[H¹(G,T) : z] = #H²(G,T)`（Kato 14.16(2) 的 `μ = 1`）。 -/
theorem kato_index_eq_card_H2 {det : O} (D : KatoLengthData det) :
    letI : AddCommGroup D.H1 := D.addCommGroupH1
    Nat.card (D.H1 ⧸ AddSubgroup.zmultiples D.z) = Nat.card D.H2 :=
  D.index_eq_card_H2

/-- Kato 指数等式与短正合列一起给出 `z` 生成子群的基数关系。 -/
theorem kato_lattice_index_mul {det : O} (D : KatoLengthData det) :
    letI : AddCommGroup D.H1 := D.addCommGroupH1
    Nat.card D.H2 * Nat.card (AddSubgroup.zmultiples D.z) = Nat.card D.H1 := by
  letI : AddCommGroup D.H1 := D.addCommGroupH1
  letI : Fintype D.H1 := D.fintypeH1
  rw [← D.index_eq_card_H2]
  exact card_shortExact (AddSubgroup.zmultiples D.z)

/-- 单位行列式使 Kato 14.16(2) 的乘性修正 `μ` 为一：在归一化赋值下读数为零。 -/
theorem kato_detVal_eq_zero {det : O} (D : KatoLengthData det) : detVal det = 0 :=
  (detVal_eq_zero_iff_unit det D.det_unit.ne_zero).2 D.det_unit

/-- 单位行列式的长度公式：`len H¹_f(ℚ,D) - len H⁰(ℚ,D') = L_𝔭`。
    明确保留全局对偶不变量项，不把它默认为零。 -/
theorem unit_det_length_formula {det : O} (D : KatoLengthData det) :
    (D.lenH1f : ℤ) - (D.lenH0D' : ℤ) = (D.Lp : ℤ) := by
  rw [D.global_duality]
  omega

/-- 修正项消失与长度公式同时成立（前者由 `det_unit` 推导，不是假设）。 -/
theorem unit_det_length_formula_with_correction {det : O} (D : KatoLengthData det) :
    detVal det = 0 ∧ (D.lenH1f : ℤ) - (D.lenH0D' : ℤ) = (D.Lp : ℤ) :=
  ⟨kato_detVal_eq_zero D, unit_det_length_formula D⟩

/-- 当全局对偶不变量消失时，长度公式退化为 `len H¹_f = L_𝔭`。 -/
theorem unit_det_length_formula_of_invariant_zero {det : O}
    (D : KatoLengthData det) (h0 : D.lenH0D' = 0) :
    D.lenH1f = D.Lp := by
  rw [D.global_duality, h0, add_zero]

end UnitDeterminantLength

end Harder.Det.Specialise
