import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Harder.Core.Spin
import Harder.Core.Weights
import Harder.Core.Conventions

set_option linter.style.haveILetI false

open Polynomial

namespace Harder

/-! # W03 · 临界值、公共剩余域与主定理见证

本文件形式化三件事：系数合成域上素理想的收缩与公共剩余域嵌入相容；整周期
生成元的单位换基不改变临界值的整除性；具有同一见证 `(F, 𝔓)` 的全素数同余
与域外同余及其遗忘映射。素数下方的解析与自守输入保留为显式命题参数，不
作为公理或未解释常量。
-/

/-! ## 1. 系数合成域、上方素理想与公共剩余域 -/

section Residue

variable {A O : Type*} [CommRing A] [CommRing O] (ι : A →+* O)

/-- 合成整环 `O` 中素理想 `P` 向系数环 `A` 收缩后的剩余域 `A ⧸ P.comap ι`
自然嵌入公共剩余域 `O ⧸ P`；收缩理想的定义保证商映射良定。 -/
def residueContraction (P : Ideal O) : A ⧸ P.comap ι →+* O ⧸ P :=
  Ideal.Quotient.lift (P.comap ι) ((Ideal.Quotient.mk P).comp ι) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)

@[simp] theorem residueContraction_mk (P : Ideal O) (x : A) :
    residueContraction ι P (Ideal.Quotient.mk (P.comap ι) x) =
      Ideal.Quotient.mk P (ι x) := rfl

/-- 收缩嵌入是单射。证明只用商映射的核计算与 `Ideal.mem_comap`，不依赖
「域中素理想必为 ⊥」，因此公共剩余域 `O ⧸ P` 保持非平凡。 -/
theorem residueContraction_injective (P : Ideal O) :
    Function.Injective (residueContraction ι P) := by
  intro y₁ y₂ h
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [residueContraction_mk] at h
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_comap]
  simpa only [map_sub] using h

end Residue

/-- 两个系数环经收缩进入同一公共剩余域时的相容性：同一个 `P` 上
`A` 与 `A'` 的像由同一商映射给出。 -/
theorem residueContraction_compatible {A A' O : Type*}
    [CommRing A] [CommRing A'] [CommRing O]
    (ι₁ : A →+* O) (ι₂ : A' →+* O) (P : Ideal O) (x : A) (y : A') :
    residueContraction ι₁ P (Ideal.Quotient.mk (P.comap ι₁) x) =
      residueContraction ι₂ P (Ideal.Quotient.mk (P.comap ι₂) y) ↔
      Ideal.Quotient.mk P (ι₁ x) = Ideal.Quotient.mk P (ι₂ y) := by
  simp

/-- 系数合成数据（论文 §1.1、§1.4）：整数环层级的合成整环 `O` 上位于
`𝔭 | p` 的素理想 `𝔓`，以及两侧系数域整数环 `Of`、`OF` 到 `O` 的映射。
`𝔓` 不在域里取值，公共剩余域 `O ⧸ 𝔓` 是特征 `p` 的整域。 -/
structure CompositumPrime (Of OF O : Type*)
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O] where
  ιf : Of →+* O
  ιF : OF →+* O
  P : Ideal O
  hP : P.IsPrime
  pf : Ideal Of
  pF : Ideal OF
  /-- `𝔓` 在两侧系数环上的收缩恰为给定素理想。 -/
  comap_f : P.comap ιf = pf
  comap_F : P.comap ιF = pF
  p : ℕ
  hp : p.Prime
  /-- `𝔭 | p`。 -/
  p_mem_pf : (p : Of) ∈ pf

namespace CompositumPrime

variable {Of OF O : Type*} [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O]
  (C : CompositumPrime Of OF O)

theorem comap_prime_f : (C.P.comap C.ιf).IsPrime := by
  letI : C.P.IsPrime := C.hP
  infer_instance
theorem comap_prime_F : (C.P.comap C.ιF).IsPrime := by
  letI : C.P.IsPrime := C.hP
  infer_instance

/-- 两侧收缩理想的素性由 `𝔓` 的素性与收缩关系推出，不再作为未使用的
    独立假设；这保证公共剩余域的非平凡性只依赖 `hP`。 -/
theorem pf_prime : C.pf.IsPrime := by
  rw [← C.comap_f]
  exact C.comap_prime_f

theorem pF_prime : C.pF.IsPrime := by
  rw [← C.comap_F]
  exact C.comap_prime_F

theorem contraction_injective_f :
    Function.Injective (residueContraction C.ιf C.P) :=
  residueContraction_injective C.ιf C.P

theorem contraction_injective_F :
    Function.Injective (residueContraction C.ιF C.P) :=
  residueContraction_injective C.ιF C.P

/-- 公共剩余域：合成整环模 `𝔓`，同时接收两侧系数环的收缩剩余域。 -/
abbrev ResidueField := O ⧸ C.P

/-- 公共剩余域非平凡（由 `𝔓` 为真素理想，而非在域中取素理想）。 -/
theorem residue_nontrivial : (0 : C.ResidueField) ≠ 1 := by
  letI : C.P.IsPrime := C.hP
  exact zero_ne_one

/-- 公共剩余域是整域。 -/
theorem residue_isDomain : IsDomain C.ResidueField := by
  letI : C.P.IsPrime := C.hP
  infer_instance

/-- `𝔓` 位于 `p` 上方：由 `𝔭 | p` 与收缩关系推出 `(p : O) ∈ 𝔓`。 -/
theorem p_mem_P : (C.p : O) ∈ C.P := by
  have h : (C.p : Of) ∈ C.P.comap C.ιf := by
    simpa [C.comap_f] using C.p_mem_pf
  simpa using h

/-- 公共剩余域的特征为 `p`：这是 `𝔭 | p` 的推论，不是额外假设。 -/
theorem residue_char : (C.p : C.ResidueField) = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr C.p_mem_P

/-- 特征恰为 `p`（而非只证 `(p : O⧸𝔓) = 0`）：由 `𝔓` 为真素理想得
    剩余域非平凡，故 `ringChar` 不可能是 `1`；`p` 为素数则 `ringChar | p`
    的因子只能是 `1` 或 `p`。这排除了特征 `1` 的平凡商环。 -/
theorem residue_char_exact : ringChar C.ResidueField = C.p := by
  letI : C.P.IsPrime := C.hP
  have hdiv : ringChar C.ResidueField ∣ C.p :=
    (ringChar.spec C.ResidueField C.p).mp C.residue_char
  rcases C.hp.eq_one_or_self_of_dvd (ringChar C.ResidueField) hdiv with h | h
  · exfalso
    have hdiv1 : ringChar C.ResidueField ∣ 1 := by
      rw [h]
    have h10 : ((1 : ℕ) : C.ResidueField) = 0 :=
      (ringChar.spec C.ResidueField 1).mpr hdiv1
    have h01 : (0 : C.ResidueField) = 1 := by simpa using (Eq.symm h10)
    exact C.residue_nontrivial h01
  · exact h

/-- 特征恰为 `p` 的 `CharP` 实例形式。 -/
theorem residue_charP : CharP C.ResidueField C.p := by
  rw [← C.residue_char_exact]
  exact ringChar.charP C.ResidueField

/-- 两侧收缩到同一公共剩余域的相容性。 -/
theorem contraction_compatible (x : Of) (y : OF) :
    residueContraction C.ιf C.P (Ideal.Quotient.mk (C.P.comap C.ιf) x) =
      residueContraction C.ιF C.P (Ideal.Quotient.mk (C.P.comap C.ιF) y) ↔
      Ideal.Quotient.mk C.P (C.ιf x) = Ideal.Quotient.mk C.P (C.ιF y) := by
  simp

end CompositumPrime

/-! ## 2. 整周期生成元、临界值数据与单位换基 -/

/-- 整周期生成元 `Ω` 与临界值代数分子 `Lalg` 的共同整模型。`s = k + j`
记录临界点；上游关于 Kato 周期映射与代数化 `L` 值的整性结论以显式命题
参数给出，不内置于结构字段。 -/
structure CriticalValueData (O : Type*) [CommRing O] where
  Ω : O
  Lalg : O
  s : ℕ

namespace CriticalValueData

variable {O : Type*} [CommRing O]

/-- `𝔭` 整除临界值商 `Lalg / Ω`：存在 `𝔭` 中元素 `q` 使 `Lalg = q * Ω`。 -/
def PeriodDivides (P : Ideal O) (D : CriticalValueData O) : Prop :=
  ∃ q ∈ P, D.Lalg = q * D.Ω

/-- 单位换基（把整周期生成元乘 `O` 的单位）不改变整除性。 -/
theorem PeriodDivides_unit_mul (P : Ideal O) (D : CriticalValueData O) (u : Oˣ) :
    PeriodDivides P D ↔ PeriodDivides P { D with Ω := (u : O) * D.Ω } := by
  constructor
  · rintro ⟨q, hqP, hq⟩
    refine ⟨(↑u⁻¹ : O) * q, P.mul_mem_left (↑u⁻¹ : O) hqP, ?_⟩
    have hunit : (↑u⁻¹ : O) * (u : O) = 1 := Units.inv_mul u
    calc
      D.Lalg = q * D.Ω := hq
      _ = 1 * (q * D.Ω) := by rw [one_mul]
      _ = ((↑u⁻¹ : O) * (u : O)) * (q * D.Ω) := by rw [hunit]
      _ = ((↑u⁻¹ : O) * q) * ((u : O) * D.Ω) := by ring
  · rintro ⟨q', hq'P, hq'⟩
    refine ⟨(u : O) * q', P.mul_mem_left (u : O) hq'P, ?_⟩
    calc
      D.Lalg = q' * ((u : O) * D.Ω) := hq'
      _ = ((u : O) * q') * D.Ω := by ring

/-- 若整周期生成元本身为单位，则 `Lalg / Ω ∈ 𝔭` 等价于 `Lalg ∈ 𝔭`。 -/
theorem periodDivides_unit_generator (P : Ideal O) (Ω : Oˣ) (C : O) :
    (∃ q ∈ P, C = q * (Ω : O)) ↔ C ∈ P := by
  constructor
  · rintro ⟨q, hqP, rfl⟩
    exact P.mul_mem_right (Ω : O) hqP
  · intro hC
    refine ⟨C * (↑Ω⁻¹ : O), P.mul_mem_right (↑Ω⁻¹ : O) hC, ?_⟩
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- 临界值数据的周期换基保持同一 `s` 与 `Lalg`。 -/
def rebase (D : CriticalValueData O) (u : Oˣ) : CriticalValueData O :=
  { D with Ω := (u : O) * D.Ω }

@[simp] theorem rebase_s (D : CriticalValueData O) (u : Oˣ) : (D.rebase u).s = D.s := rfl
@[simp] theorem rebase_Lalg (D : CriticalValueData O) (u : Oˣ) :
    (D.rebase u).Lalg = D.Lalg := rfl

theorem PeriodDivides_rebase (P : Ideal O) (D : CriticalValueData O) (u : Oˣ) :
    PeriodDivides P D ↔ PeriodDivides P (D.rebase u) :=
  D.PeriodDivides_unit_mul P u

/-- 连续两次单位换基等价于一次换基，整除性保持不变。 -/
theorem PeriodDivides_rebase_mul (P : Ideal O) (D : CriticalValueData O) (u₁ u₂ : Oˣ) :
    PeriodDivides P D ↔ PeriodDivides P (D.rebase (u₁ * u₂)) := by
  rw [D.PeriodDivides_rebase P u₁, (D.rebase u₁).PeriodDivides_rebase P u₂]
  have hdata : (D.rebase u₁).rebase u₂ = D.rebase (u₁ * u₂) := by
    cases D
    simp [CriticalValueData.rebase, mul_comm, mul_left_comm]
  rw [hdata]

end CriticalValueData

/-! ## 3. 同一见证的全素数同余、域外同余与遗忘映射 -/

/-- 固定在见证量词之外的自旋 L 因子：给定 Siegel 形式 `F` 与素数 `ℓ`，
    给出 `L_ℓ(X,F,Spin)` 在公共剩余域上的约化。它不是 `CongruenceWitness`
    的字段，`∃ W` 不能重新选择它，因此同余不是可平凡满足的重述。 -/
abbrev SpinModel (κ Form : Type*) [Semiring κ] := Form → ℕ → Polynomial κ

/-- 主定理见证的共同数据：固定椭圆形式 `f` 的 Hecke 系数 `c`、Siegel 形式
    `F = form`、上方素理想在系数环上的收缩 `pIdeal`、临界值数据与剩余域上的
    约化 `φ`。推论 1.2 的 `(eq:harderdata)` 两个假设都在见证中：`p > n`
    由 `hpn` 给出，`𝔭 | Lalg(b+1,f)`（等价于 `L_𝔭 > 0`）由 `Lp_divides`
    给出。所有量词都放在见证之后，保证全素数同余与域外同余使用同一对
    `(F, 𝔓)`；素数下方的解析与自守输入仍保留为显式命题参数。 -/
structure CongruenceWitness (O κ Form : Type*) [CommRing O] [CommRing κ] where
  φ : O →+* κ
  form : Form
  c : ℕ → O
  /-- 推论 1.2 的原始权范围 `(n, t)`，由 Z02 的 `WeightBounds` 给出。 -/
  n : ℤ
  t : ℤ
  bounds : Harder.WeightBounds n t
  a : ℕ
  b : ℕ
  /-- 四标号指数与权范围对齐，不再是与同余对象无关的独立自然数。 -/
  ha : (a : ℤ) = Harder.WeightBounds.a n t
  hb : (b : ℤ) = Harder.WeightBounds.b n t
  p : ℕ
  hp_prime : p.Prime
  /-- `(eq:harderdata)` 第一个假设 `p_𝔭 > 2k+j-2 = n`。 -/
  hpn : n < (p : ℤ)
  /-- `𝔭`：系数环上由 `𝔓` 收缩得到的素理想，也是 `φ` 的核。 -/
  pIdeal : Ideal O
  h_pIdeal_prime : pIdeal.IsPrime
  ker_eq : RingHom.ker φ = pIdeal
  p_mem_pIdeal : (p : O) ∈ pIdeal
  /-- 临界值代数分子 `Lalg(k+j,f)` 与整周期生成元 `Ω`。 -/
  critical : CriticalValueData O
  /-- 临界点 `s` 即 `t = k+j = b+1`。 -/
  critical_s : (critical.s : ℤ) = t
  /-- `(eq:harderdata)` 第二个假设 `𝔭 | Lalg/Ω`，等价于 `L_𝔭 > 0`。 -/
  Lp_divides : CriticalValueData.PeriodDivides pIdeal critical

namespace CongruenceWitness

variable {O κ Form : Type*} [CommRing O] [CommRing κ]

/-- 单个素数 `ℓ` 处的自旋 `L` 因子同余：`F` 的（外部固定的）约化自旋
    多项式等于 `targetPoly (c ℓ) (ℓ^a) (ℓ^b)` 在公共剩余域的像，含 `ℓ = p`。 -/
def SpinCongruent (W : CongruenceWitness O κ Form)
    (spinL : SpinModel κ Form) (ℓ : ℕ) : Prop :=
  IsSpinLift W.φ (W.c ℓ) ((ℓ : O) ^ W.a) ((ℓ : O) ^ W.b) (spinL W.form ℓ)

/-- 展开同余：左边是自旋 L 因子本身，右边是整自旋目标多项式的约化。 -/
theorem spinCongruent_iff (W : CongruenceWitness O κ Form)
    (spinL : SpinModel κ Form) (ℓ : ℕ) :
    W.SpinCongruent spinL ℓ ↔
      spinL W.form ℓ =
        (Harder.targetPoly (W.c ℓ) ((ℓ : O) ^ W.a) ((ℓ : O) ^ W.b)).map W.φ := by
  rfl

/-- 公共剩余域的剩余特征为 `p`：由 `ker φ = 𝔭` 与 `p ∈ 𝔭` 推出，
    不是额外假设，也不需要 `κ` 是域。 -/
theorem residue_char_p (W : CongruenceWitness O κ Form) : (W.p : κ) = 0 := by
  have h := W.p_mem_pIdeal
  rw [← W.ker_eq, RingHom.mem_ker] at h
  simpa using h

/-- 全素数同余（量词顺序 `∃ W, W.p = p ∧ ∀ ℓ, ℓ.Prime → ...`，`spinL` 固定在外部）。 -/
def AllPrimes (spinL : SpinModel κ Form) (p : ℕ) : Prop :=
  ∃ W : CongruenceWitness O κ Form, W.p = p ∧ ∀ ℓ : ℕ, ℓ.Prime → W.SpinCongruent spinL ℓ

/-- 域外同余：只要求素数 `ℓ ≠ p`，与全素数同余共用同一个见证与同一个 `spinL`。 -/
def Away (spinL : SpinModel κ Form) (p : ℕ) : Prop :=
  ∃ W : CongruenceWitness O κ Form, W.p = p ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → W.SpinCongruent spinL ℓ

/-- 遗忘映射：`∀ ℓ`（素数）的同余直接给出 `∀ ℓ ≠ p`（素数）的同余，见证 `(F, 𝔓)` 不变。 -/
theorem forget_all_primes {p : ℕ} {spinL : SpinModel κ Form}
    (h : AllPrimes (O := O) (κ := κ) (Form := Form) spinL p) :
    Away (O := O) (κ := κ) (Form := Form) spinL p := by
  rcases h with ⟨W, hWp, hℓ⟩
  exact ⟨W, hWp, fun ℓ hprime _ => hℓ ℓ hprime⟩

/-- 遗忘映射保留见证的强形式：同时输出全素数与域外同余。 -/
theorem forget_all_primes_same_witness {p : ℕ} {spinL : SpinModel κ Form}
    (h : AllPrimes (O := O) (κ := κ) (Form := Form) spinL p) :
    ∃ W : CongruenceWitness O κ Form, W.p = p ∧
      (∀ ℓ : ℕ, ℓ.Prime → W.SpinCongruent spinL ℓ) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → W.SpinCongruent spinL ℓ) := by
  rcases h with ⟨W, hWp, hℓ⟩
  exact ⟨W, hWp, hℓ, fun ℓ hprime _ => hℓ ℓ hprime⟩

/-- 由全素数同余取一次项，得推论 1.2 的 Hecke 特征值同余。 -/
theorem coeff_one_eq (W : CongruenceWitness O κ Form) (spinL : SpinModel κ Form)
    {ℓ : ℕ} (hℓ : W.SpinCongruent spinL ℓ) :
    (spinL W.form ℓ).coeff 1 =
      -(W.φ (W.c ℓ) + W.φ ((ℓ : O) ^ W.a) + W.φ ((ℓ : O) ^ W.b)) :=
  Harder.isSpinLift_coeff_one W.φ (W.c ℓ) ((ℓ : O) ^ W.a)
    ((ℓ : O) ^ W.b) (spinL W.form ℓ) hℓ

/-- 见证的指数为正（由权范围的 `a ≥ 1`、`b > 0` 推出）。 -/
theorem a_pos (W : CongruenceWitness O κ Form) : 0 < W.a := by
  have h := W.bounds.a_pos
  rw [← W.ha] at h
  omega

theorem b_pos (W : CongruenceWitness O κ Form) : 0 < W.b := by
  have h := W.bounds.b_pos
  rw [← W.hb] at h
  omega

/-- 指数和 `w = a + b` 等于 `n - 1`（§06 推论 1.2），由权范围推出。 -/
theorem exponent_sum (W : CongruenceWitness O κ Form) :
    ((W.a + W.b : ℕ) : ℤ) = W.n - 1 := by
  rw [Nat.cast_add, W.ha, W.hb, Harder.WeightBounds.a_add_b,
    Harder.WeightBounds.w_eq_n_sub_one]

/-- 四标号顺序 `a < b < w`。 -/
theorem exponent_order (W : CongruenceWitness O κ Form) :
    W.a < W.b ∧ W.b < W.a + W.b := by
  constructor
  · have h := W.bounds.a_lt_b
    rw [← W.ha, ← W.hb] at h
    exact_mod_cast h
  · have h := W.bounds.b_lt_w
    have hw := Harder.WeightBounds.a_add_b W.n W.t
    rw [← W.hb] at h
    have hsum : ((W.a + W.b : ℕ) : ℤ) = Harder.WeightBounds.w W.n W.t := by
      rw [Nat.cast_add, W.ha, W.hb, hw]
    have : (W.b : ℤ) < ((W.a + W.b : ℕ) : ℤ) := by simpa [hsum] using h
    exact_mod_cast this

/-- `p > n` 且权至少 12 时，一级尖形式最低权给出 `p ≥ 13`；`hpn` 在此被消费。 -/
theorem p_ge_13 (W : CongruenceWitness O κ Form) (hn : (12 : ℤ) ≤ W.n) :
    (13 : ℤ) ≤ (W.p : ℤ) :=
  Harder.prime_lower_bound_int (p := (W.p : ℤ)) (n := W.n) W.hpn hn

/-- `p` 是素数，故 `p ≠ 0` 且 `2 ≤ p`。 -/
theorem p_ne_zero (W : CongruenceWitness O κ Form) : W.p ≠ 0 := W.hp_prime.ne_zero
theorem p_ge_two (W : CongruenceWitness O κ Form) : 2 ≤ W.p := W.hp_prime.two_le

/-- 二次项系数：`2 ℓ^w + c ℓ (ℓ^a + ℓ^b)`，其中 `w = a + b` 由见证的权数据确定。 -/
theorem coeff_two_eq (W : CongruenceWitness O κ Form) (spinL : SpinModel κ Form)
    {ℓ : ℕ} (hℓ : W.SpinCongruent spinL ℓ) :
    (spinL W.form ℓ).coeff 2 =
      2 * W.φ ((ℓ : O) ^ (W.a + W.b)) +
        W.φ (W.c ℓ) * (W.φ ((ℓ : O) ^ W.a) + W.φ ((ℓ : O) ^ W.b)) := by
  rw [Harder.isSpinLift_coeff W.φ (W.c ℓ) ((ℓ : O) ^ W.a)
    ((ℓ : O) ^ W.b) (spinL W.form ℓ) hℓ 2, Harder.targetPoly_coeff_two]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rw [pow_add]

/-- `p` 处的退化情形：剩余特征为 `p` 时 `u = v = 0`，一次项只剩负
Hecke 特征值；与 W01 允许 `u = v = 0` 的 `targetPoly` 范围一致。 -/
theorem coeff_one_at_p (W : CongruenceWitness O κ Form) (spinL : SpinModel κ Form)
    (hℓ : W.SpinCongruent spinL W.p) :
    (spinL W.form W.p).coeff 1 = -W.φ (W.c W.p) := by
  rw [W.coeff_one_eq spinL hℓ]
  have hκ : W.φ (W.p : O) = 0 := by simpa using W.residue_char_p
  have ha0 : W.a ≠ 0 := Nat.ne_of_gt W.a_pos
  have hb0 : W.b ≠ 0 := Nat.ne_of_gt W.b_pos
  simp [map_pow, hκ, ha0, hb0]

/-! ### 3.1 临界值数据与剩余特征：把 `(eq:harderdata)` 的两个假设接入推导 -/

/-- 临界点即 `b+1 = t = k+j`，把临界值数据接到 Z02 的权范围。 -/
theorem critical_point_eq_b_add_one (W : CongruenceWitness O κ Form) :
    (W.critical.s : ℤ) = (W.b : ℤ) + 1 := by
  have hs := W.critical_s
  have hb' := W.hb
  have hb := Harder.WeightBounds.b_eq_t_sub_one (n := W.n) (t := W.t)
  omega

/-- `𝔭 | Lalg/Ω` 且 `Ω` 为单位 ⇒ `Lalg ∈ 𝔭`。 -/
theorem Lalg_mem_pIdeal (W : CongruenceWitness O κ Form) (hΩ : IsUnit W.critical.Ω) :
    W.critical.Lalg ∈ W.pIdeal := by
  rcases W.Lp_divides with ⟨q, hq, heq⟩
  rcases hΩ with ⟨u, hu⟩
  rw [heq, ← hu]
  exact W.pIdeal.mul_mem_right (u : O) hq

/-- `L_𝔭 > 0` 的赋值形式：在 DVR 上，若 `Ω` 是单位，则归一化赋值
    `v(Lalg)` 严格为正；即 `𝔭 | Lalg(b+1,f)` 确有正的赋值。 -/
theorem Lp_positive (W : CongruenceWitness O κ Form) [IsDomain O]
    [IsDiscreteValuationRing O] (hΩ : IsUnit W.critical.Ω) :
    0 < (IsDiscreteValuationRing.addVal O) W.critical.Lalg := by
  have hmem := W.Lalg_mem_pIdeal hΩ
  have hnu : ¬ IsUnit W.critical.Lalg := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have h1 : (1 : O) ∈ W.pIdeal := by
      rw [← Units.inv_mul u, hu]
      exact W.pIdeal.mul_mem_left (↑u⁻¹ : O) hmem
    exact W.h_pIdeal_prime.ne_top ((Ideal.eq_top_iff_one W.pIdeal).mpr h1)
  have hv : (IsDiscreteValuationRing.addVal O) W.critical.Lalg ≠ 0 := by
    intro hv0
    exact hnu ((IsDiscreteValuationRing.addVal_eq_zero_iff).mp hv0)
  exact pos_iff_ne_zero.mpr hv

/-- 把见证与 `CompositumPrime` 的公共剩余域接起来：同一 `p` 下的两个
    剩余域都有特征 `p`，且公共剩余域特征恰为 `p`。 -/
theorem compositum_residue_compatible {Of OF O κ Form : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O] [CommRing κ]
    (C : Harder.CompositumPrime Of OF O) (W : CongruenceWitness O κ Form)
    (hWp : W.p = C.p) :
    (C.p : Harder.CompositumPrime.ResidueField C) = 0 ∧
      (W.p : κ) = 0 ∧ (C.p : κ) = 0 ∧ ringChar C.ResidueField = C.p := by
  exact ⟨C.residue_char, W.residue_char_p, by simpa [← hWp] using W.residue_char_p,
    C.residue_char_exact⟩

end CongruenceWitness

end Harder
