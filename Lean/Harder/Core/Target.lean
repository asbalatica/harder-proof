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
  hpf : pf.IsPrime
  pF : Ideal OF
  hpF : pF.IsPrime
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

/-- 主定理见证的共同数据：固定椭圆形式 `f`、Siegel 形式 `F`、系数合成域的
上方素理想 `𝔓`、整自旋多项式模型与公共剩余域上的约化。所有量词都放在
见证之后，保证全素数同余与域外同余使用同一对 `(F, 𝔓)`。 -/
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
  spin : ℕ → κ[X]
  p : ℕ

namespace CongruenceWitness

variable {O κ Form : Type*} [CommRing O] [CommRing κ]

/-- 单个素数 `ℓ` 处的自旋 `L` 因子同余：约化自旋多项式等于
`targetPoly (c ℓ) (ℓ^a) (ℓ^b)` 在公共剩余域的像，含 `ℓ = p`。 -/
def SpinCongruent (W : CongruenceWitness O κ Form) (ℓ : ℕ) : Prop :=
  IsSpinLift W.φ (W.c ℓ) ((ℓ : O) ^ W.a) ((ℓ : O) ^ W.b) (W.spin ℓ)

/-- 全素数同余（量词顺序 `∃ W, W.p = p ∧ ∀ ℓ, ...`）。 -/
def AllPrimes (p : ℕ) : Prop :=
  ∃ W : CongruenceWitness O κ Form, W.p = p ∧ ∀ ℓ : ℕ, W.SpinCongruent ℓ

/-- 域外同余：只要求 `ℓ ≠ p`，与全素数同余共用同一个见证。 -/
def Away (p : ℕ) : Prop :=
  ∃ W : CongruenceWitness O κ Form, W.p = p ∧ ∀ ℓ : ℕ, ℓ ≠ p → W.SpinCongruent ℓ

/-- 遗忘映射：`∀ ℓ` 的同余直接给出 `∀ ℓ ≠ p` 的同余，见证 `(F, 𝔓)` 不变。 -/
theorem forget_all_primes {p : ℕ} (h : AllPrimes (O := O) (κ := κ) (Form := Form) p) :
    Away (O := O) (κ := κ) (Form := Form) p := by
  rcases h with ⟨W, hWp, hℓ⟩
  exact ⟨W, hWp, fun ℓ _ => hℓ ℓ⟩

/-- 遗忘映射保留见证的强形式：同时输出全素数与域外同余。 -/
theorem forget_all_primes_same_witness {p : ℕ}
    (h : AllPrimes (O := O) (κ := κ) (Form := Form) p) :
    ∃ W : CongruenceWitness O κ Form, W.p = p ∧
      (∀ ℓ : ℕ, W.SpinCongruent ℓ) ∧
      (∀ ℓ : ℕ, ℓ ≠ p → W.SpinCongruent ℓ) := by
  rcases h with ⟨W, hWp, hℓ⟩
  exact ⟨W, hWp, hℓ, fun ℓ _ => hℓ ℓ⟩

/-- 由全素数同余取一次项，得推论 1.2 的 Hecke 特征值同余。 -/
theorem coeff_one_eq (W : CongruenceWitness O κ Form) {ℓ : ℕ}
    (hℓ : W.SpinCongruent ℓ) :
    (W.spin ℓ).coeff 1 =
      -(W.φ (W.c ℓ) + W.φ ((ℓ : O) ^ W.a) + W.φ ((ℓ : O) ^ W.b)) :=
  Harder.isSpinLift_coeff_one W.φ (W.c ℓ) ((ℓ : O) ^ W.a)
    ((ℓ : O) ^ W.b) (W.spin ℓ) hℓ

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

/-- `p > n` 且权至少 12 时，一级尖形式最低权给出 `p ≥ 13`。 -/
theorem p_ge_13 (W : CongruenceWitness O κ Form)
    (hpn : W.n < (W.p : ℤ)) (hn : (12 : ℤ) ≤ W.n) :
    (13 : ℤ) ≤ (W.p : ℤ) :=
  Harder.prime_lower_bound_int (p := (W.p : ℤ)) (n := W.n) hpn hn

/-- 二次项系数：`2 ℓ^w + c ℓ (ℓ^a + ℓ^b)`，其中 `w = a + b` 由见证的权数据确定。 -/
theorem coeff_two_eq (W : CongruenceWitness O κ Form) {ℓ : ℕ}
    (hℓ : W.SpinCongruent ℓ) :
    (W.spin ℓ).coeff 2 =
      2 * W.φ ((ℓ : O) ^ (W.a + W.b)) +
        W.φ (W.c ℓ) * (W.φ ((ℓ : O) ^ W.a) + W.φ ((ℓ : O) ^ W.b)) := by
  rw [Harder.isSpinLift_coeff W.φ (W.c ℓ) ((ℓ : O) ^ W.a)
    ((ℓ : O) ^ W.b) (W.spin ℓ) hℓ 2, Harder.targetPoly_coeff_two]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rw [pow_add]

/-- `p` 处的退化情形：剩余特征为 `p` 时 `u = v = 0`，一次项只剩负
Hecke 特征值；与 W01 允许 `u = v = 0` 的 `targetPoly` 范围一致。 -/
theorem coeff_one_at_p (W : CongruenceWitness O κ Form)
    (hκ : W.φ (W.p : O) = 0) (hℓ : W.SpinCongruent W.p) :
    (W.spin W.p).coeff 1 = -W.φ (W.c W.p) := by
  rw [W.coeff_one_eq hℓ]
  have ha0 : W.a ≠ 0 := Nat.ne_of_gt W.a_pos
  have hb0 : W.b ≠ 0 := Nat.ne_of_gt W.b_pos
  simp [map_pow, hκ, ha0, hb0]

end CongruenceWitness

end Harder
