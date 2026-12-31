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

variable {Kf KF L : Type*} [Field Kf] [Field KF] [Field L]
  (ιf : Kf →+* L) (ιF : KF →+* L)

/-- 系数合成域 `L` 中素理想 `P` 向系数域 `Kf` 收缩后的剩余域，自然嵌入
公共剩余域 `L ⧸ P`；收缩理想的定义保证商映射良定。 -/
def residueContraction (P : Ideal L) : Kf ⧸ P.comap ιf →+* L ⧸ P :=
  Ideal.Quotient.lift (P.comap ιf) ((Ideal.Quotient.mk P).comp ιf) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)

@[simp] theorem residueContraction_mk (P : Ideal L) (x : Kf) :
    residueContraction ιf P (Ideal.Quotient.mk (P.comap ιf) x) =
      Ideal.Quotient.mk P (ιf x) := rfl

/-- 在域 `L` 中真素理想必为零理想，故收缩嵌入为单射；`Kf` 与 `KF` 的剩余域
可同时视为公共剩余域 `L ⧸ P` 的子环，且收缩相容。 -/
theorem residueContraction_injective (P : Ideal L) (hP : P.IsPrime) :
    Function.Injective (residueContraction ιf P) := by
  have hPbot : P = ⊥ := by
    rcases Ideal.eq_bot_or_top P with h | h
    · exact h
    · exact (hP.ne_top h).elim
  intro y₁ y₂ h
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [residueContraction_mk] at h
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, hPbot, Ideal.mem_bot] at h
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_comap, hPbot, Ideal.mem_bot]
  simpa using h

/-- 两个系数域经收缩进入同一公共剩余域时的相容性：同一个 `P` 上
`Kf` 与 `KF` 的像由同一商映射给出。 -/
theorem residueContraction_compatible (P : Ideal L) (x : Kf) (y : KF) :
    residueContraction ιf P (Ideal.Quotient.mk (P.comap ιf) x) =
      residueContraction ιF P (Ideal.Quotient.mk (P.comap ιF) y) ↔
      Ideal.Quotient.mk P (ιf x) = Ideal.Quotient.mk P (ιF y) := by
  simp

/-- 系数合成数据：系数域 `Kf`、`KF` 到合成域 `L` 的嵌入以及上方的素理想 `P`。 -/
structure CompositumPrime (Kf KF L : Type*) [Field Kf] [Field KF] [Field L] where
  ιf : Kf →+* L
  ιF : KF →+* L
  P : Ideal L
  hP : P.IsPrime
  p : ℕ
  hp : p.Prime
  /-- 公共剩余域的特征为下方有理素数 `p`。 -/
  residue_char : (p : L ⧸ P) = 0

namespace CompositumPrime

variable {Kf KF L : Type*} [Field Kf] [Field KF] [Field L]
  (C : CompositumPrime Kf KF L)

theorem comap_prime_f : (C.P.comap C.ιf).IsPrime := by
  letI : C.P.IsPrime := C.hP
  infer_instance
theorem comap_prime_F : (C.P.comap C.ιF).IsPrime := by
  letI : C.P.IsPrime := C.hP
  infer_instance

theorem contraction_injective_f :
    Function.Injective (residueContraction C.ιf C.P) :=
  residueContraction_injective C.ιf C.P C.hP

theorem contraction_injective_F :
    Function.Injective (residueContraction C.ιF C.P) :=
  residueContraction_injective C.ιF C.P C.hP

/-- 公共剩余域：合成域模 `P`，同时接收两侧系数域的收缩剩余域。 -/
abbrev ResidueField := L ⧸ C.P

end CompositumPrime

end Residue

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
  a : ℕ
  b : ℕ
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

/-- 二次项系数：`2 ℓ^w + c ℓ (ℓ^a + ℓ^b)`，其中 `w = a + b`。 -/
theorem coeff_two_eq (W : CongruenceWitness O κ Form) {ℓ w : ℕ}
    (hw : W.a + W.b = w) (hℓ : W.SpinCongruent ℓ) :
    (W.spin ℓ).coeff 2 =
      2 * W.φ ((ℓ : O) ^ w) +
        W.φ (W.c ℓ) * (W.φ ((ℓ : O) ^ W.a) + W.φ ((ℓ : O) ^ W.b)) := by
  rw [Harder.isSpinLift_coeff W.φ (W.c ℓ) ((ℓ : O) ^ W.a)
    ((ℓ : O) ^ W.b) (W.spin ℓ) hℓ 2, Harder.targetPoly_coeff_two]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have hpow : (W.φ (ℓ : O)) ^ W.a * (W.φ (ℓ : O)) ^ W.b =
      (W.φ (ℓ : O)) ^ w := by
    rw [← pow_add, hw]
  rw [hpow]

end CongruenceWitness

end Harder
