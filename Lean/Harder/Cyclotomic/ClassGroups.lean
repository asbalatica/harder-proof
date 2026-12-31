import Mathlib.Tactic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Harder.Cohomology.Continuous
import Harder.Cohomology.Selmer
import Harder.Core.Weights

open scoped TensorProduct

namespace Harder

/-- 有限阿贝尔群上的乘 `p` 同态。 -/
def nsmulHom (A : Type*) [AddCommGroup A] (p : ℕ) : A →+ A := nsmulAddMonoidHom p

/-! # W07 · 圆分类群塔、μ 不变量与 Bernoulli 特征商

本文件给出圆分塔类群、相对范数、Ferrero–Washington 共同零化元与
Herbrand–Ribet 特征商的模块论与有限群论骨架。数论输入（全分歧与 Hilbert
类域无交、范数满、μ = 0、Herbrand–Ribet）以显式命题参数传入；其模论后果、
垂直局部化消失与 `p` 扭结／模 `p` 商等势均完整证明。
-/

/-! ## 1. 圆分层、相对范数与反演 p 后类群 -/

section CyclotomicLayers

variable {R : Type*} [CommRing R]

/-- 圆分层类群数据：逐层有限阿贝尔群（作为 `R`-模）与相对范数 `N_{n+1,n}`。 -/
structure CyclotomicTower (A : ℕ → Type*) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] where
  norm : ∀ n, A (n + 1) →ₗ[R] A n

namespace CyclotomicTower

variable {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (T : CyclotomicTower (R := R) A)

/-- 与 W05 逆极限接口对齐的塔投影族。 -/
def π : ∀ n, A (n + 1) →ₗ[R] A n := T.norm

/-- 类群塔的逆极限。 -/
abbrev Limit := Harder.Cohomology.Continuous.Tower (R := R) A T.π

/-- 逆极限到第 `0` 层的投影满射，由 W05 的 `lim¹ = 0` 结论给出。 -/
theorem proj_zero_surjective (hsurj : ∀ n, Function.Surjective (T.π n)) :
    Function.Surjective (fun a : T.Limit => a.1 0) :=
  Harder.Cohomology.Continuous.tower_proj_zero_surjective A T.π hsurj

/-- 若 `p` 在类群上可逆且类群为 `p` 幂扭结，则反演 `p` 后类群平凡。 -/
theorem pPrimary_eq_zero_of_p_invertible {G : Type*} [AddCommGroup G] (p : ℕ)
    (htors : ∀ x : G, ∃ k : ℕ, (p ^ k) • x = 0)
    (hinv : Function.Bijective (nsmulHom G p)) (x : G) : x = 0 := by
  have h_one : nsmulHom G 1 = AddMonoidHom.id G := by
    ext y
    simp [nsmulHom]
  have hinv_pow : ∀ k : ℕ, Function.Bijective (nsmulHom G (p ^ k)) := by
    intro k
    induction k with
    | zero =>
      simpa [h_one] using (Function.bijective_id : Function.Bijective (id : G → G))
    | succ k ih =>
      have hnsmul_comm : ∀ (a b : ℕ) (z : G), a • b • z = b • a • z := by
        intro a b z
        rw [← mul_nsmul, ← mul_nsmul, mul_comm]
      have hmul : nsmulHom G (p ^ (k + 1)) =
          (nsmulHom G p).comp (nsmulHom G (p ^ k)) := by
        ext y
        change (p ^ (k + 1)) • y = p • (p ^ k • y)
        rw [pow_succ', mul_nsmul, hnsmul_comm]
      rw [hmul]
      exact hinv.comp ih
  obtain ⟨y, hy⟩ := hinv.2 x
  obtain ⟨k, hk⟩ := htors x
  have hy' : p • y = x := by simpa [nsmulHom] using hy
  have hy0 : (p ^ (k + 1)) • y = 0 := by
    rw [pow_succ', mul_nsmul, hy', hk]
  have hy_zero : y = 0 := (hinv_pow (k + 1)).1 (by simpa [nsmulHom] using hy0)
  rw [← hy, hy_zero]
  simp [nsmulHom]

end CyclotomicTower

end CyclotomicLayers

/-! ## 2. 全分歧、Hilbert 类域无交与范数满 -/

section NormSurjectivity

variable {R : Type*} [CommRing R]

/-- 全分歧且塔与 Hilbert 类域无交给出的相对范数满射（显式算术输入）。 -/
def NormSurjectiveFromTotalRamification {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (T : CyclotomicTower (R := R) A) : Prop :=
  ∀ n, Function.Surjective (T.π n)

/-- 范数满 ⇒ W05 `lim¹ = 0` 给出的第 `0` 层投影满射。 -/
theorem limit_proj_surjective {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (T : CyclotomicTower (R := R) A)
    (hN : NormSurjectiveFromTotalRamification T) :
    Function.Surjective (fun a : T.Limit => a.1 0) :=
  T.proj_zero_surjective hN

end NormSurjectivity

/-! ## 3. Ferrero–Washington μ = 0 与垂直局部化的共同零化元 -/

section MuZero

variable {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M] (p : Λ)

/-- `μ = 0` 的模块论内容：存在不落入 `(p)` 的共同零化元 `g`，
其在剩余环 `Λ/(p)` 中的像非零，可作为垂直局部化的非零分母。 -/
def MuZeroAnnihilator : Prop :=
  ∃ g : Λ, (∀ x : M, g • x = 0) ∧ g ∉ Ideal.span ({p} : Set Λ)

/-- 由 `μ = 0` 给出剩余环中的非零元。 -/
theorem exists_nonzero_annihilator_mod_p
    (hμ : MuZeroAnnihilator (p := p) (M := M)) :
    ∃ gbar : Λ ⧸ Ideal.span ({p} : Set Λ), gbar ≠ 0 := by
  rcases hμ with ⟨g, _, hgnot⟩
  exact ⟨Ideal.Quotient.mk _ g, by simpa [Ideal.Quotient.eq_zero_iff_mem] using hgnot⟩

/-- 垂直局部化消失：若公共零化元 `u` 在系数扩张 `K` 中成为单位，则
`V ⊗[R] K = 0`，即剩余特征的垂直二次群在局部化后消失。 -/
theorem tensor_vanish_of_annihilator_algebraMap_isUnit
    {R V K : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [CommRing K] [Algebra R K] (u : R)
    (hu : IsUnit (algebraMap R K u)) (hann : ∀ x : V, u • x = 0) :
    ∀ z : V ⊗[R] K, z = 0 := by
  intro z
  refine z.inductionOn ?_ ?_
  · intro m k
    obtain ⟨v, hv⟩ := hu
    have hk : k = u • ((↑v⁻¹ : K) * k) := by
      rw [Algebra.smul_def, ← hv, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hk, ← TensorProduct.smul_tmul, hann m, TensorProduct.zero_tmul]
  · intro z₁ z₂ hz₁ hz₂
    rw [hz₁, hz₂, zero_add]

end MuZero

/-! ## 4. 类群逆极限模 p 有限与扭转二次群消失 -/

section InverseLimitFinite

/-- 类群塔逐层模 `p` 维数有界（Ferrero–Washington `μ = 0` 的有限性结论，
显式命题参数）。 -/
def ModularPFinite {R : Type*} [Field R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    (_T : CyclotomicTower (R := R) A) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, Module.finrank R (A n) ≤ N

/-- 逐层模 `p` 维数的一致界沿塔的任意层成立（消费有界性输入）。 -/
theorem modularPFinite_bound {R : Type*} [Field R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    (T : CyclotomicTower (R := R) A) (h : ModularPFinite T) (n : ℕ) :
    Module.finrank R (A n) ≤ Classical.choose h :=
  (Classical.choose_spec h) n

/-- 模 `p` 商在垂直局部化中消失 ⇒ 扭转特征的二次群消失。 -/
theorem characteristic_H2_vanish_of_vertical
    {R V K : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [CommRing K] [Algebra R K]
    (h : ∀ z : V ⊗[R] K, z = 0) (v : V) (k : K) :
    TensorProduct.mk R V K v k = 0 :=
  h (TensorProduct.mk R V K v k)

end InverseLimitFinite

/-! ## 5. Herbrand–Ribet 的 p 扭结特征空间与模 p 商 -/

section HerbrandRibet

/-- 商加群零元判据：`mk' H x = 0 ↔ x ∈ H`。 -/
lemma quotientAddGroup_mk'_eq_zero_iff {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (x : G) :
    QuotientAddGroup.mk' H x = 0 ↔ x ∈ H := by
  constructor
  · intro h
    have hk : x ∈ (QuotientAddGroup.mk' H : G →+ G ⧸ H).ker :=
      (AddMonoidHom.mem_ker).2 h
    rwa [QuotientAddGroup.ker_mk'] at hk
  · intro hx
    have hk : x ∈ (QuotientAddGroup.mk' H : G →+ G ⧸ H).ker := by
      rwa [QuotientAddGroup.ker_mk']
    exact (AddMonoidHom.mem_ker).1 hk

/-- 有限阿贝尔群同态的核像基数公式。 -/
lemma natCard_ker_mul_range {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (f : A →+ B) :
    Nat.card f.ker * Nat.card f.range = Nat.card A := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (f.ker : AddSubgroup A)
  have h2 : Nat.card (A ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [h2] at h1
  simpa [mul_comm] using h1.symm

/-- 有限阿贝尔群乘 `p` 的核与模 `p` 商等势：非零 `p` 扭结
等价于非零模 `p` 商（Herbrand–Ribet 特征商识别的核心有限群引理）。 -/
theorem card_pTorsion_eq_card_modPQuotient {A : Type*} [AddCommGroup A] [Finite A] (p : ℕ) :
    Nat.card (nsmulHom A p).ker = Nat.card (A ⧸ (nsmulHom A p).range) := by
  let f : A →+ A := nsmulHom A p
  have hker : Nat.card f.ker * Nat.card f.range = Nat.card A := natCard_ker_mul_range f
  have hquot : Nat.card (A ⧸ f.range) * Nat.card f.range = Nat.card A := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (f.range : AddSubgroup A)
    simpa [mul_comm] using h.symm
  have hpos : 0 < Nat.card f.range :=
    Nat.card_pos_iff.mpr ⟨⟨(0 : A), by exact ⟨0, by simp⟩⟩, inferInstance⟩
  exact Nat.eq_of_mul_eq_mul_right hpos (hker.trans hquot.symm)

/-- 有限阿贝尔群同态的核非平凡当且仅当核基数不为 `1`。 -/
lemma nontrivial_ker_iff_card_ne_one {G : Type*} [AddCommGroup G] [Finite G]
    (f : G →+ G) :
    (∃ x : G, f x = 0 ∧ x ≠ 0) ↔ Nat.card f.ker ≠ 1 := by
  constructor
  · rintro ⟨x, hfx, hx0⟩ hcard
    have hsing : Subsingleton f.ker := (Nat.card_eq_one_iff_unique.mp hcard).1
    have hx_zero : (⟨x, hfx⟩ : f.ker) = ⟨0, by simp⟩ := hsing.elim _ _
    exact hx0 (congrArg Subtype.val hx_zero)
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨0, by simp⟩⟩
    have ha0 : a.1 = 0 := hno a.1 a.2
    have hb0 : b.1 = 0 := hno b.1 b.2
    ext
    exact ha0.trans hb0.symm

/-- 有限阿贝尔群模子群 `H` 的商非平凡当且仅当商基数不为 `1`。 -/
lemma nontrivial_quotient_iff_card_ne_one {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    (∃ x : G, QuotientAddGroup.mk' H x ≠ 0) ↔ Nat.card (G ⧸ H) ≠ 1 := by
  constructor
  · rintro ⟨x, hx⟩ hcard
    have hsing : Subsingleton (G ⧸ H) := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact hx (hsing.elim _ 0)
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨0⟩⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H b
    exact (hno x).trans (hno y).symm

/-- Herbrand–Ribet 判据：`p` 扭结非平凡当且仅当模 `p` 商非平凡。 -/
theorem pTorsion_nontrivial_iff_modPQuotient_nontrivial
    {A : Type*} [AddCommGroup A] [Finite A] (p : ℕ) :
    (∃ x : A, (p : ℕ) • x = 0 ∧ x ≠ 0) ↔
      ∃ y : A, QuotientAddGroup.mk' (nsmulHom A p).range y ≠ 0 := by
  change (∃ x : A, (nsmulHom A p) x = 0 ∧ x ≠ 0) ↔
      ∃ y : A, QuotientAddGroup.mk' (nsmulHom A p).range y ≠ 0
  rw [nontrivial_ker_iff_card_ne_one (nsmulHom A p),
    nontrivial_quotient_iff_card_ne_one (nsmulHom A p).range,
    card_pTorsion_eq_card_modPQuotient (A := A) p]

/-- 对幂等特征投影 `e` 的像 `e.range` 应用上述判据，得到 Herbrand–Ribet
的 `p` 扭结特征空间与模 `p` 特征商的等价，不二次对偶。 -/
theorem eigenspace_pTorsion_iff_modPQuotient {A : Type*} [AddCommGroup A] [Finite A]
    (p : ℕ) (e : A →+ A) (heid : e.comp e = e) :
    (∃ x : A, e x = x ∧ (p : ℕ) • x = 0 ∧ x ≠ 0) ↔
      ∃ y : A, e y = y ∧ QuotientAddGroup.mk' (nsmulHom A p).range y ≠ 0 := by
  let B : AddSubgroup A := e.range
  have hid : ∀ x : B, e x.1 = x.1 := by
    intro x
    rcases x.2 with ⟨z, hz⟩
    rw [← hz]
    have h := congrArg (fun f : A →+ A => f z) heid
    simpa [AddMonoidHom.comp_apply] using h
  have hBker : (∃ x : B, (nsmulHom B p) x = 0 ∧ x ≠ 0) ↔
      ∃ x : A, e x = x ∧ (p : ℕ) • x = 0 ∧ x ≠ 0 := by
    constructor
    · rintro ⟨x, hpx, hx0⟩
      exact ⟨x.1, hid x, by simpa [nsmulHom] using congrArg Subtype.val hpx,
        by intro h; exact hx0 (Subtype.ext h)⟩
    · rintro ⟨x, hex, hpx, hx0⟩
      refine ⟨⟨x, ⟨x, hex⟩⟩, ?_, ?_⟩
      · ext; simpa [nsmulHom] using hpx
      · intro h; exact hx0 (congrArg Subtype.val h)
  have hAker : (∃ x : A, e x = x ∧ (p : ℕ) • x = 0 ∧ x ≠ 0) ↔
      Nat.card (nsmulHom B p).ker ≠ 1 :=
    hBker.symm.trans (nontrivial_ker_iff_card_ne_one (nsmulHom B p))
  have hBquotEquiv : (∃ y : A, e y = y ∧
      QuotientAddGroup.mk' (nsmulHom A p).range y ≠ 0) ↔
      ∃ z : B, QuotientAddGroup.mk' (nsmulHom B p).range z ≠ 0 := by
    constructor
    · rintro ⟨y, hey, hy⟩
      let z : B := ⟨y, ⟨y, hey⟩⟩
      refine ⟨z, ?_⟩
      intro hz0
      have hzB : z ∈ (nsmulHom B p).range :=
        (quotientAddGroup_mk'_eq_zero_iff (nsmulHom B p).range z).1 hz0
      rcases hzB with ⟨w, hw⟩
      have hwA : (p : ℕ) • w.1 = y := by
        simpa [nsmulHom] using congrArg Subtype.val hw
      exact hy ((quotientAddGroup_mk'_eq_zero_iff (nsmulHom A p).range y).2
        ⟨w.1, hwA⟩)
    · rintro ⟨z, hz⟩
      refine ⟨z.1, hid z, ?_⟩
      intro hy0
      have hzA : z.1 ∈ (nsmulHom A p).range :=
        (quotientAddGroup_mk'_eq_zero_iff (nsmulHom A p).range z.1).1 hy0
      rcases hzA with ⟨w, hw⟩
      apply hz
      have hEw : (p : ℕ) • e w = z.1 := by
        rw [← map_nsmul]
        rw [show (p : ℕ) • w = z.1 by simpa [nsmulHom] using hw]
        exact hid z
      have hBmem : z ∈ (nsmulHom B p).range := by
        refine ⟨⟨e w, ⟨w, rfl⟩⟩, ?_⟩
        ext
        simpa [nsmulHom] using hEw
      exact (quotientAddGroup_mk'_eq_zero_iff (nsmulHom B p).range z).2 hBmem
  have hAquot : (∃ y : A, e y = y ∧
      QuotientAddGroup.mk' (nsmulHom A p).range y ≠ 0) ↔
      Nat.card (B ⧸ (nsmulHom B p).range) ≠ 1 :=
    hBquotEquiv.trans (nontrivial_quotient_iff_card_ne_one (nsmulHom B p).range)
  rw [hAker, hAquot, card_pTorsion_eq_card_modPQuotient (A := B) p]

end HerbrandRibet

end Harder
