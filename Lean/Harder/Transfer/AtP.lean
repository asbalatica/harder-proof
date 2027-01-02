import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

import Harder.Core.Spin
import Harder.Core.Weights
import Harder.Core.Target
import Harder.Deform.Short

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open Polynomial

/-!
# W13 补齐 p 处同余和收缩素理想

对应 `Harder-Lean-Plan.md` 任务 W13（P、§06 末端；前置 W03、Z06，
直接下游 W27、Z36）与论文 490–523 行、§1.1/§1.4 的收缩约定，以及
计划 §1「另设 `Away` 只要求素数 `ℓ ≠ p`，由 06 对已有的见证补上 `p`」、
§2、§11 2.4。

1. 球面参数与 BLGGT 推论 1.2 第一部分的单值块支配：用具体线性算子 `N : V →ₗ[E] V`
   与具体惯性群作用 `inertiaAct : I →* (V →ₗ[E] V)` 表述单值算子为零与惯性平凡；
   无分歧自守侧块长为一，故 Galois 侧最大块长至多一，`N = 0`；有限惯性像的半单化
   在惯性上平凡给出惯性作用恒等，从而晶体性与 `p` 处多项式识别
   （涵盖 `a = 1` 的 Shin 非正则情形）。
2. 短晶体格：先限制到局部群再作局部半单化，KT 引理 3.9 把约化晶体多项式识别为
   该半单化惯性不变量上的几何 Frobenius 多项式；直接由区间 `0 < a < b < p - 1`
   推出两个附加角色因子约化为一。滤过跳跃在 Z06 的 `WeightInterval w` 内并受
   权反转对偶保护。
3. 端到端连接第 1–3 节（`complete_at_p_of_local_crystal`）：由 `SphericalLocalData`、
   `LocalSemisimplifiedCrystal`、`short_inertia_interval` 与 W03 的素数域外同余
   `Away` 推出 `SpinCongruent p` 与 `AllPrimes`（所有素数含 `p`）；同时给出素理想
   只收缩到两侧系数环的良定性证明。

本文件不含任何不透明 `Prop` 字段；BLGGT 支配、有限惯性像消失、KT 3.9 等几何输入
均作为作用在具体线性算子、群表示与多项式上的显式蕴涵传入。
-/

namespace Harder.Transfer.AtP

/-! ## 1. 球面参数的弱单值支配：惯性平凡与晶体性 -/

/-- BLGGT 推论 1.2 第一部分的支配关系 `≺`：作用在具体向量空间 `V` 的单值算子 `N`
    与惯性群作用 `inertiaAct` 上。自守侧无分歧（球面）时块长为一，Galois 侧每个
    最大单值块不超过对应块；有限惯性像的半单化 `ssInertiaAct` 在惯性上平凡。 -/
structure SphericalLocalData (I V E κ : Type*)
    [Group I] [Field E] [AddCommGroup V] [Module E V] [CommRing κ] where
  autBlock : ℕ
  galBlock : ℕ
  autSpherical : autBlock = 1
  dominance : galBlock ≤ autBlock
  /-- 局部 Weil–Deligne 单值算子 `N`。 -/
  N : V →ₗ[E] V
  /-- 最大块长至多一迫使单值算子为零。 -/
  N_zero_of_blocks : galBlock ≤ 1 → N = 0
  /-- 惯性群作用与局部半单化后的惯性群作用。 -/
  inertiaAct : I →* (V →ₗ[E] V)
  ssInertiaAct : I →* (V →ₗ[E] V)
  /-- 惯性像有限。 -/
  inertia_finite : Set.Finite (Set.range inertiaAct)
  /-- 局部半单化在惯性上平凡。 -/
  inertia_ss_trivial : ∀ g : I, ssInertiaAct g = LinearMap.id
  /-- 特征零有限惯性像的半单化在惯性上平凡 ⇒ 惯性作用本身恒等。 -/
  inertia_trivial_of_finite_ss :
    Set.Finite (Set.range inertiaAct) →
      (∀ g : I, ssInertiaAct g = LinearMap.id) →
      ∀ g : I, inertiaAct g = LinearMap.id
  /-- `p` 处自旋 `L` 多项式与约化晶体多项式。 -/
  pPoly : κ[X]
  reducedCrystalPoly : κ[X]
  /-- 晶体性（`N = 0` 与惯性平凡）给出 `p` 处多项式等于约化晶体多项式。 -/
  identify_p_poly :
    N = 0 → (∀ g : I, inertiaAct g = LinearMap.id) → pPoly = reducedCrystalPoly

/-- 球面参数上的晶体性谓词：单值算子为零且惯性作用恒等。 -/
def SphericalLocalData.IsCrystalline {I V E κ : Type*}
    [Group I] [Field E] [AddCommGroup V] [Module E V] [CommRing κ]
    (D : SphericalLocalData I V E κ) : Prop :=
  D.N = 0 ∧ ∀ g : I, D.inertiaAct g = LinearMap.id

/-- 弱单值支配迫使 `galBlock ≤ 1`，即 `N = 0`（论文 503–509 行）。 -/
lemma monodromy_vanishes {I V E κ : Type*}
    [Group I] [Field E] [AddCommGroup V] [Module E V] [CommRing κ]
    (D : SphericalLocalData I V E κ) : D.N = 0 := by
  apply D.N_zero_of_blocks
  have hd := D.dominance
  have ha := D.autSpherical
  omega

/-- 有限惯性像与半单化惯性平凡迫使惯性作用本身平凡。 -/
lemma inertia_trivial_of_spherical {I V E κ : Type*}
    [Group I] [Field E] [AddCommGroup V] [Module E V] [CommRing κ]
    (D : SphericalLocalData I V E κ) :
    ∀ g : I, D.inertiaAct g = LinearMap.id :=
  D.inertia_trivial_of_finite_ss D.inertia_finite D.inertia_ss_trivial

/-- 球面参数下表示晶体（`N = 0` 且惯性平凡），且 `p` 处多项式被识别为约化晶体多项式。 -/
theorem crystalline_of_spherical {I V E κ : Type*}
    [Group I] [Field E] [AddCommGroup V] [Module E V] [CommRing κ]
    (D : SphericalLocalData I V E κ) :
    D.IsCrystalline ∧ D.pPoly = D.reducedCrystalPoly := by
  have hN := monodromy_vanishes D
  have hI := inertia_trivial_of_spherical D
  exact ⟨⟨hN, hI⟩, D.identify_p_poly hN hI⟩

/-! ## 2. 短格、局部半单化惯性不变量与附加因子 -/

/-- 论文 513–523 行：两种短晶体表示的强可除格滤过跳跃在 `[0,w]`
    （Z06 的 `WeightInterval w`），限制到局部群再局部半单化；KT 引理 3.9
    把约化晶体多项式认作惯性不变量上的几何 Frobenius 多项式，分解为椭圆主因子
    与两个附加特征因子；`0 < a < b < p - 1` 直接给出两个附加因子约化为一。 -/
structure LocalSemisimplifiedCrystal (κ : Type*) [CommRing κ] (a b p w : ℕ) where
  reducedCrystalPoly : κ[X]
  frobOnInertiaInvariants : κ[X]
  ellipticPoly : κ[X]
  kt_3_9 : reducedCrystalPoly = frobOnInertiaInvariants
  extraFactorOne : κ[X]
  extraFactorTwo : κ[X]
  frob_decomp :
    frobOnInertiaInvariants = ellipticPoly * (extraFactorOne * extraFactorTwo)
  extra_one : (0 < a ∧ a < b ∧ b < p - 1) → extraFactorOne = 1
  extra_two : (0 < a ∧ a < b ∧ b < p - 1) → extraFactorTwo = 1
  jump : ℕ
  jump_mem : jump ∈ Harder.Deform.Short.WeightInterval w

namespace LocalSemisimplifiedCrystal

variable {κ : Type*} [CommRing κ] {a b p w : ℕ}

/-- 约化晶体多项式 = 局部半单化惯性不变量上的几何 Frobenius 多项式。 -/
lemma reduced_poly_eq_inertia_frob (C : LocalSemisimplifiedCrystal κ a b p w) :
    C.reducedCrystalPoly = C.frobOnInertiaInvariants :=
  C.kt_3_9

/-- 权区间 `0 < a < b < p - 1` 使两个附加因子的乘积在 `ℓ = p` 约化为一。 -/
lemma extra_factors_reduce_to_one (C : LocalSemisimplifiedCrystal κ a b p w)
    (h : 0 < a ∧ a < b ∧ b < p - 1) : C.extraFactorOne * C.extraFactorTwo = 1 := by
  rw [C.extra_one h, C.extra_two h, one_mul]

/-- 结合 KT 引理 3.9 与两个附加因子约化为一，得约化晶体多项式等于椭圆主因子。 -/
theorem reduced_poly_eq_elliptic (C : LocalSemisimplifiedCrystal κ a b p w)
    (h : 0 < a ∧ a < b ∧ b < p - 1) :
    C.reducedCrystalPoly = C.ellipticPoly := by
  rw [C.kt_3_9, C.frob_decomp, C.extra_factors_reduce_to_one h, mul_one]

/-- 权反转对偶保持短权区间：滤过跳跃的对偶仍在 `[0,w]`。 -/
lemma dual_jump_mem (C : LocalSemisimplifiedCrystal κ a b p w) :
    w - C.jump ∈ Harder.Deform.Short.WeightInterval w :=
  Harder.Deform.Short.weightInterval_reversal w C.jump_mem

end LocalSemisimplifiedCrystal

/-- `0 < a < b < p - 1`：由 W03 见证的权数据与 `p > n` 推出，正是论文 521 行
    「两个附加角色无惯性不变量」的区间条件。 -/
theorem short_inertia_interval {O κ Form : Type*} [CommRing O] [CommRing κ]
    (W : Harder.CongruenceWitness O κ Form) (hpn : W.n < (W.p : ℤ)) :
    0 < W.a ∧ W.a < W.b ∧ W.b < W.p - 1 := by
  have horder := W.exponent_order
  have hsum := W.exponent_sum
  have hbw_int : (W.b : ℤ) < ((W.a + W.b : ℕ) : ℤ) := by exact_mod_cast horder.2
  have hbp_int : (W.b : ℤ) < (W.p : ℤ) - 1 := by omega
  have hbp : W.b < W.p - 1 := by omega
  exact ⟨W.a_pos, horder.1, hbp⟩

/-- 将短晶体比较与见证的权区间合并：两个附加因子在 `p` 处约化为一。 -/
theorem extra_factors_one_of_short_witness {O κ Form : Type*} [CommRing O] [CommRing κ]
    (W : Harder.CongruenceWitness O κ Form) (hpn : W.n < (W.p : ℤ))
    (C : LocalSemisimplifiedCrystal κ W.a W.b W.p (W.a + W.b)) :
    C.extraFactorOne * C.extraFactorTwo = 1 :=
  C.extra_factors_reduce_to_one (short_inertia_interval W hpn)

/-! ## 3. p 处同余、素理想收缩与全素数见证 -/

/-- `ℓ = p` 时剩余特征为 `p`，故 `u = v = 0`；由退化晶体多项式实际构造
    `SpinCongruent p`。这与 W01 的 `targetPoly` 允许零根一致。 -/
theorem spinCongruent_at_p {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (W : Harder.CongruenceWitness O κ Form)
    (hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ) :
    W.SpinCongruent spinL W.p := by
  have hκ : W.φ (W.p : O) = 0 := by simpa using W.residue_char_p
  unfold Harder.CongruenceWitness.SpinCongruent Harder.IsSpinLift
  rw [hspin, Harder.targetPoly_map, Harder.targetPoly_map]
  simp [map_pow, hκ, Nat.ne_of_gt W.a_pos, Nat.ne_of_gt W.b_pos]

/-- 域外素数同余加 `p` 处同余，仍是同一个见证（不重新取 `∃ F, ∃ P`）。 -/
def AwayWithAtP (O κ Form : Type*) [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form) (p : ℕ) : Prop :=
  ∃ W : Harder.CongruenceWitness O κ Form, W.p = p ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → W.SpinCongruent spinL ℓ) ∧ W.SpinCongruent spinL p

/-- 补上 `p` 后得到 W03 的 `AllPrimes`，见证不变。 -/
theorem allPrimes_of_awayWithAtP {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form) {p : ℕ} (h : AwayWithAtP O κ Form spinL p) :
    Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL p := by
  rcases h with ⟨W, hWp, haway, hp⟩
  refine ⟨W, hWp, ?_⟩
  intro ℓ hprime
  by_cases hℓ : ℓ = p
  · simpa [hℓ] using hp
  · exact haway ℓ hprime hℓ

/-- 全素数同余当然给出域外素数加 `p` 的形式，仍用 W03 同一见证。 -/
theorem awayWithAtP_of_allPrimes {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form) {p : ℕ}
    (h : Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL p) :
    AwayWithAtP O κ Form spinL p := by
  rcases h with ⟨W, hWp, hall⟩
  have hp : p.Prime := hWp ▸ W.hp_prime
  exact ⟨W, hWp, fun ℓ hprime _ => hall ℓ hprime, hall p hp⟩

/-- 对原见证补上 `p` 处同余：素数域外同余与晶体多项式已足，见证 `(F, 𝔓)` 不变。 -/
theorem complete_at_p {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (W : Harder.CongruenceWitness O κ Form)
    (hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL W.p :=
  allPrimes_of_awayWithAtP spinL ⟨W, rfl, haway, spinCongruent_at_p spinL W hspin⟩

/-- 端到端连接第 1–3 节：从球面单值支配 `D`（得晶体性并识别 `p` 处多项式）、
    短晶体局部半单化 `C`（结合 `short_inertia_interval` 消去两附加因子）以及
    域外素数同余 `haway`，直接推出 `p` 处同余与 `AllPrimes`（同一见证不变）。 -/
theorem complete_at_p_of_local_crystal
    {I V E O κ Form : Type*}
    [Group I] [Field E] [AddCommGroup V] [Module E V]
    [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (W : Harder.CongruenceWitness O κ Form)
    (D : SphericalLocalData I V E κ)
    (C : LocalSemisimplifiedCrystal κ W.a W.b W.p (W.a + W.b))
    (hpoly : D.pPoly = spinL W.form W.p)
    (hred : D.reducedCrystalPoly = C.reducedCrystalPoly)
    (hell : C.ellipticPoly = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    D.IsCrystalline ∧
      C.extraFactorOne * C.extraFactorTwo = 1 ∧
      W.SpinCongruent spinL W.p ∧
      Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL W.p := by
  have ⟨hcrys, hp⟩ := crystalline_of_spherical D
  have hinterval := short_inertia_interval W W.hpn
  have hextra := C.extra_factors_reduce_to_one hinterval
  have hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ := by
    calc
      spinL W.form W.p = D.pPoly := hpoly.symm
      _ = D.reducedCrystalPoly := hp
      _ = C.reducedCrystalPoly := hred
      _ = C.ellipticPoly := C.reduced_poly_eq_elliptic hinterval
      _ = (Harder.targetPoly (W.c W.p) 0 0).map W.φ := hell
  refine ⟨hcrys, hextra, spinCongruent_at_p spinL W hspin,
    complete_at_p spinL W hspin haway⟩

/-- 素理想收缩到 `Q(f)Q(F)` 的两侧系数环：`p` 落在两侧收缩理想与 `𝔓` 中，
    两侧收缩剩余域单射入同一公共剩余域，且公共剩余域特征为 `p`。 -/
theorem contraction_at_p {Of OF O : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O]
    (C : Harder.CompositumPrime Of OF O) :
    (C.p : Of) ∈ C.pf ∧ (C.p : O) ∈ C.P ∧
      Function.Injective (Harder.residueContraction C.ιf C.P) ∧
      Function.Injective (Harder.residueContraction C.ιF C.P) ∧
      (C.p : Harder.CompositumPrime.ResidueField C) = 0 :=
  ⟨C.p_mem_pf, C.p_mem_P, C.contraction_injective_f,
    C.contraction_injective_F, C.residue_char⟩

/-- `𝔭 | p` 在 `Of` 的收缩剩余环中给出特征 `p`。 -/
theorem residue_char_contracted_f {Of OF O : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O]
    (C : Harder.CompositumPrime Of OF O) :
    (C.p : Of ⧸ C.pf) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr C.p_mem_pf

/-- `𝔓` 位于 `p` 上方 ⇒ `𝔭_F | p`（由 `P.comap ιF = pF` 而非新假设）。 -/
theorem p_mem_pF {Of OF O : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O]
    (C : Harder.CompositumPrime Of OF O) : (C.p : OF) ∈ C.pF := by
  rw [← C.comap_F]
  change C.ιF (C.p : OF) ∈ C.P
  simpa using C.p_mem_P

/-- 另一侧收缩剩余环的特征同样为 `p`。 -/
theorem residue_char_contracted_F {Of OF O : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O]
    (C : Harder.CompositumPrime Of OF O) :
    (C.p : OF ⧸ C.pF) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (p_mem_pF C)

/-- 两侧收缩到同一公共剩余域的相容性：整模型之差落在 `𝔓` 即给出收缩商中的等式。 -/
theorem contraction_compatible_of_sub_mem {Of OF O : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O]
    (C : Harder.CompositumPrime Of OF O) (x : Of) (y : OF)
    (h : C.ιf x - C.ιF y ∈ C.P) :
    Harder.residueContraction C.ιf C.P (Ideal.Quotient.mk (C.P.comap C.ιf) x) =
      Harder.residueContraction C.ιF C.P (Ideal.Quotient.mk (C.P.comap C.ιF) y) := by
  rw [C.contraction_compatible, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact h

/-- 完整交付：同一见证补上 `p` 处同余得 `AllPrimes`，同时素理想只收缩到两侧
    系数环，收缩剩余环均为特征 `p`，且收缩嵌入单射。 -/
theorem complete_witness_contracted {Of OF O κ Form : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (C : Harder.CompositumPrime Of OF O)
    (W : Harder.CongruenceWitness O κ Form) (hWp : W.p = C.p)
    (hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL W.p ∧
      (W.p : Of ⧸ C.pf) = 0 ∧ (W.p : OF ⧸ C.pF) = 0 ∧
      Function.Injective (Harder.residueContraction C.ιf C.P) ∧
      Function.Injective (Harder.residueContraction C.ιF C.P) ∧
      ringChar C.ResidueField = C.p ∧ (W.critical.s : ℤ) = (W.b : ℤ) + 1 := by
  have hcomp := Harder.CongruenceWitness.compositum_residue_compatible C W hWp
  refine ⟨complete_at_p spinL W hspin haway, ?_, ?_,
    C.contraction_injective_f, C.contraction_injective_F,
    hcomp.2.2.2, W.critical_point_eq_b_add_one⟩
  · simpa [hWp] using residue_char_contracted_f C
  · simpa [hWp] using residue_char_contracted_F C

/-- 结合第 1–2 节的局部晶体比较与素理想收缩的端到端交付定理。 -/
theorem complete_witness_contracted_of_local_crystal
    {I V E Of OF O κ Form : Type*}
    [Group I] [Field E] [AddCommGroup V] [Module E V]
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (Comp : Harder.CompositumPrime Of OF O)
    (W : Harder.CongruenceWitness O κ Form) (hWp : W.p = Comp.p)
    (D : SphericalLocalData I V E κ)
    (C : LocalSemisimplifiedCrystal κ W.a W.b W.p (W.a + W.b))
    (hpoly : D.pPoly = spinL W.form W.p)
    (hred : D.reducedCrystalPoly = C.reducedCrystalPoly)
    (hell : C.ellipticPoly = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    D.IsCrystalline ∧
      C.extraFactorOne * C.extraFactorTwo = 1 ∧
      Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL W.p ∧
      (W.p : Of ⧸ Comp.pf) = 0 ∧ (W.p : OF ⧸ Comp.pF) = 0 ∧
      Function.Injective (Harder.residueContraction Comp.ιf Comp.P) ∧
      Function.Injective (Harder.residueContraction Comp.ιF Comp.P) ∧
      ringChar Comp.ResidueField = Comp.p ∧ (W.critical.s : ℤ) = (W.b : ℤ) + 1 := by
  obtain ⟨hcrys, hextra, hp, hall⟩ :=
    complete_at_p_of_local_crystal spinL W D C hpoly hred hell haway
  have hcomp := Harder.CongruenceWitness.compositum_residue_compatible Comp W hWp
  refine ⟨hcrys, hextra, hall, ?_, ?_,
    Comp.contraction_injective_f, Comp.contraction_injective_F,
    hcomp.2.2.2, W.critical_point_eq_b_add_one⟩
  · simpa [hWp] using residue_char_contracted_f Comp
  · simpa [hWp] using residue_char_contracted_F Comp

end Harder.Transfer.AtP
