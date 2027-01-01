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
计划 §1（54 行）「另设 `Away` 只要求 `ℓ ≠ p`，由 06 对已有的见证补上 `p`」、
§2（220–242 行）、§11 2.4（1433 行）。

1. 球面参数与 BLGGT 推论 1.2 第一部分的单值块支配：无分歧自守侧块长为一，
   故 Galois 侧最大块长至多一，单值算子 `N = 0`；有限惯性像的半单化在惯性上平凡
   给惯性平凡，从而晶体性与 `p` 处多项式（涵盖 `a = 1` 的 Shin 非正则情形）。
2. 短晶体格：先限制到局部群再作局部半单化，KT 引理 3.9 把约化晶体多项式识别为
   该半单化惯性不变量上的几何 Frobenius 多项式；`0 < a < b < p - 1` 使两个附加角色
   无惯性不变量，故两个附加因子在 `ℓ = p` 时约化为一。滤过跳跃在 Z06 的
   `WeightInterval w` 内并受权反转对偶保护。
3. 由 W03 的 `Away` 见证、上面的 `p` 处退化晶体多项式补出 `SpinCongruent p`，
   得 `AllPrimes`；素理想只收缩到两侧系数环（不把扩域放进量词），并核实两侧
   收缩剩余域单射入同一公共剩余域、特征为 `p`。

按计划 §5，BLGGT 支配、有限惯性像消失、KT 3.9、强可除格整性与附加因子识别等
几何输入以显式结构数据与蕴涵传入；本文件完成的是这些输入之上的所有代数推导、
`p` 处同余的实际构造、以及素理想收缩的良定性证明。
-/

namespace Harder.Transfer.AtP

/-! ## 1. 球面参数的弱单值支配：惯性平凡与晶体性 -/

/-- BLGGT 推论 1.2 第一部分的支配关系 `≺`：自守侧无分歧（球面）时块长为一，
    Galois 侧每个最大单值块不超过对应块；半单化在惯性上平凡且惯性像有限。
    三个几何蕴涵按计划 §5 作为显式上游输入，不内置为公理。 -/
structure SphericalLocalData where
  autBlock : ℕ
  galBlock : ℕ
  autSpherical : autBlock = 1
  dominance : galBlock ≤ autBlock
  inertia_finite : Prop
  hfinite : inertia_finite
  ss_inertia_trivial : Prop
  hss : ss_inertia_trivial
  N_zero : Prop
  inertiaTrivial : Prop
  crystalline : Prop
  pPolynomialIdentified : Prop
  /-- 最大块长至多一给出单值算子为零。 -/
  N_zero_of_blocks : galBlock ≤ 1 → N_zero
  /-- 有限惯性像的半单化在惯性上平凡 ⇒ 惯性作用平凡。 -/
  inertia_trivial_of_ss : inertia_finite → ss_inertia_trivial → inertiaTrivial
  /-- `N = 0` 与惯性平凡给出晶体性。 -/
  crystalline_of_local : N_zero → inertiaTrivial → crystalline
  /-- 晶体性给 `p` 处 Frobenius 多项式等于 `L_p(X,F,Spin)`。 -/
  identify_p_polynomial : crystalline → pPolynomialIdentified

/-- 弱单值支配迫使 `galBlock ≤ 1`，即 `N = 0`（论文 503–509 行）。 -/
lemma monodromy_vanishes (D : SphericalLocalData) : D.N_zero := by
  apply D.N_zero_of_blocks
  have hd := D.dominance
  have ha := D.autSpherical
  omega

/-- 球面参数下惯性作用平凡、表示晶体，且 `p` 处多项式被识别。 -/
theorem crystalline_of_spherical (D : SphericalLocalData) :
    D.N_zero ∧ D.inertiaTrivial ∧ D.crystalline ∧ D.pPolynomialIdentified := by
  have hN := monodromy_vanishes D
  have hI := D.inertia_trivial_of_ss D.hfinite D.hss
  have hC := D.crystalline_of_local hN hI
  exact ⟨hN, hI, hC, D.identify_p_polynomial hC⟩

/-! ## 2. 短格、局部半单化惯性不变量与附加因子 -/

/-- 论文 513–523 行：两种短晶体表示的强可除格滤过跳跃在 `[0,w]`
    （Z06 的 `WeightInterval w`），限制到局部群再局部半单化；KT 引理 3.9
    把约化晶体多项式认作惯性不变量上的几何 Frobenius 多项式。 -/
structure LocalSemisimplifiedCrystal (κ : Type*) [CommRing κ] (w : ℕ) where
  reducedCrystalPoly : κ[X]
  frobOnInertiaInvariants : κ[X]
  kt_3_9 : reducedCrystalPoly = frobOnInertiaInvariants
  extraFactorOne : κ[X]
  extraFactorTwo : κ[X]
  noInertiaInvariants : Prop
  extra_one : noInertiaInvariants → extraFactorOne = 1
  extra_two : noInertiaInvariants → extraFactorTwo = 1
  jump : ℕ
  jump_mem : jump ∈ Harder.Deform.Short.WeightInterval w

namespace LocalSemisimplifiedCrystal

variable {κ : Type*} [CommRing κ] {w : ℕ}

/-- 约化晶体多项式 = 局部半单化惯性不变量上的几何 Frobenius 多项式。 -/
lemma reduced_poly_eq_inertia_frob (C : LocalSemisimplifiedCrystal κ w) :
    C.reducedCrystalPoly = C.frobOnInertiaInvariants :=
  C.kt_3_9

/-- 附加角色无惯性不变量时，两个附加因子的乘积在 `ℓ = p` 约化为一。 -/
lemma extra_factors_reduce_to_one (C : LocalSemisimplifiedCrystal κ w)
    (h : C.noInertiaInvariants) : C.extraFactorOne * C.extraFactorTwo = 1 := by
  rw [C.extra_one h, C.extra_two h, one_mul]

/-- 权反转对偶保持短权区间：滤过跳跃的对偶仍在 `[0,w]`。 -/
lemma dual_jump_mem (C : LocalSemisimplifiedCrystal κ w) :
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
    (C : LocalSemisimplifiedCrystal κ ((W.a + W.b : ℕ)))
    (himplication : (0 < W.a ∧ W.a < W.b ∧ W.b < W.p - 1) → C.noInertiaInvariants) :
    C.extraFactorOne * C.extraFactorTwo = 1 :=
  C.extra_factors_reduce_to_one (himplication (short_inertia_interval W hpn))

/-! ## 3. p 处同余、素理想收缩与全素数见证 -/

/-- `ℓ = p` 时剩余特征为 `p`，故 `u = v = 0`；由退化晶体多项式实际构造
    `SpinCongruent p`。这与 W01 的 `targetPoly` 允许零根一致（W03 316–322 行）。 -/
theorem spinCongruent_at_p {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (W : Harder.CongruenceWitness O κ Form)
    (hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ) :
    W.SpinCongruent spinL W.p := by
  have hκ : W.φ (W.p : O) = 0 := by simpa using W.residue_char_p
  unfold Harder.CongruenceWitness.SpinCongruent Harder.IsSpinLift
  rw [hspin, Harder.targetPoly_map, Harder.targetPoly_map]
  simp [map_pow, hκ, Nat.ne_of_gt W.a_pos, Nat.ne_of_gt W.b_pos]

/-- 域外同余加 `p` 处同余，仍是同一个见证（不重新取 `∃ F, ∃ P`）。 -/
def AwayWithAtP (O κ Form : Type*) [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form) (p : ℕ) : Prop :=
  ∃ W : Harder.CongruenceWitness O κ Form, W.p = p ∧
    (∀ ℓ : ℕ, ℓ ≠ p → W.SpinCongruent spinL ℓ) ∧ W.SpinCongruent spinL p

/-- 补上 `p` 后得到 W03 的 `AllPrimes`，见证不变。 -/
theorem allPrimes_of_awayWithAtP {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form) {p : ℕ} (h : AwayWithAtP O κ Form spinL p) :
    Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL p := by
  rcases h with ⟨W, hWp, haway, hp⟩
  refine ⟨W, hWp, ?_⟩
  intro ℓ
  by_cases hℓ : ℓ = p
  · simpa [hℓ] using hp
  · exact haway ℓ hℓ

/-- 全素数同余当然给出域外加 `p` 的形式，仍用 W03 同一见证。 -/
theorem awayWithAtP_of_allPrimes {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form) {p : ℕ}
    (h : Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL p) :
    AwayWithAtP O κ Form spinL p := by
  rcases h with ⟨W, hWp, hall⟩
  exact ⟨W, hWp, fun ℓ _ => hall ℓ, hall p⟩

/-- 对原见证补上 `p` 处同余：域外同余与晶体多项式已足，见证 `(F, 𝔓)` 不变。 -/
theorem complete_at_p {O κ Form : Type*} [CommRing O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (W : Harder.CongruenceWitness O κ Form)
    (hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL W.p :=
  allPrimes_of_awayWithAtP spinL ⟨W, rfl, haway, spinCongruent_at_p spinL W hspin⟩

/-- 素理想收缩到 `Q(f)Q(F)` 的两侧系数环：`p` 落在两侧收缩理想与 `𝔓` 中，
    两侧收缩剩余域单射入同一公共剩余域，且公共剩余域特征为 `p`（W03 116–124 行）。 -/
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
    (haway : ∀ ℓ : ℕ, ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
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

end Harder.Transfer.AtP
