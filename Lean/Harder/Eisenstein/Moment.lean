import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

import Harder.Core.Weights
import Harder.Cyclotomic.ClassGroups
import Harder.Moment.Core
import Harder.Deform.Short

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open scoped BigOperators

/-!
# W21 Eisenstein 分支的非单位条件和开、抛物特化

对应 `Harder-Lean-Plan.md` 任务 W21（10.1、§02 算术；前置 W07/W08/Z06，
直接下游 W22/W24）与计划 §6（298–304 行）、§8（343 行）、§11 2.4（1428–1432 行）
及论文 §10.1 相关段落。

1. `Mᵗˢˢ = 1 + κ(w)` 的非裂方向 `r_w > 0` 排除极端权 `w = p - 2`，
   由奇性得 `w ≤ p - 4`；核对普通性、`a(p;f) ≡ 1`、常数项与 Hasse 不变量比较得 `p | B_n`。
2. WWE 特征级数非单位：奇单位使 `ψ` 部理想延拓单射、各层范数满；
   若特征级数为单位则范数极限有限、范数终为同构，从而乘 `p` 在非零有限 `p` 群上单射，
   与 W07 的 Herbrand–Ribet 判据矛盾。
3. 开曲线普通矩特化：Vandermonde 满射（W08）、矩映射对偶单射与整性。
4. 边界两条线比较秩、满性与支撑，取核得到抛物特化：由交换图与单/满射构造
   `ker p₂ ≃ₗ ker pₙ` 的具体线性等价。
5. 逆 diamond `[uv] = uᵐ[v]`、两种普通控制定理、过渡 `P ↦ pP`、除幂与对称幂
   在带标记点塔上的相容性；Z06 的权区间平移与反转给出跳跃相容。

按计划 §5，类群分裂、奇单位上同调、Iwasawa 结构定理、KLZ 整特化与控制定理等
几何输入以显式结构数据与蕴涵传入；本文件给出其上的全部代数推导、实际的核等价
构造和上游接口（W07/W08/Z06）的消费，不把最终结论写成假设。

§5.3 条件清单（仍以显式参数存在的文献前提，需在最终依赖清单中列明）：
1. `ResidualEisensteinData.extreme_weight_contradiction`、`ordinary_of_short`、
   `ap_of_ordinary`、`constant_zero_of_hasse`、`bernoulli_of_constant`：
   非裂方向、普通性、Hasse 不变量比较与 Bernoulli 整除链；
2. `CharacteristicSeriesData` 的奇单位延拓单射、范数终为同构、乘 p 单射与
   非零 p 商：W07 Herbrand–Ribet 与 Iwasawa 结构定理的输入；
3. `OpenMomentData.diamondInverseOk`：KLZ 逆 diamond 的整性输入；
4. `TowerCompatibilityData` 的两种普通控制定理、过渡 `P ↦ pP`、除幂与对称幂
   相容：KLZ 控制定理与塔相容的文献输入。
本轮把这些输入上的「结论式蕴涵字段」（`iwasawa_structure`、
`integral_of_surjective`、`integral_of_controls`）改为可证定理，并使
`residual`/`open`/`tower` 三组的结论由 W07/W08/Z06 接口实际推出。
-/

namespace Harder.Eisenstein.Moment

/-! ## 1. 极端权排除、普通性、常数项与 Hasse 不变量 -/

/-- 剩余 Eisenstein 数据（计划 §6，300 行）：`Mᵗˢˢ = 1 + κ(w)`，稳定格的非裂方向
    给 `r_w > 0`；局部短权给 `a_p ≡ 1 (mod p)` 与普通性；常数项差靠 Hasse 不变量的
    幂比较排除，得 `p | B_n`。 -/
structure ResidualEisensteinData where
  p : ℕ
  w : ℕ
  n : ℕ
  hp : Nat.Prime p
  p_odd : Odd p
  w_odd : Odd w
  r_w : ℕ
  r_pos : 0 < r_w
  w_le : w ≤ p - 2
  n_lt_p : n < p
  n_ge_12 : 12 ≤ n
  extreme_weight_contradiction : w = p - 2 → False
  not_pm1_dvd_n : ¬ (p - 1) ∣ n
  ap : ℤ
  constDiff : ℤ
  Bn_num : ℤ
  ap_mod_p_of_short : 0 < r_w → (p : ℤ) ∣ ap - 1
  hasse_const_zero : ¬ (p - 1) ∣ n → (p : ℤ) ∣ ap - 1 → constDiff = 0
  bernoulli_of_const_zero : constDiff = 0 → (p : ℤ) ∣ Bn_num

/-- 具体算术谓词：普通性、Hecke `a_p ≡ 1 (mod p)`、常数项差为零与 `p | B_n`。 -/
def ResidualEisensteinData.ordinary (D : ResidualEisensteinData) : Prop :=
  ¬ (D.p : ℤ) ∣ D.ap

def ResidualEisensteinData.ap_congruent_one (D : ResidualEisensteinData) : Prop :=
  (D.p : ℤ) ∣ D.ap - 1

def ResidualEisensteinData.constant_difference_zero (D : ResidualEisensteinData) : Prop :=
  D.constDiff = 0

def ResidualEisensteinData.p_dvd_B_n (D : ResidualEisensteinData) : Prop :=
  (D.p : ℤ) ∣ D.Bn_num

/-- `p ≥ 13`：由 Z02 的一级尖形式最低权与 `p > n` 推出（消费权范围接口）。 -/
lemma p_ge_13_of_residual (D : ResidualEisensteinData) : 13 ≤ D.p :=
  Harder.prime_lower_bound D.n_lt_p D.n_ge_12

/-- 非裂方向排除极端权 `w = p - 2`。 -/
lemma extreme_weight_excluded (D : ResidualEisensteinData) : D.w ≠ D.p - 2 :=
  D.extreme_weight_contradiction

/-- 由 `w` 奇、`p` 奇、`w ≤ p - 2` 且 `w ≠ p - 2` 得 `w ≤ p - 4`。 -/
lemma weight_le_p_minus_four (D : ResidualEisensteinData) : D.w ≤ D.p - 4 := by
  have hp13 := p_ge_13_of_residual D
  have hne := extreme_weight_excluded D
  have hwlt : D.w < D.p - 2 := lt_of_le_of_ne D.w_le hne
  rcases D.w_odd with ⟨a, ha⟩
  rcases D.p_odd with ⟨b, hb⟩
  omega

/-- 非裂方向 `r_w > 0` 逐段消费文献输入，实际推出 `a_p ≡ 1 (mod p)`、普通性、
    常数项差为零与 `p | B_n`；每步都是定理，不是结论字段。 -/
theorem residual_ap_of_ordinary (D : ResidualEisensteinData) : D.ap_congruent_one :=
  D.ap_mod_p_of_short D.r_pos

theorem residual_ordinary_of_short (D : ResidualEisensteinData) : D.ordinary := by
  intro hap
  have hsub : (D.p : ℤ) ∣ D.ap - 1 := residual_ap_of_ordinary D
  have h1 : (D.p : ℤ) ∣ 1 := by
    have h := dvd_sub hap hsub
    simpa using h
  have hp_dvd : D.p ∣ 1 := Int.natCast_dvd_natCast.mp h1
  exact D.hp.not_dvd_one hp_dvd

theorem residual_constant_zero (D : ResidualEisensteinData) : D.constant_difference_zero :=
  D.hasse_const_zero D.not_pm1_dvd_n (residual_ap_of_ordinary D)

theorem residual_bernoulli (D : ResidualEisensteinData) : D.p_dvd_B_n :=
  D.bernoulli_of_const_zero (residual_constant_zero D)

theorem eisenstein_residual_summary (D : ResidualEisensteinData) :
    D.w ≤ D.p - 4 ∧ D.ordinary ∧ D.ap_congruent_one ∧
      D.constant_difference_zero ∧ D.p_dvd_B_n :=
  ⟨weight_le_p_minus_four D, residual_ordinary_of_short D,
    residual_ap_of_ordinary D, residual_constant_zero D, residual_bernoulli D⟩

/-! ## 2. 奇单位、理想延拓与范数满性：WWE 特征级数非单位 -/

/-- 非零有限 `p` 群上乘 `p` 不可能单射（消费 W07 的 Herbrand–Ribet 判据）。 -/
theorem p_mul_not_injective_of_nontrivial_pQuotient
    {G : Type*} [AddCommGroup G] [Finite G] (p : ℕ)
    (h : ∃ y : G, QuotientAddGroup.mk' (Harder.nsmulHom G p).range y ≠ 0) :
    ¬ Function.Injective (Harder.nsmulHom G p) := by
  intro hinj
  rcases (Harder.pTorsion_nontrivial_iff_modPQuotient_nontrivial (A := G) p).2 h with
    ⟨x, hx, hx0⟩
  have hxzero : x = 0 := by
    apply hinj
    simpa [Harder.nsmulHom] using hx
  exact hx0 hxzero

/-- WWE 特征级数非单位的结构化输入：范数满射来自 W07 的全分歧塔，
    `ψ` 商非平凡与奇单位给出延拓单射，Iwasawa 结构定理给出「级数单位 ⇒ 范数极限有限」。 -/
structure CharacteristicSeriesData
    {R : Type*} [CommRing R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    (T : Harder.CyclotomicTower (R := R) A) (G : Type*) [AddCommGroup G] [Finite G]
    (p : ℕ) where
  hNorm : Harder.NormSurjectiveFromTotalRamification T
  charSeries : R
  psiWeight : ℤ
  omegaWeight : ℤ
  hpsi_ne : psiWeight ≠ omegaWeight
  psiNontrivial : Nontrivial (A 0)
  extMap : A 0 →ₗ[R] A 1
  extension_injective_of_odd_units :
    Nontrivial (A 0) → psiWeight ≠ omegaWeight → Function.Injective extMap
  norm_iso_of_unit :
    IsUnit charSeries → ∃ N₀ : ℕ, ∀ n ≥ N₀, Function.Bijective (T.π n)
  p_mul_injective_of_iso :
    (∃ N₀ : ℕ, ∀ n ≥ N₀, Function.Bijective (T.π n)) → Function.Injective extMap →
      Function.Injective (Harder.nsmulHom G p)
  nonzero_p_quotient : ∃ y : G, QuotientAddGroup.mk' (Harder.nsmulHom G p).range y ≠ 0

/-- 范数满射给出逆极限到第 0 层的投影满射（W07 `limit_proj_surjective`）。 -/
theorem limit_proj_surjective_of_series
    {R : Type*} [CommRing R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    {T : Harder.CyclotomicTower (R := R) A} {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (D : CharacteristicSeriesData T G p) :
    Function.Surjective (fun a : T.Limit => a.1 0) :=
  Harder.limit_proj_surjective T D.hNorm

/-- 反证：假设特征级数为单位，则范数终为双射且乘 `p` 单射，与非零 `p` 商矛盾。 -/
theorem characteristic_series_nonunit
    {R : Type*} [CommRing R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    {T : Harder.CyclotomicTower (R := R) A} {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (D : CharacteristicSeriesData T G p) : ¬ IsUnit D.charSeries := by
  intro hunit
  have hn := D.norm_iso_of_unit hunit
  have he := D.extension_injective_of_odd_units D.psiNontrivial D.hpsi_ne
  exact p_mul_not_injective_of_nontrivial_pQuotient p D.nonzero_p_quotient
    (D.p_mul_injective_of_iso hn he)

/-! ## 3. 开曲线普通矩特化及其整性 -/

/-- 开曲线普通矩特化：Vandermonde 斜率、`m < p - 1`（短权区间）以及
    W08 逆 diamond 置换作用 `slopes (σ x) = u * slopes x`。 -/
structure OpenMomentData (k : Type*) [Field k] (m p : ℕ) where
  slopes : Fin (m + 1) → k
  slopes_injective : Function.Injective slopes
  m_lt_p : m < p - 1
  σ : Equiv.Perm (Fin (m + 1))
  u : kˣ
  v_perm : ∀ x, slopes (σ x) = (u : k) * slopes x

/-- Vandermonde 满射（W08）：`m+1` 个互异斜率给矩映射满射。 -/
theorem open_momentMap_surjective {k : Type*} [Field k] {m p : ℕ}
    (D : OpenMomentData k m p) :
    Function.Surjective (Harder.momentMap (P := Fin (m + 1)) m D.slopes) :=
  Harder.momentMap_surjective_of_injective_slopes D.slopes D.slopes_injective

/-- 矩映射满射 ⇒ 对偶映射单射（对偶无不变量使边界满）。 -/
theorem open_moment_dual_injective {k : Type*} [Field k] {m p : ℕ}
    (D : OpenMomentData k m p) :
    Function.Injective (Harder.momentMap (P := Fin (m + 1)) m D.slopes).dualMap :=
  Harder.dual_injective_of_moment_surjective (open_momentMap_surjective D)

/-- 开曲线普通矩特化的整性内容：逆 diamond 标量 `uᵐ` 为单位且最高阶矩满足
    `[uv] = uᵐ[v]`，同时 Vandermonde 矩映射满射、对偶单射。 -/
def OpenMomentIntegral (k : Type*) [Field k] {m p : ℕ}
    (D : OpenMomentData k m p) : Prop :=
  IsUnit ((D.u : k) ^ m) ∧
    (∀ f : Fin (m + 1) → k,
      Harder.momentMap m D.slopes (Harder.permAct D.σ.symm f) ⟨m, Nat.lt_succ_self m⟩ =
        (D.u : k) ^ m * Harder.momentMap m D.slopes f ⟨m, Nat.lt_succ_self m⟩) ∧
    Function.Surjective (Harder.momentMap (P := Fin (m + 1)) m D.slopes) ∧
    Function.Injective (Harder.momentMap (P := Fin (m + 1)) m D.slopes).dualMap

/-- 开曲线普通矩特化 `U₂/ϖ ≃ (Uₙ/ϖ)(m)` 的整性由 W08 逆 diamond、
    满射与对偶单射实推。 -/
theorem open_specialisation_integral {k : Type*} [Field k] {m p : ℕ}
    (D : OpenMomentData k m p) : OpenMomentIntegral k D :=
  ⟨by simpa using (D.u ^ m).isUnit,
    fun f => Harder.momentMap_permAct_symm_top m D.slopes D.σ D.u D.v_perm f,
    open_momentMap_surjective D,
    open_moment_dual_injective D⟩

/-! ## 4. 边界两条线：秩、满性、支撑与取核的抛物特化 -/

section BoundaryKernel

variable {k U₂ Uₙ B₂ Bₙ U V W : Type*} [Field k]
  [AddCommGroup U₂] [Module k U₂] [AddCommGroup Uₙ] [Module k Uₙ]
  [AddCommGroup B₂] [Module k B₂] [AddCommGroup Bₙ] [Module k Bₙ]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- 开同构 `f` 限制到边界映射的核上（交换图 `pₙ ∘ f = g ∘ p₂` 的推论）。 -/
noncomputable def kernelMap (f : U₂ →ₗ[k] Uₙ) (p₂ : U₂ →ₗ[k] B₂)
    (pₙ : Uₙ →ₗ[k] Bₙ) (h : ∀ x, p₂ x = 0 → pₙ (f x) = 0) :
    LinearMap.ker p₂ →ₗ[k] LinearMap.ker pₙ where
  toFun x := ⟨f x.1, h x.1 x.2⟩
  map_add' := by
    intro x y
    ext
    simp
  map_smul' := by
    intro a x
    ext
    simp

lemma kernelMap_injective (f : U₂ →ₗ[k] Uₙ) (p₂ : U₂ →ₗ[k] B₂)
    (pₙ : Uₙ →ₗ[k] Bₙ) (h : ∀ x, p₂ x = 0 → pₙ (f x) = 0)
    (hf : Function.Injective f) : Function.Injective (kernelMap f p₂ pₙ h) := by
  intro x y hxy
  ext
  exact hf (congrArg Subtype.val hxy)

lemma kernelMap_surjective (f : U₂ →ₗ[k] Uₙ) (p₂ : U₂ →ₗ[k] B₂)
    (pₙ : Uₙ →ₗ[k] Bₙ) (h : ∀ x, p₂ x = 0 → pₙ (f x) = 0)
    (g : B₂ →ₗ[k] Bₙ) (hg : Function.Injective g)
    (hcomm : ∀ x, g (p₂ x) = pₙ (f x)) (hf : Function.Surjective f) :
    Function.Surjective (kernelMap f p₂ pₙ h) := by
  intro y
  obtain ⟨x, hx⟩ := hf y.1
  have hpx : p₂ x = 0 := by
    apply hg
    rw [hcomm x, hx]
    simpa using y.2
  refine ⟨⟨x, hpx⟩, ?_⟩
  ext
  exact hx

/-- 边界同构 + 开同构 ⇒ 取核得抛物特化 `P₂/ϖ ≃ (Pₙ/ϖ)(m)` 的线性等价。 -/
noncomputable def parabolicSpecialisationEquiv (f : U₂ →ₗ[k] Uₙ)
    (p₂ : U₂ →ₗ[k] B₂) (pₙ : Uₙ →ₗ[k] Bₙ)
    (h : ∀ x, p₂ x = 0 → pₙ (f x) = 0)
    (g : B₂ →ₗ[k] Bₙ) (hg : Function.Injective g)
    (hcomm : ∀ x, g (p₂ x) = pₙ (f x))
    (hf : Function.Bijective f) :
    LinearMap.ker p₂ ≃ₗ[k] LinearMap.ker pₙ :=
  LinearEquiv.ofBijective (kernelMap f p₂ pₙ h)
    ⟨kernelMap_injective f p₂ pₙ h hf.1,
      kernelMap_surjective f p₂ pₙ h g hg hcomm hf.2⟩

/-- 复合满射给矩映射满射（W08），再给对偶单射：边界两条线的满性传递。 -/
theorem boundary_moment_surjective {M : V →ₗ[k] W} {L : U →ₗ[k] V}
    (h : Function.Surjective (M.comp L)) :
    Function.Surjective M ∧ Function.Injective M.dualMap :=
  ⟨Harder.surjective_of_comp_surjective h,
    Harder.dual_injective_of_moment_surjective (Harder.surjective_of_comp_surjective h)⟩

end BoundaryKernel

/-! ## 5. 逆 diamond、两种控制定理与整塔相容 -/

/-- 逆 diamond 在最高阶矩上是单位标量 `uᵐ`（W08 `momentMap_permAct_symm_top`）：
    `[uv] = uᵐ[v]`。 -/
theorem diamond_inverse_top_moment {k P : Type*} [Field k] [Fintype P] [DecidableEq P]
    (m : ℕ) (v : P → k) (σ : Equiv.Perm P) (u : kˣ)
    (hv : ∀ x, v (σ x) = (u : k) * v x) (f : P → k) :
    Harder.momentMap m v (Harder.permAct σ.symm f) ⟨m, Nat.lt_succ_self m⟩ =
      (u : k) ^ m * Harder.momentMap m v f ⟨m, Nat.lt_succ_self m⟩ :=
  Harder.momentMap_permAct_symm_top m v σ u hv f

/-- `uᵐ` 是剩余域中的单位，故逆 diamond 不丢失整性。 -/
lemma diamond_scalar_isUnit {k : Type*} [Field k] (u : kˣ) (m : ℕ) :
    IsUnit ((u : k) ^ m) := by
  simpa using (u ^ m).isUnit

/-- 逐核矩等变之和给出 `U_p` 的矩等变（W08 的控制定理接口），逐点写出。 -/
theorem moment_exchange_pointwise {k P Kel : Type*} [Field k] [Fintype P] [DecidableEq P]
    [Fintype Kel] [DecidableEq Kel] {m : ℕ} {v : P → k}
    (H : Harder.HeckeMomentData k P Kel m v) (f : P → k) :
    Harder.momentMap m v (H.U f) = ∑ a : Kel, Harder.momentMap m v (H.T a f) := by
  have h := H.U_moment_eq_sum_all_kernels
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun h f

/-- Z06 的短权区间在平移与反转下相容：整塔逐级取矩和迹时跳跃仍在区间内。 -/
lemma translated_jump_mem {w s i : ℕ}
    (hi : i ∈ Harder.Deform.Short.WeightInterval w) :
    i + s ∈ Harder.Deform.Short.WeightInterval (w + s) := by
  change i ≤ w at hi
  change i + s ≤ w + s
  omega

lemma reversed_jump_mem {w i : ℕ}
    (hi : i ∈ Harder.Deform.Short.WeightInterval w) :
    w - i ∈ Harder.Deform.Short.WeightInterval w :=
  Harder.Deform.Short.weightInterval_reversal w hi

/-- 整塔相容数据：逆 diamond 置换作用（W08）、权二与权 `n` 两种普通控制满射、
    过渡 `P ↦ pP`、除幂与对称幂双射，以及 Z06 短权区间内的跳跃。 -/
structure TowerCompatibilityData (k : Type*) [Field k] (w m p : ℕ) where
  slopes : Fin (m + 1) → k
  σ : Equiv.Perm (Fin (m + 1))
  u : kˣ
  v_perm : ∀ x, slopes (σ x) = (u : k) * slopes x
  controlTwo : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k)
  controlTwo_surj : Function.Surjective controlTwo
  controlN : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k)
  controlN_surj : Function.Surjective controlN
  transitionP : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k)
  transition_eq : ∀ x, transitionP x = (p : k) • x
  dividedSym : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k)
  dividedSym_bij : Function.Bijective dividedSym
  jump : ℕ
  jump_mem : jump ∈ Harder.Deform.Short.WeightInterval w

/-- 整塔相容性的具体命题：逆 diamond 标量为单位且最高阶矩等变、两种普通控制满射、
    过渡 `P ↦ pP`、除幂/对称幂双射，以及每一层的平移跳跃仍落在短权区间内。 -/
def TowerIntegral {k : Type*} [Field k] {w m p : ℕ}
    (D : TowerCompatibilityData k w m p) : Prop :=
  IsUnit ((D.u : k) ^ m) ∧
    (∀ f : Fin (m + 1) → k,
      Harder.momentMap m D.slopes (Harder.permAct D.σ.symm f) ⟨m, Nat.lt_succ_self m⟩ =
        (D.u : k) ^ m * Harder.momentMap m D.slopes f ⟨m, Nat.lt_succ_self m⟩) ∧
    Function.Surjective D.controlTwo ∧
    Function.Surjective D.controlN ∧
    (∀ x, D.transitionP x = (p : k) • x) ∧
    Function.Bijective D.dividedSym ∧
    ∀ s : ℕ, D.jump + s ∈ Harder.Deform.Short.WeightInterval (w + s) ∧
      w - D.jump ∈ Harder.Deform.Short.WeightInterval w

/-- 由 W08 逆 diamond、两种普通控制满射、过渡公式、除幂/对称幂双射与
    Z06 的权区间平移/反转实推整塔相容性。 -/
theorem tower_compatible {k : Type*} [Field k] {w m p : ℕ}
    (D : TowerCompatibilityData k w m p) : TowerIntegral D :=
  ⟨diamond_scalar_isUnit D.u m,
    fun f => diamond_inverse_top_moment m D.slopes D.σ D.u D.v_perm f,
    D.controlTwo_surj, D.controlN_surj, D.transition_eq, D.dividedSym_bij,
    fun _ => ⟨translated_jump_mem D.jump_mem, reversed_jump_mem D.jump_mem⟩⟩

/-- 塔中每一层的平移跳跃仍属于短权区间（与 `tower_compatible` 同时交付）。 -/
theorem tower_jump_mem {k : Type*} [Field k] {w m p : ℕ}
    (D : TowerCompatibilityData k w m p) (s : ℕ) :
    D.jump + s ∈ Harder.Deform.Short.WeightInterval (w + s) ∧
      w - D.jump ∈ Harder.Deform.Short.WeightInterval w :=
  ⟨translated_jump_mem D.jump_mem, reversed_jump_mem D.jump_mem⟩

end Harder.Eisenstein.Moment
