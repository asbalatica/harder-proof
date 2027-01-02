import Mathlib.Tactic
import Harder.Eisenstein.Vertical
import Harder.Eisenstein.Moment
import Harder.Moment.Smoothing

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Eisenstein.Zeta

/-!
# W24 (二)：开曲线整平滑类、垂直消去与 ζ 映射比较

对应 `Harder-Lean-Plan.md` 任务 W24（10.4、10.5，前置 W19、W21）
与论文 9058--9126 行。

1. 在开曲线上，W19 的 `SmoothedConductorSystem` 构造整平滑类
   `smoothedClass S = (1-σc)(1-σd) • integralClass S`。
   在垂直局部化 `V=R_(ϖ)` 上，约化非零的平滑因子为单位，故可在 `V`
   中消去它，得到未平滑整类的像；其他素数处没有 Euler 因子。
2. W19 的约化平滑因子公式给出权二与权 `n`、不同单项分支上的共同因子
   `(1-σc)(1-σd)`；共同满层的张量展开与圆分扭转关系给出 `r0=2` 与
   `r0=n` 张量之和的扭转公式。
3. 单分支 ζ 映射给出 `P_i^+ ⊗ V → H¹(C_i(P_i)) ⊗ V` 的整线性映射
   （经垂直拟同构可取开上同调为值域）。
4. 剩余 ζ 比较的线性代数核心：若两个线性映射在一组张成集上相等，则
   它们相等；结合 W19 的共同满层矩映射，得到开/抛物复形上的 ζ 映射
   相互比较，并保持 Betti 正部相容性。

外部 Kato 的 ζ 映射与共同满层矩构造以显式线性映射字段传入；垂直单位
判据、标量消去、张量扭转、张成线性代数与抛物—开传输均为实际证明。
-/

/-! ## 1. 垂直局部化、整平滑类与因子的消去 -/

section VerticalLocalisation

/-- 垂直局部化 `V=R_(ϖ)` 的剩余域数据：`residue : V →+* K` 的核等于
极大理想。于是剩余非零元素不在极大理想中，从而是 `V` 的单位。 -/
structure VerticalLocalisationData (V K : Type*) [CommRing V] [IsLocalRing V]
    [Field K] where
  residue : V →+* K
  ker_residue : RingHom.ker residue = IsLocalRing.maximalIdeal V

/-- 在局部环 `V` 中，剩余非零即单位。 -/
lemma vertical_isUnit_of_residue_ne_zero {V K : Type*} [CommRing V] [IsLocalRing V]
    [Field K] (D : VerticalLocalisationData V K) {x : V}
    (hx : D.residue x ≠ 0) : IsUnit x := by
  have hxker : x ∉ RingHom.ker D.residue := by
    intro hmem
    exact hx (RingHom.mem_ker.mp hmem)
  have hxmax : x ∉ IsLocalRing.maximalIdeal V := by
    simpa [D.ker_residue] using hxker
  exact (IsLocalRing.notMem_maximalIdeal).mp hxmax

/-- 开曲线上整平滑类的数据：`C` 为 `R` 上的整类模，`CV` 为垂直局部化
`V` 上的类模，`baseChange : C →ₗ[R] CV` 为局部化基变换。平滑因子在
`V` 的剩余域中非零。 -/
structure OpenSmoothedClassData
    (R C CV V K : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [CommRing V] [Algebra R V] [IsLocalRing V]
    [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV] [Field K]
    {ι : Type*} [DecidableEq ι] where
  vertical : VerticalLocalisationData V K
  smoothing : Harder.Moment.Smoothing.SmoothedConductorSystem (R := R) (C := C) (ι := ι)
  baseChange : C →ₗ[R] CV
  factor_nonzero : vertical.residue (algebraMap R V smoothing.smoothingFactor) ≠ 0

namespace OpenSmoothedClassData

variable {R C CV V K : Type*} [CommRing R] [AddCommGroup C] [Module R C]
  [CommRing V] [Algebra R V] [IsLocalRing V]
  [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV] [Field K]
  {ι : Type*} [DecidableEq ι]
  (D : OpenSmoothedClassData R C CV V K (ι := ι))

/-- 平滑因子在垂直局部化 `V` 上是单位。 -/
lemma smoothing_factor_isUnit_on_vertical :
    IsUnit (algebraMap R V D.smoothing.smoothingFactor) :=
  vertical_isUnit_of_residue_ne_zero D.vertical D.factor_nonzero

/-- 在 `V` 上消去平滑因子：局部化后的平滑类是平滑因子乘以未平滑整类的
基变换；由因子为 `V` 的单位，乘以逆单位后得到未平滑整类的基变换。
`S` 为任意辅助导子集合，平滑因子与 `S` 无关（W19）。 -/
theorem smoothedClass_cancel_at_vertical (S : Finset ι) :
    ∃ u : Vˣ,
      ((u : V) * algebraMap R V D.smoothing.smoothingFactor = 1) ∧
      ((u : V) • D.baseChange (D.smoothing.smoothedClass S) =
        D.baseChange (D.smoothing.unsmoothedClass S)) := by
  have hunit := D.smoothing_factor_isUnit_on_vertical
  refine ⟨hunit.unit⁻¹, ?_, ?_⟩
  · exact IsUnit.val_inv_mul hunit
  · rw [Harder.Moment.Smoothing.SmoothedConductorSystem.smoothedClass_eq]
    rw [map_smul]
    rw [← IsScalarTower.algebraMap_smul V D.smoothing.smoothingFactor]
    rw [smul_smul]
    rw [IsUnit.val_inv_mul hunit]
    rw [one_smul]

/-- 局部化平滑类与未平滑类的显式关系（消去前）。 -/
lemma localized_smoothedClass_eq (S : Finset ι) :
    D.baseChange (D.smoothing.smoothedClass S) =
      (algebraMap R V D.smoothing.smoothingFactor) •
        D.baseChange (D.smoothing.unsmoothedClass S) := by
  rw [Harder.Moment.Smoothing.SmoothedConductorSystem.smoothedClass_eq]
  rw [map_smul]
  rw [← IsScalarTower.algebraMap_smul V D.smoothing.smoothingFactor]

end OpenSmoothedClassData

end VerticalLocalisation

/-! ## 2. 约化平滑因子与共同满层矩 -/

section CommonLevelSmoothing

/-- 权二与权 `n` 两个分支（及任意单项指标）上的约化平滑因子都等于
同一个 `(1-σc)(1-σd)`。这是 W19 `reduced_smoothing_factor_common` 与
`reduced_smoothing_factor_independent` 的直接汇合。 -/
theorem smoothing_factor_common_both_weights
    {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    {ι : Type*} [DecidableEq ι] {k : Type*} [Field k]
    (D : Harder.Moment.Smoothing.SmoothedConductorSystem (R := R) (C := C) (ι := ι))
    (S : Harder.Moment.Smoothing.SmoothingIntegers) [CharP k S.p]
    (ρ : R →+* k) (n jTwo jN : ℕ) :
    ρ D.smoothingFactor = (1 - ρ D.σc) * (1 - ρ D.σd) ∧
      ρ D.smoothingFactor =
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d 2 jTwo
          (ρ D.σc) (ρ D.σd) ∧
      ρ D.smoothingFactor =
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d n jN
          (ρ D.σc) (ρ D.σd) ∧
      Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d 2 jTwo
          (ρ D.σc) (ρ D.σd) =
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d n jN
          (ρ D.σc) (ρ D.σd) := by
  have hcommon :=
    Harder.Moment.Smoothing.reduced_smoothing_factor_common D S ρ 2 jTwo
  have hTwo :=
    Harder.Moment.Smoothing.reduced_factor_eq D S ρ 2 jTwo
  have hN :=
    Harder.Moment.Smoothing.reduced_factor_eq D S ρ n jN
  have hind :=
    Harder.Moment.Smoothing.reduced_smoothing_factor_independent D S ρ 2 jTwo n jN
  exact ⟨hcommon, hTwo, hN, hind⟩

/-- 共同满层的张量展开：标记点张量是 `j` 项之和（W19
`CommonFullLevelData.tensor_expansion`）。 -/
theorem common_level_tensor_expansion {R : Type*} [CommRing R]
    (F : Harder.Moment.Smoothing.CommonFullLevelData R) :
    (Polynomial.C F.u * Polynomial.X + Polynomial.C F.v) ^ F.m =
      ∑ j : Fin (F.m + 1), F.tensorTerm j :=
  F.tensor_expansion

/-- `r_0=2` 与 `r_0=n` 的张量总和相差圆分扭转 `ζ^m`（论文 1458--1466
行，W19 `CommonFullLevelData.cyclotomic_twist_r0_change`）。 -/
theorem common_level_tensor_twist {R : Type*} [CommRing R]
    (F : Harder.Moment.Smoothing.CommonFullLevelData R) (ζ : Rˣ) :
    (∑ j : Fin (F.m + 1), F.tensorAtR0Two ζ j) =
      (∑ j : Fin (F.m + 1), F.tensorAtR0N ζ j) *
        Polynomial.C (((ζ : Rˣ) : R) ^ F.m) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact (F.cyclotomic_twist_r0_change ζ j).symm

end CommonLevelSmoothing

/-! ## 3. 张成集上的线性代数与剩余 ζ 映射比较 -/

section SpanningComparison

/-- 两个线性映射若在一组张成集上相等，则在全部元素上相等。 -/
lemma linearMap_eq_of_eq_on_span {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f g : M →ₗ[R] N) (S : Set M) (hspan : Submodule.span R S = ⊤)
    (h : ∀ x ∈ S, f x = g x) : f = g := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span R S := by rw [hspan]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y hx hy ihx ihy => simp [ihx, ihy]
  | smul a x hx ih => simp [ih]

/-- 剩余 ζ 比较数据：两个权的 ζ 映射 `zetaTwo`, `zetaN`、共同满层矩映射
`momentBetti`（Betti 上的线性等价）与 `momentCohom`（上同调上的线性映射），
以及一组张成集；在张成集上矩映射与 ζ 映射相容。取 `V=K=k((X))` 即论文
9119--9125 行的剩余比较；取 `V=R_(ϖ)` 则得到局部化上的比较。 -/
structure ZetaComparisonData (V B₂ Bₙ H₂ Hₙ : Type*) [CommRing V]
    [AddCommGroup B₂] [Module V B₂]
    [AddCommGroup Bₙ] [Module V Bₙ]
    [AddCommGroup H₂] [Module V H₂]
    [AddCommGroup Hₙ] [Module V Hₙ] where
  zetaTwo : B₂ →ₗ[V] H₂
  zetaN : Bₙ →ₗ[V] Hₙ
  momentBetti : B₂ ≃ₗ[V] Bₙ
  momentCohom : H₂ →ₗ[V] Hₙ
  spanning : Set B₂
  spanning_span : Submodule.span V spanning = ⊤
  compatible : ∀ x ∈ spanning,
    momentCohom (zetaTwo x) = zetaN (momentBetti x)

namespace ZetaComparisonData

variable {V B₂ Bₙ H₂ Hₙ : Type*} [CommRing V]
  [AddCommGroup B₂] [Module V B₂]
  [AddCommGroup Bₙ] [Module V Bₙ]
  [AddCommGroup H₂] [Module V H₂]
  [AddCommGroup Hₙ] [Module V Hₙ]
  (D : ZetaComparisonData V B₂ Bₙ H₂ Hₙ)

/-- 剩余 ζ 映射在张成集上与矩映射相容，故在张成的全部源上相容：
`momentCohom ∘ zetaTwo = zetaN ∘ momentBetti`。 -/
theorem moment_intertwines_zeta :
    D.momentCohom.comp D.zetaTwo =
      D.zetaN.comp D.momentBetti.toLinearMap := by
  apply linearMap_eq_of_eq_on_span
    (f := D.momentCohom.comp D.zetaTwo)
    (g := D.zetaN.comp (D.momentBetti : B₂ →ₗ[V] Bₙ))
    (S := D.spanning) D.spanning_span
  intro x hx
  simpa [LinearMap.comp_apply] using D.compatible x hx

/-- 由于 `momentBetti` 是线性等价，ζ 映射 `zetaN` 可唯一地由 `zetaTwo`
经矩映射共轭得到。 -/
theorem zetaN_eq_on_moment_image (y : Bₙ) :
    D.zetaN y = D.momentCohom (D.zetaTwo (D.momentBetti.symm y)) := by
  have h := LinearMap.ext_iff.mp D.moment_intertwines_zeta
  have hxy := h (D.momentBetti.symm y)
  simpa [LinearMap.comp_apply] using hxy.symm

end ZetaComparisonData

end SpanningComparison

/-! ## 4. 抛物—开垂直拟同构与整 ζ 映射的传输 -/

section ParabolicOpenTransport

/-- 抛物分支的 ζ 比较数据：每条分支有 `P_i^+ ⊗ V → H¹(C_i(P_i)) ⊗ V`
的整 ζ 映射 `zeta_iParabolic`，经垂直拟同构 `H1Equiv : H¹(P_i) ≃ H¹(U_i)`
送到开上同调。`momentOpen` 为开上同调上的矩映射，`momentBetti` 为 Betti
正部上的共同满层矩等价；张成集上两者相容。 -/
structure ParabolicZetaComparisonData
    (V B₂ Bₙ Betti2 BettiN P₂ Pₙ U₂ Uₙ : Type*) [CommRing V]
    [AddCommGroup B₂] [Module V B₂]
    [AddCommGroup Bₙ] [Module V Bₙ]
    [AddCommGroup Betti2] [Module V Betti2]
    [AddCommGroup BettiN] [Module V BettiN]
    [AddCommGroup P₂] [Module V P₂]
    [AddCommGroup Pₙ] [Module V Pₙ]
    [AddCommGroup U₂] [Module V U₂]
    [AddCommGroup Uₙ] [Module V Uₙ] where
  vertTwo : Harder.Eisenstein.Vertical.VerticalQuasiIsoData V Betti2 P₂ U₂
  vertN : Harder.Eisenstein.Vertical.VerticalQuasiIsoData V BettiN Pₙ Uₙ
  zetaTwoParabolic : B₂ →ₗ[V] P₂
  zetaNParabolic : Bₙ →ₗ[V] Pₙ
  momentBetti : B₂ ≃ₗ[V] Bₙ
  momentOpen : U₂ →ₗ[V] Uₙ
  spanning : Set B₂
  spanning_span : Submodule.span V spanning = ⊤
  compatible : ∀ x ∈ spanning,
    momentOpen (vertTwo.H1Equiv (zetaTwoParabolic x)) =
      vertN.H1Equiv (zetaNParabolic (momentBetti x))

namespace ParabolicZetaComparisonData

variable {V B₂ Bₙ Betti2 BettiN P₂ Pₙ U₂ Uₙ : Type*} [CommRing V]
  [AddCommGroup B₂] [Module V B₂]
  [AddCommGroup Bₙ] [Module V Bₙ]
  [AddCommGroup Betti2] [Module V Betti2]
  [AddCommGroup BettiN] [Module V BettiN]
  [AddCommGroup P₂] [Module V P₂]
  [AddCommGroup Pₙ] [Module V Pₙ]
  [AddCommGroup U₂] [Module V U₂]
  [AddCommGroup Uₙ] [Module V Uₙ]
  (D : ParabolicZetaComparisonData V B₂ Bₙ Betti2 BettiN P₂ Pₙ U₂ Uₙ)

/-- 先把抛物 ζ 映射经垂直拟同构送到开上同调，再在开复形上用共同满层
矩映射比较；张成集上的相容性给出开上同调映射的等式。 -/
theorem open_zeta_intertwines :
    D.momentOpen.comp
        (D.vertTwo.H1Equiv.toLinearMap.comp D.zetaTwoParabolic) =
      (D.vertN.H1Equiv.toLinearMap.comp D.zetaNParabolic).comp
        D.momentBetti.toLinearMap := by
  apply linearMap_eq_of_eq_on_span
    (f := D.momentOpen.comp
      (D.vertTwo.H1Equiv.toLinearMap.comp D.zetaTwoParabolic))
    (g := (D.vertN.H1Equiv.toLinearMap.comp D.zetaNParabolic).comp
      D.momentBetti.toLinearMap)
    (S := D.spanning) D.spanning_span
  intro x hx
  simpa [LinearMap.comp_apply] using D.compatible x hx

/-- 将开上同调上的比较经逆垂直拟同构送回抛物复形：得到抛物 ζ 映射与
开矩映射（经两边垂直拟同构传送）之间的等式。 -/
theorem parabolic_zeta_intertwines :
    (D.vertN.H1Equiv.symm.toLinearMap.comp
        (D.momentOpen.comp D.vertTwo.H1Equiv.toLinearMap)).comp
        D.zetaTwoParabolic =
      D.zetaNParabolic.comp D.momentBetti.toLinearMap := by
  apply linearMap_eq_of_eq_on_span
    (f := (D.vertN.H1Equiv.symm.toLinearMap.comp
        (D.momentOpen.comp D.vertTwo.H1Equiv.toLinearMap)).comp
        D.zetaTwoParabolic)
    (g := D.zetaNParabolic.comp D.momentBetti.toLinearMap)
    (S := D.spanning) D.spanning_span
  intro x hx
  have hc := D.compatible x hx
  simp [LinearMap.comp_apply, hc]

/-- 两条分支的抛物—开垂直拟同构均保持未扭 Betti 正部，并给出一致数
相等（由 W24 `vertical_quasi_iso_and_plus_compatibility` 实推）。 -/
theorem transition_and_plus :
    (D.vertTwo.plusP = D.vertTwo.plusU ∧ D.vertN.plusP = D.vertN.plusU) ∧
      Module.finrank V P₂ = Module.finrank V U₂ ∧
      Module.finrank V Pₙ = Module.finrank V Uₙ := by
  have h2 :=
    Harder.Eisenstein.Vertical.vertical_quasi_iso_and_plus_compatibility D.vertTwo
  have hN :=
    Harder.Eisenstein.Vertical.vertical_quasi_iso_and_plus_compatibility D.vertN
  obtain ⟨_, _, _, _, _, _, hplus2, hrank2⟩ := h2
  obtain ⟨_, _, _, _, _, _, hplusN, hrankN⟩ := hN
  exact ⟨⟨hplus2, hplusN⟩, hrank2, hrankN⟩

end ParabolicZetaComparisonData

end ParabolicOpenTransport

/-! ## 5. W24 第 4--5 项的汇合接口 -/

section W24Summary

/-- W24 第 4--5 项汇合：开曲线平滑类在垂直局部化的可逆消去、约化平滑
因子在两个权上的共同性、共同满层张量展开与圆分扭转、抛物—开正部相容，
以及剩余 ζ 映射在开/抛物复形上的矩比较。所有被调用的外部输入均由
`O`、`F`、`Z` 的字段消费，其余结论为实际证明。 -/
theorem zeta_comparison_summary
    {R C CV V K k : Type*}
    [CommRing R] [AddCommGroup C] [Module R C]
    [CommRing V] [Algebra R V] [IsLocalRing V]
    [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV]
    [Field K] [Field k]
    {ι : Type*} [DecidableEq ι]
    (O : OpenSmoothedClassData R C CV V K (ι := ι))
    (F : Harder.Moment.Smoothing.CommonFullLevelData R)
    (ζ : Rˣ)
    (S : Harder.Moment.Smoothing.SmoothingIntegers) [CharP k S.p]
    (ρ : R →+* k)
    (jTwo jN : ℕ)
    {B₂ Bₙ Betti2 BettiN P₂ Pₙ U₂ Uₙ : Type*}
    [AddCommGroup B₂] [Module V B₂]
    [AddCommGroup Bₙ] [Module V Bₙ]
    [AddCommGroup Betti2] [Module V Betti2]
    [AddCommGroup BettiN] [Module V BettiN]
    [AddCommGroup P₂] [Module V P₂]
    [AddCommGroup Pₙ] [Module V Pₙ]
    [AddCommGroup U₂] [Module V U₂]
    [AddCommGroup Uₙ] [Module V Uₙ]
    (Z : ParabolicZetaComparisonData V B₂ Bₙ Betti2 BettiN P₂ Pₙ U₂ Uₙ)
    (Saux : Finset ι) :
    (∃ u : Vˣ,
      ((u : V) * algebraMap R V O.smoothing.smoothingFactor = 1) ∧
      ((u : V) • O.baseChange (O.smoothing.smoothedClass Saux) =
        O.baseChange (O.smoothing.unsmoothedClass Saux))) ∧
    (ρ O.smoothing.smoothingFactor =
        (1 - ρ O.smoothing.σc) * (1 - ρ O.smoothing.σd) ∧
      ρ O.smoothing.smoothingFactor =
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d 2 jTwo
          (ρ O.smoothing.σc) (ρ O.smoothing.σd) ∧
      ρ O.smoothing.smoothingFactor =
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d F.n jN
          (ρ O.smoothing.σc) (ρ O.smoothing.σd) ∧
      Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d 2 jTwo
          (ρ O.smoothing.σc) (ρ O.smoothing.σd) =
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d F.n jN
          (ρ O.smoothing.σc) (ρ O.smoothing.σd)) ∧
    ((Polynomial.C F.u * Polynomial.X + Polynomial.C F.v) ^ F.m =
        ∑ j : Fin (F.m + 1), F.tensorTerm j ∧
      (∑ j : Fin (F.m + 1), F.tensorAtR0Two ζ j) =
        (∑ j : Fin (F.m + 1), F.tensorAtR0N ζ j) *
          Polynomial.C (((ζ : Rˣ) : R) ^ F.m)) ∧
    ((Z.vertTwo.plusP = Z.vertTwo.plusU ∧
        Z.vertN.plusP = Z.vertN.plusU) ∧
      Module.finrank V P₂ = Module.finrank V U₂ ∧
      Module.finrank V Pₙ = Module.finrank V Uₙ) ∧
    (Z.momentOpen.comp
          (Z.vertTwo.H1Equiv.toLinearMap.comp Z.zetaTwoParabolic) =
        (Z.vertN.H1Equiv.toLinearMap.comp Z.zetaNParabolic).comp
          Z.momentBetti.toLinearMap ∧
      (Z.vertN.H1Equiv.symm.toLinearMap.comp
          (Z.momentOpen.comp Z.vertTwo.H1Equiv.toLinearMap)).comp
          Z.zetaTwoParabolic =
        Z.zetaNParabolic.comp Z.momentBetti.toLinearMap) := by
  refine ⟨O.smoothedClass_cancel_at_vertical Saux,
    smoothing_factor_common_both_weights O.smoothing S ρ F.n jTwo jN,
    ⟨common_level_tensor_expansion F, common_level_tensor_twist F ζ⟩,
    Z.transition_and_plus,
    ⟨Z.open_zeta_intertwines, Z.parabolic_zeta_intertwines⟩⟩

end W24Summary

end Harder.Eisenstein.Zeta
