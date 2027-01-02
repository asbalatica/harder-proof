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
# W24 (二)：开曲线整平滑类、垂直消去与共同满层 ζ 映射比较

对应 `Harder-Lean-Plan.md` 任务 W24（10.4、10.5）与论文 9058--9126 行。

1. 开曲线上的整平滑类由 W19 `SmoothedConductorSystem` 构造；在垂直局部化
   `V=R_(ϖ)` 上，W19 的 `factor_eq` 与两个约化非零条件
   `res(σc)≠1, res(σd)≠1` 推出平滑因子剩余非零，从而是 `V` 的单位。
   由此实际消去平滑因子，得到未平滑整类的基变换。
2. 共同满层张量系数 `b_{j+1}=F.coeff j` 定义 Betti 类上的矩映射
   `commonLevelMomentBetti`；W19 的约化因子与圆分扭转分别给出两权共同的
   平滑因子以及 `r0=2 → r0=n` 的 `ζ^m` 扭转。
3. ζ 比较结构把 W19 共同满层 `F`、W24 平滑系统 `openData`、W24 垂直复形
   `vertTwo/vertN`、原始平滑 ζ 映射与开上同调矩映射放在同一个结构中。
   Kato 的基类同余（论文 9101--9108 行）在张成基 `e_α` 上给出未除平滑
   因子的同余；除以垂直单位后得到剩余 ζ 映射在张成基上的相容性，再用
   张成线性代数推出开/抛物复形上的整体等式。
4. 外部输入仅为 Kato 的原始基类同余与上同调矩映射；垂直单位判据、因子
   消去、张量扭转、基张成、平滑后同余与抛物传输均为实际证明。
-/

/-! ## 1. 垂直局部化、整平滑类与因子的实际消去 -/

section VerticalLocalisation

/-- 垂直局部化 `V=R_(ϖ)` 的剩余域数据：`residue` 的核等于极大理想，故
剩余非零元素不在极大理想中，从而是单位。 -/
structure VerticalLocalisationData (V K : Type*) [CommRing V] [IsLocalRing V]
    [Field K] where
  residue : V →+* K
  ker_residue : RingHom.ker residue = IsLocalRing.maximalIdeal V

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
`V` 上的类模，`baseChange : C →ₗ[R] CV` 为局部化线性映射。平滑因子的
两个约化因子 `σc, σd` 均不等于 `1`，由此推出平滑因子在 `V` 中可逆。 -/
structure OpenSmoothedClassData
    (R C CV V K : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [CommRing V] [Algebra R V] [IsLocalRing V]
    [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV] [Field K]
    {ι : Type*} [DecidableEq ι] where
  vertical : VerticalLocalisationData V K
  smoothing : Harder.Moment.Smoothing.SmoothedConductorSystem (R := R) (C := C) (ι := ι)
  baseChange : C →ₗ[R] CV
  sigma_c_ne_one :
    vertical.residue (algebraMap R V smoothing.σc) ≠ 1
  sigma_d_ne_one :
    vertical.residue (algebraMap R V smoothing.σd) ≠ 1

namespace OpenSmoothedClassData

variable {R C CV V K : Type*} [CommRing R] [AddCommGroup C] [Module R C]
  [CommRing V] [Algebra R V] [IsLocalRing V]
  [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV] [Field K]
  {ι : Type*} [DecidableEq ι]
  (D : OpenSmoothedClassData R C CV V K (ι := ι))

/-- 由 W19 `factor_eq` 与两个约化非零条件推出平滑因子的垂直剩余非零。 -/
lemma smoothing_factor_residue_ne_zero :
    D.vertical.residue (algebraMap R V D.smoothing.smoothingFactor) ≠ 0 := by
  intro h0
  have hfacV : algebraMap R V D.smoothing.smoothingFactor =
      (1 - algebraMap R V D.smoothing.σc) *
        (1 - algebraMap R V D.smoothing.σd) := by
    have h := congrArg (algebraMap R V) D.smoothing.factor_eq
    simpa using h
  have hprod : D.vertical.residue
      ((1 - algebraMap R V D.smoothing.σc) *
        (1 - algebraMap R V D.smoothing.σd)) = 0 := by
    rw [← hfacV]
    exact h0
  rw [map_mul] at hprod
  rcases mul_eq_zero.mp hprod with hc | hd
  · have hc' : 1 - D.vertical.residue (algebraMap R V D.smoothing.σc) = 0 := by
      simpa [map_sub, map_one] using hc
    have hceq : D.vertical.residue (algebraMap R V D.smoothing.σc) = 1 :=
      (sub_eq_zero.mp hc').symm
    exact D.sigma_c_ne_one hceq
  · have hd' : 1 - D.vertical.residue (algebraMap R V D.smoothing.σd) = 0 := by
      simpa [map_sub, map_one] using hd
    have hdeq : D.vertical.residue (algebraMap R V D.smoothing.σd) = 1 :=
      (sub_eq_zero.mp hd').symm
    exact D.sigma_d_ne_one hdeq

/-- 平滑因子在垂直局部化 `V` 上是单位。 -/
lemma smoothing_factor_isUnit_on_vertical :
    IsUnit (algebraMap R V D.smoothing.smoothingFactor) :=
  vertical_isUnit_of_residue_ne_zero D.vertical D.smoothing_factor_residue_ne_zero

/-- 在 `V` 上消去平滑因子：局部化后的平滑类等于平滑因子乘未平滑类的
基变换；由因子为 `V` 的单位，乘以逆单位后得到未平滑整类的基变换。 -/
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

/-! ## 2. 约化平滑因子与共同满层张量扭转 -/

section CommonLevelSmoothing

/-- 权二与权 `n` 两个分支（及任意单项指标）上的约化平滑因子都等于
同一个 `(1-σc)(1-σd)`（W19）。 -/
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

/-- 共同满层的张量展开（W19 `CommonFullLevelData.tensor_expansion`）。 -/
theorem common_level_tensor_expansion {R : Type*} [CommRing R]
    (F : Harder.Moment.Smoothing.CommonFullLevelData R) :
    (Polynomial.C F.u * Polynomial.X + Polynomial.C F.v) ^ F.m =
      ∑ j : Fin (F.m + 1), F.tensorTerm j :=
  F.tensor_expansion

/-- `r_0=2` 与 `r_0=n` 的张量总和相差圆分扭转 `ζ^m`
（W19 `cyclotomic_twist_r0_change`）。 -/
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

/-! ## 3. 共同满层 Betti 矩映射与张成线性代数 -/

section CommonLevelMoment

/-- 共同满层张量系数 `b_{j+1}=F.coeff j` 给出的基类像：
`e_α ↦ ∑_j b_{j+1} e_{(α,j)}`（论文 9101--9108 行）。 -/
noncomputable def commonLevelBasisImage
    {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]
    {Α : Type*} [DecidableEq Α]
    (F : Harder.Moment.Smoothing.CommonFullLevelData R) (α : Α) :
    (Α × Fin (F.m + 1)) →₀ V :=
  ∑ j : Fin (F.m + 1),
    algebraMap R V (F.coeff j) • Finsupp.single (α, j) (1 : V)

/-- Betti 类上的共同满层矩映射：由基类像线性延拓得到。 -/
noncomputable def commonLevelMomentBetti
    (R V : Type*) [CommRing R] [CommRing V] [Algebra R V]
    (Α : Type*) [DecidableEq Α]
    (F : Harder.Moment.Smoothing.CommonFullLevelData R) :
    (Α →₀ V) →ₗ[V] (Α × Fin (F.m + 1) →₀ V) :=
  Finsupp.linearCombination V (fun α => commonLevelBasisImage (V := V) F α)

lemma commonLevelMomentBetti_single
    {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]
    {Α : Type*} [DecidableEq Α]
    (F : Harder.Moment.Smoothing.CommonFullLevelData R) (α : Α) :
    commonLevelMomentBetti R V Α F (Finsupp.single α (1 : V)) =
      commonLevelBasisImage (V := V) F α := by
  simp [commonLevelMomentBetti, Finsupp.linearCombination_single]

/-- 单基点 `e_α = Finsupp.single α 1` 张成整个 Betti 模。 -/
lemma finsupp_single_span_top
    {V : Type*} [CommRing V] {Α : Type*} [DecidableEq Α] :
    Submodule.span V
        (Set.range fun α : Α => (Finsupp.single α (1 : V) : Α →₀ V)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨f, ?_⟩
  simp only [Finsupp.smul_single_one]
  exact Finsupp.sum_single f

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

end CommonLevelMoment

/-! ## 4. 统一 ζ 比较结构：平滑类、共同满层矩与抛物—开复形 -/

section ZetaComparison

/-- W24 第 4--5 项的统一 ζ 比较数据。它同时包含：
* `openData`：W24 开曲线整平滑类与垂直局部化；
* `fullLevel`：W19/W24 共同满层张量与圆分系数 `F.coeff`；
* `vertTwo`, `vertN`：W24 实际 0--1--2 复形与垂直拟同构；
* `rawZetaTwo`, `rawZetaN`：除平滑因子之前的 Kato 原始 ζ 映射；
* `momentCohomOpen`：开上同调上的共同满层矩映射；
* `kato_basis_congruence`：Kato 在张成基 `e_α` 上的原始同余。

平滑因子由 `openData.smoothing.smoothingFactor` 给出，并在
`Vertical` 局部化中为可逆单位；`dividedZeta*` 将其除后得到通常的剩余 ζ 映射。 -/
structure ZetaComparisonData
    (R C CV V K : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [CommRing V] [Algebra R V] [IsLocalRing V]
    [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV]
    [Field K]
    {ι : Type*} [DecidableEq ι]
    (Α : Type*) [DecidableEq Α] where
  openData : OpenSmoothedClassData R C CV V K (ι := ι)
  fullLevel : Harder.Moment.Smoothing.CommonFullLevelData R
  vertTwo : Harder.Eisenstein.Vertical.VerticalQuasiIsoData V
  vertN : Harder.Eisenstein.Vertical.VerticalQuasiIsoData V
  rawZetaTwo : (Α →₀ V) →ₗ[V] vertTwo.complexP.H1
  rawZetaN : (Α × Fin (fullLevel.m + 1) →₀ V) →ₗ[V] vertN.complexP.H1
  momentCohomOpen : vertTwo.complexU.H1 →ₗ[V] vertN.complexU.H1
  kato_basis_congruence : ∀ α : Α,
    momentCohomOpen (vertTwo.H1Equiv (rawZetaTwo (Finsupp.single α (1 : V)))) =
      vertN.H1Equiv (rawZetaN (commonLevelMomentBetti R V Α fullLevel
        (Finsupp.single α (1 : V))))

namespace ZetaComparisonData

variable {R C CV V K : Type*} [CommRing R] [AddCommGroup C] [Module R C]
  [CommRing V] [Algebra R V] [IsLocalRing V]
  [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV]
  [Field K]
  {ι : Type*} [DecidableEq ι]
  {Α : Type*} [DecidableEq Α]
  (D : ZetaComparisonData R C CV V K (ι := ι) Α)

/-- 垂直单位：由 W24 平滑因子剩余非零推出的逆单位。 -/
noncomputable def verticalUnit : Vˣ :=
  (D.openData.smoothing_factor_isUnit_on_vertical).unit⁻¹

lemma verticalUnit_mul_factor :
    (D.verticalUnit : V) *
      algebraMap R V D.openData.smoothing.smoothingFactor = 1 :=
  IsUnit.val_inv_mul D.openData.smoothing_factor_isUnit_on_vertical

/-- 除以平滑因子后的权二抛物 ζ 映射。 -/
noncomputable def dividedZetaTwoPar :
    (Α →₀ V) →ₗ[V] D.vertTwo.complexP.H1 where
  toFun x := (D.verticalUnit : V) • D.rawZetaTwo x
  map_add' := by
    intro x y
    simp [smul_add]
  map_smul' := by
    intro a x
    simp [smul_smul, mul_comm, mul_left_comm]

/-- 除以平滑因子后的权 `n` 抛物 ζ 映射。 -/
noncomputable def dividedZetaNPar :
    (Α × Fin (D.fullLevel.m + 1) →₀ V) →ₗ[V] D.vertN.complexP.H1 where
  toFun x := (D.verticalUnit : V) • D.rawZetaN x
  map_add' := by
    intro x y
    simp [smul_add]
  map_smul' := by
    intro a x
    simp [smul_smul, mul_comm, mul_left_comm]

/-- 权二开上同调 ζ 映射（经垂直拟同构）。 -/
noncomputable def zetaTwoOpen :
    (Α →₀ V) →ₗ[V] D.vertTwo.complexU.H1 :=
  D.vertTwo.H1Equiv.toLinearMap.comp D.dividedZetaTwoPar

/-- 权 `n` 开上同调 ζ 映射（经垂直拟同构）。 -/
noncomputable def zetaNOpen :
    (Α × Fin (D.fullLevel.m + 1) →₀ V) →ₗ[V] D.vertN.complexU.H1 :=
  D.vertN.H1Equiv.toLinearMap.comp D.dividedZetaNPar

/-- Kato 原始基类同余除以同一垂直单位后，剩余 ζ 映射在张成基上相容。 -/
lemma divided_basis_congruence (α : Α) :
    D.momentCohomOpen
        (D.vertTwo.H1Equiv (D.dividedZetaTwoPar (Finsupp.single α (1 : V)))) =
      D.vertN.H1Equiv
        (D.dividedZetaNPar (commonLevelMomentBetti R V Α D.fullLevel
          (Finsupp.single α (1 : V)))) := by
  let e₂ : Α →₀ V := Finsupp.single α (1 : V)
  let eₙ : (Α × Fin (D.fullLevel.m + 1)) →₀ V :=
    commonLevelMomentBetti R V Α D.fullLevel e₂
  have hraw := D.kato_basis_congruence α
  calc
    D.momentCohomOpen
        (D.vertTwo.H1Equiv (D.dividedZetaTwoPar e₂))
        = (D.verticalUnit : V) •
            D.momentCohomOpen (D.vertTwo.H1Equiv (D.rawZetaTwo e₂)) := by
          simp [dividedZetaTwoPar, e₂, map_smul]
    _ = (D.verticalUnit : V) •
          D.vertN.H1Equiv (D.rawZetaN eₙ) := by
          rw [hraw]
    _ = D.vertN.H1Equiv (D.dividedZetaNPar eₙ) := by
          simp [dividedZetaNPar, eₙ, map_smul]

/-- 在开上同调上，除平滑因子后的 ζ 映射与共同满层矩映射在张成基上相容，
从而在整个 Betti 模上比较。 -/
theorem open_zeta_intertwines :
    D.momentCohomOpen.comp D.zetaTwoOpen =
      D.zetaNOpen.comp (commonLevelMomentBetti R V Α D.fullLevel) := by
  apply linearMap_eq_of_eq_on_span
    (f := D.momentCohomOpen.comp D.zetaTwoOpen)
    (g := D.zetaNOpen.comp (commonLevelMomentBetti R V Α D.fullLevel))
    (S := Set.range fun α : Α => (Finsupp.single α (1 : V) : Α →₀ V))
    (finsupp_single_span_top (V := V) (Α := Α))
  intro x hx
  rcases hx with ⟨α, rfl⟩
  simpa [zetaTwoOpen, zetaNOpen, LinearMap.comp_apply] using
    D.divided_basis_congruence α

/-- 将开上同调比较经逆垂直拟同构送回抛物复形。 -/
theorem parabolic_zeta_intertwines :
    (D.vertN.H1Equiv.symm.toLinearMap.comp
        (D.momentCohomOpen.comp D.vertTwo.H1Equiv.toLinearMap)).comp
        D.dividedZetaTwoPar =
      D.dividedZetaNPar.comp (commonLevelMomentBetti R V Α D.fullLevel) := by
  apply linearMap_eq_of_eq_on_span
    (f := (D.vertN.H1Equiv.symm.toLinearMap.comp
      (D.momentCohomOpen.comp D.vertTwo.H1Equiv.toLinearMap)).comp
      D.dividedZetaTwoPar)
    (g := D.dividedZetaNPar.comp (commonLevelMomentBetti R V Α D.fullLevel))
    (S := Set.range fun α : Α => (Finsupp.single α (1 : V) : Α →₀ V))
    (finsupp_single_span_top (V := V) (Α := Α))
  intro x hx
  rcases hx with ⟨α, rfl⟩
  have h := D.divided_basis_congruence α
  change D.vertN.H1Equiv.symm
      (D.momentCohomOpen
        (D.vertTwo.H1Equiv (D.dividedZetaTwoPar (Finsupp.single α (1 : V))))) =
    D.dividedZetaNPar
      (commonLevelMomentBetti R V Α D.fullLevel (Finsupp.single α (1 : V)))
  rw [h]
  exact D.vertN.H1Equiv.symm_apply_apply _

/-- 两条分支的实际垂直复形性质与未扭正部相容性（W24 第 3 项）作为命题。 -/
def transitionAndPlus : Prop :=
  (Subsingleton D.vertTwo.complexP.H0 ∧
      Subsingleton D.vertTwo.complexP.H2 ∧
      Subsingleton D.vertTwo.complexU.H0 ∧
      Subsingleton D.vertTwo.complexU.H2 ∧
      Module.Free V D.vertTwo.complexP.H1 ∧
      Module.Free V D.vertTwo.complexU.H1 ∧
      Module.Finite V D.vertTwo.complexP.H1 ∧
      Module.Finite V D.vertTwo.complexU.H1 ∧
      D.vertTwo.plusP = D.vertTwo.plusU ∧
      Module.finrank V D.vertTwo.complexP.H1 =
        Module.finrank V D.vertTwo.complexU.H1 ∧
      Function.Bijective D.vertTwo.boundaryComplex.d) ∧
    (Subsingleton D.vertN.complexP.H0 ∧
      Subsingleton D.vertN.complexP.H2 ∧
      Subsingleton D.vertN.complexU.H0 ∧
      Subsingleton D.vertN.complexU.H2 ∧
      Module.Free V D.vertN.complexP.H1 ∧
      Module.Free V D.vertN.complexU.H1 ∧
      Module.Finite V D.vertN.complexP.H1 ∧
      Module.Finite V D.vertN.complexU.H1 ∧
      D.vertN.plusP = D.vertN.plusU ∧
      Module.finrank V D.vertN.complexP.H1 =
        Module.finrank V D.vertN.complexU.H1 ∧
      Function.Bijective D.vertN.boundaryComplex.d)

theorem transition_and_plus : D.transitionAndPlus := by
  exact ⟨Harder.Eisenstein.Vertical.vertical_quasi_iso_and_plus_compatibility D.vertTwo,
    Harder.Eisenstein.Vertical.vertical_quasi_iso_and_plus_compatibility D.vertN⟩

end ZetaComparisonData

end ZetaComparison

/-! ## 5. W24 第 4--5 项的汇合接口 -/

section W24Summary

/-- W24 第 4--5 项汇合：垂直局部化上的平滑因子单位与消去、共同满层平滑
因子与扭转、实际垂直复形相容性，以及除以平滑因子后的剩余 ζ 映射在开/抛物
复形上的共同满层矩比较。所有结论由统一结构 `Z` 中的字段实际推出。 -/
theorem zeta_comparison_summary
    {R C CV V K : Type*}
    [CommRing R] [AddCommGroup C] [Module R C]
    [CommRing V] [Algebra R V] [IsLocalRing V]
    [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV]
    [Field K]
    {ι : Type*} [DecidableEq ι]
    {Α : Type*} [DecidableEq Α]
    (Z : ZetaComparisonData R C CV V K (ι := ι) Α)
    {k : Type*} [Field k] [CharP k Z.fullLevel.smoothing.p]
    (ρ : R →+* k) (jTwo jN : ℕ)
    (ζ : Rˣ) (Saux : Finset ι) :
    (∃ u : Vˣ,
      ((u : V) * algebraMap R V Z.openData.smoothing.smoothingFactor = 1) ∧
      ((u : V) • Z.openData.baseChange
          (Z.openData.smoothing.smoothedClass Saux) =
        Z.openData.baseChange
          (Z.openData.smoothing.unsmoothedClass Saux))) ∧
    (ρ Z.openData.smoothing.smoothingFactor =
        (1 - ρ Z.openData.smoothing.σc) *
          (1 - ρ Z.openData.smoothing.σd) ∧
      ρ Z.openData.smoothing.smoothingFactor =
        Harder.Moment.Smoothing.smoothingFactor
          Z.fullLevel.smoothing.p Z.fullLevel.smoothing.c
          Z.fullLevel.smoothing.d 2 jTwo
          (ρ Z.openData.smoothing.σc) (ρ Z.openData.smoothing.σd) ∧
      ρ Z.openData.smoothing.smoothingFactor =
        Harder.Moment.Smoothing.smoothingFactor
          Z.fullLevel.smoothing.p Z.fullLevel.smoothing.c
          Z.fullLevel.smoothing.d Z.fullLevel.n jN
          (ρ Z.openData.smoothing.σc) (ρ Z.openData.smoothing.σd) ∧
      Harder.Moment.Smoothing.smoothingFactor
          Z.fullLevel.smoothing.p Z.fullLevel.smoothing.c
          Z.fullLevel.smoothing.d 2 jTwo
          (ρ Z.openData.smoothing.σc) (ρ Z.openData.smoothing.σd) =
        Harder.Moment.Smoothing.smoothingFactor
          Z.fullLevel.smoothing.p Z.fullLevel.smoothing.c
          Z.fullLevel.smoothing.d Z.fullLevel.n jN
          (ρ Z.openData.smoothing.σc) (ρ Z.openData.smoothing.σd)) ∧
    ((Polynomial.C Z.fullLevel.u * Polynomial.X +
          Polynomial.C Z.fullLevel.v) ^ Z.fullLevel.m =
        ∑ j : Fin (Z.fullLevel.m + 1), Z.fullLevel.tensorTerm j ∧
      (∑ j : Fin (Z.fullLevel.m + 1),
          Z.fullLevel.tensorAtR0Two ζ j) =
        (∑ j : Fin (Z.fullLevel.m + 1),
          Z.fullLevel.tensorAtR0N ζ j) *
          Polynomial.C (((ζ : Rˣ) : R) ^ Z.fullLevel.m)) ∧
    Z.transitionAndPlus ∧
    (Z.momentCohomOpen.comp Z.zetaTwoOpen =
        Z.zetaNOpen.comp (commonLevelMomentBetti R V Α Z.fullLevel) ∧
      (Z.vertN.H1Equiv.symm.toLinearMap.comp
          (Z.momentCohomOpen.comp Z.vertTwo.H1Equiv.toLinearMap)).comp
          Z.dividedZetaTwoPar =
        Z.dividedZetaNPar.comp (commonLevelMomentBetti R V Α Z.fullLevel)) := by
  refine ⟨Z.openData.smoothedClass_cancel_at_vertical Saux,
    smoothing_factor_common_both_weights Z.openData.smoothing
      Z.fullLevel.smoothing ρ Z.fullLevel.n jTwo jN,
    ⟨common_level_tensor_expansion Z.fullLevel,
      common_level_tensor_twist Z.fullLevel ζ⟩,
    Z.transition_and_plus,
    ⟨Z.open_zeta_intertwines, Z.parabolic_zeta_intertwines⟩⟩

end W24Summary

end Harder.Eisenstein.Zeta
