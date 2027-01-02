import Harder.Det.WeightTwo
import Harder.Moment.Smoothing
import Harder.Selmer.Torsion
import Mathlib.RingTheory.PowerSeries.Basic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Det.IrredBK

/-!
# W20 · 不可约分支的权二提升、重数一与短类

对应 `Harder-Lean-Plan.md` 任务 W20（§2.7，前置 W10、W18、W19，直接下游 W33）
与论文 1366--1643 行、特别 1412--1442 行（权二商与重数一）、1444--1507 行
（共同满层矩比较）、1539--1603 行（余数幂级数环上的行列式比较）以及
1605--1643 行（临界长度与剩余短类）。

本文件按任务卡四项组织：

1. **分歧重数一与 Fricke 对偶。** 在有限维向量空间上建立 `FrickeHeckeSystem`：
   自伴 Hecke 算子的共同特征空间与其对偶作用于同一不可约 `m`-体系；利用 Fricke
   配对将 Hecke 极大理想的商空间维数与 Jacobian 扭结特征空间维数相等同，
   再由 Buzzard 附录定理 6.1 的“重数一”输入得维数二；并记录尖边界只贡献
   Eisenstein 体系，故不可约分支无边界贡献。
2. **权二提升与指定剩余商的矩比较。** 以显式结构 `WeightTwoLiftData` 记录
   RS 附录定理 6.1 的权二提升、共轭新形式、行列式给出的非平凡 nebentypus
   `ω^{-m}`、素数层与非 CM 排除；用 W19 的共同满层展开与圆分扭转证明
   `r_0=2` 与 `r_0=n` 两部分张量项的精确矩比较。
3. **高权行列式单位性。** 结合 W18 的权二坐标单位性、W19 的共同约化平滑因子，
   在 `k[[X]]` 中从 `u F_g = v F_f`、`u` 与 `F_g` 为单位推出 `F_f`（及 `v`）
   为单位，把权二生成性传到不可约分支的高权行列式。
4. **临界长度与非零短扩张。** 以 W11/W18 的单位行列式与 Kato 长度数据、
   W10 的系数长正合列，在不变量消失与临界长度正性下证明
   `len H^1_f = L_𝔭 > 0`、乘法映射单射，并抽出非零剩余短类。

外部自守/判据（Buzzard、RS、Kato、DFG）按计划 §5 以显式结构蕴涵传入；
所有线性代数、环论与维数结论为具体证明。 -/

/-! ## 1. 分歧重数一、Fricke 自伴配对与 Hecke 商 -/

section RamifiedMultiplicity

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- 由 Fricke 对偶与 Hecke 算子得到的自伴配对系统：`B` 是完美配对
`V ≃ V^*`，每个 `T i` 关于 `B` 自伴，特征值为 `lambda i`。 -/
structure FrickeHeckeSystem (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  m : ℕ
  T : Fin m → V →ₗ[k] V
  lambda : Fin m → k
  B : V →ₗ[k] Module.Dual k V
  B_bijective : Function.Bijective B
  selfAdjoint : ∀ (i : Fin m) (v w : V), (B (T i v)) w = (B v) (T i w)

namespace FrickeHeckeSystem

variable (F : FrickeHeckeSystem k V)

/-- 极大理想中的 Hecke 平移 `T_i - λ_i`。 -/
def shift (i : Fin F.m) : V →ₗ[k] V :=
  F.T i - F.lambda i • LinearMap.id

/-- Jacobian 扭结特征空间：所有 `T_i` 的共同特征向量。 -/
def eigenspace : Submodule k V :=
  ⨅ i : Fin F.m, LinearMap.ker (F.shift i)

/-- Hecke 极大理想作用在协变同调上的像子空间。 -/
def idealImage : Submodule k V :=
  ⨆ i : Fin F.m, LinearMap.range (F.shift i)

/-- 对偶作用在 `V^*` 上的共同特征子空间。 -/
def dualEigenspace : Submodule k (Module.Dual k V) :=
  ⨅ i : Fin F.m, LinearMap.ker ((F.T i).dualMap - F.lambda i • LinearMap.id)

lemma mem_dualEigenspace {φ : Module.Dual k V} :
    φ ∈ F.dualEigenspace ↔ ∀ i : Fin F.m,
      (F.T i).dualMap φ = F.lambda i • φ := by
  simp only [dualEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

lemma mem_eigenspace_iff (v : V) :
    v ∈ F.eigenspace ↔ ∀ i : Fin F.m, F.T i v = F.lambda i • v := by
  rw [show v ∈ F.eigenspace ↔
      ∀ i : Fin F.m, v ∈ LinearMap.ker (F.shift i) from
    Submodule.mem_iInf (fun j : Fin F.m => LinearMap.ker (F.shift j))]
  constructor
  · intro h i
    have hi := h i
    rw [LinearMap.mem_ker] at hi
    exact sub_eq_zero.mp (by simpa [shift] using hi)
  · intro h i
    rw [LinearMap.mem_ker]
    change F.shift i v = 0
    rw [shift]
    exact sub_eq_zero.mpr (h i)

/-- Hecke 平移的像与对偶共同特征空间互为对偶零化子。 -/
lemma dualEigenspace_eq_dualAnnihilator :
    F.dualEigenspace = F.idealImage.dualAnnihilator := by
  apply le_antisymm
  · intro φ hφ
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    have hle : F.idealImage ≤ LinearMap.ker φ := by
      refine iSup_le ?_
      intro i w hw
      obtain ⟨y, rfl⟩ := hw
      have h := F.mem_dualEigenspace.mp hφ i
      have hw' := LinearMap.congr_fun h y
      have hz : φ (F.shift i y) = 0 := by
        calc φ (F.shift i y)
            = φ (F.T i y) - F.lambda i * φ y := by
                simp [shift, map_sub, map_smul, smul_eq_mul]
          _ = ((F.T i).dualMap φ) y - F.lambda i * φ y := rfl
          _ = 0 := by
              rw [LinearMap.dualMap_apply]
              simp [LinearMap.smul_apply, smul_eq_mul] at hw'
              rw [hw', sub_self]
      exact LinearMap.mem_ker.mpr hz
    exact LinearMap.mem_ker.mp (hle hx)
  · intro φ hφ
    rw [F.mem_dualEigenspace]
    intro i
    ext w
    have h : F.shift i w ∈ F.idealImage := by
      refine Submodule.mem_iSup_of_mem i ?_
      exact LinearMap.mem_range_self _ w
    have hz :=
      (Submodule.mem_dualAnnihilator (W := F.idealImage) φ).mp hφ (F.shift i w) h
    have hz' : φ (F.T i w) - F.lambda i * φ w = 0 := by
      simpa [shift, map_sub, map_smul, smul_eq_mul] using hz
    simp only [LinearMap.dualMap_apply, LinearMap.smul_apply]
    have hEq := sub_eq_zero.mp hz'
    simpa [smul_eq_mul] using hEq

/-- 非退化配对 `B` 的核仅零。 -/
lemma B_eq_zero_iff (v : V) : F.B v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact F.B_bijective.1 (by simp [h])
  · intro h
    rw [h]
    simp

/-- 自伴完美配对把 Jacobian 扭结特征空间同构到对偶共同特征空间。 -/
lemma dual_eigenspace_equiv_eigenspace [FiniteDimensional k V] :
    Nonempty (F.eigenspace ≃ₗ[k] F.dualEigenspace) := by
  have hmap : ∀ v : V, v ∈ F.eigenspace ↔ F.B v ∈ F.dualEigenspace := by
    intro v
    constructor
    · intro hv
      rw [F.mem_dualEigenspace]
      intro i
      ext w
      have hTv := (F.mem_eigenspace_iff v).mp hv i
      calc ((F.T i).dualMap (F.B v)) w
          = (F.B v) (F.T i w) := rfl
        _ = (F.B (F.T i v)) w := (F.selfAdjoint i v w).symm
        _ = (F.B (F.lambda i • v)) w := by rw [hTv]
        _ = F.lambda i * (F.B v) w := by simp [map_smul, smul_eq_mul]
        _ = (F.lambda i • F.B v) w := by simp [smul_eq_mul]
    · intro hv
      refine (F.mem_eigenspace_iff v).mpr ?_
      intro i
      have hi := (F.mem_dualEigenspace.mp hv) i
      have hzero : F.B (F.T i v) = F.B (F.lambda i • v) := by
        ext w
        calc (F.B (F.T i v)) w
            = (F.B v) (F.T i w) := F.selfAdjoint i v w
          _ = ((F.T i).dualMap (F.B v)) w := rfl
          _ = (F.lambda i • F.B v) w := by rw [hi]
          _ = F.lambda i * (F.B v) w := by simp [smul_eq_mul]
          _ = (F.B (F.lambda i • v)) w := by simp [map_smul, smul_eq_mul]
      exact F.B_bijective.1 hzero
  let f : F.eigenspace →ₗ[k] F.dualEigenspace :=
    { toFun := fun v => ⟨F.B v.1, (hmap v.1).mp v.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply F.B_bijective.1
    have := congrArg Subtype.val hxy
    simpa [f] using this
  have hf_surj : Function.Surjective f := by
    rintro ⟨φ, hφ⟩
    let v : V := Classical.choose (F.B_bijective.2 φ)
    have hBv : F.B v = φ := Classical.choose_spec (F.B_bijective.2 φ)
    have hv_mem : v ∈ F.eigenspace := by
      apply (hmap v).mpr
      rw [hBv]
      exact hφ
    refine ⟨⟨v, hv_mem⟩, ?_⟩
    apply Subtype.ext
    change F.B v = φ
    exact hBv
  exact ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩

/-- Fricke 配对把 Jacobian 扭结特征空间的维数（Buzzard 重数一）转为 Hecke
极大理想商空间的维数。 -/
lemma finrank_quotient_eq_eigenspace [FiniteDimensional k V] :
    Module.finrank k (V ⧸ F.idealImage) = Module.finrank k F.eigenspace := by
  have hann := F.dualEigenspace_eq_dualAnnihilator
  obtain ⟨e⟩ := F.dual_eigenspace_equiv_eigenspace
  calc Module.finrank k (V ⧸ F.idealImage)
      = Module.finrank k F.idealImage.dualAnnihilator := by
        rw [← (Subspace.quotEquivAnnihilator F.idealImage).finrank_eq]
    _ = Module.finrank k F.dualEigenspace := by rw [← hann]
    _ = Module.finrank k F.eigenspace := by rw [← e.finrank_eq]

end FrickeHeckeSystem

/-- 分歧重数一输入（Buzzard 附录定理 6.1）：在 `2<n<p` 且残差行列式在
`p` 分歧（即惯性群 `I` 上非平凡）时，Jacobian 扭结特征空间的维数为二。 -/
structure RamifiedMultiplicityOneData (k V : Type*) [Field k]
    [AddCommGroup V] [Module k V] (F : FrickeHeckeSystem k V)
    (I : Type*) [Group I] where
  n : ℕ
  p : ℕ
  hp : Nat.Prime p
  two_lt_n : 2 < n
  n_lt_p : n < p
  detChar : I →* kˣ
  determinant_ramified : ∃ g : I, detChar g ≠ 1
  buzzard_eigenspace_dim : Module.finrank k F.eigenspace = 2

/-- 分歧重数一以及 Fricke 配对给出 Hecke 商维数二（论文 1412--1425 行）。 -/
theorem ramified_multiplicity_one_to_hecke_quotient
    {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Group I]
    (F : FrickeHeckeSystem k V) (D : RamifiedMultiplicityOneData k V F I) :
    Nat.Prime D.p ∧ 2 < D.n ∧ D.n < D.p ∧ (∃ g : I, D.detChar g ≠ 1) ∧
      Module.finrank k F.eigenspace = 2 ∧
      Module.finrank k (V ⧸ F.idealImage) = 2 := by
  have hquot : Module.finrank k (V ⧸ F.idealImage) =
      Module.finrank k F.eigenspace := F.finrank_quotient_eq_eigenspace
  have hq2 : Module.finrank k (V ⧸ F.idealImage) = 2 := by
    rw [hquot, D.buzzard_eigenspace_dim]
  exact ⟨D.hp, D.two_lt_n, D.n_lt_p, D.determinant_ramified,
    D.buzzard_eigenspace_dim, hq2⟩

/-- 相对同调尖边界只贡献 Eisenstein 体系；在不可约剩余体系下边界为零
（论文 1424 行）。 -/
structure CuspidalBoundaryData (k V : Type*) [Field k]
    [AddCommGroup V] [Module k V] where
  boundary : Submodule k V
  eisenstein : V → Prop
  boundary_eisenstein : ∀ x : V, x ∈ boundary → eisenstein x
  no_eisenstein : ∀ x : V, ¬ eisenstein x

lemma CuspidalBoundaryData.boundary_eq_bot
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (D : CuspidalBoundaryData k V) :
    D.boundary = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact False.elim (D.no_eisenstein x (D.boundary_eisenstein x hx))

end RamifiedMultiplicity

/-! ## 2. 权二提升与指定剩余商的矩比较 -/

section WeightTwoLift

/-- 指定剩余商数据：满射的矩目标 `Sym^m E[p] → M(-1)`，目标维数为二。 -/
structure ResidualQuotientData (k Target : Type*) [Field k]
    [AddCommGroup Target] [Module k Target] (m : ℕ) where
  momentToTarget : (Fin (m + 1) → k) →ₗ[k] Target
  surjective : Function.Surjective momentToTarget
  finrank_eq_two : Module.finrank k Target = 2

lemma ResidualQuotientData.surjective_moment
    {k Target : Type*} [Field k] [AddCommGroup Target] [Module k Target] {m : ℕ}
    (Q : ResidualQuotientData k Target m) :
    Function.Surjective Q.momentToTarget := Q.surjective

lemma ResidualQuotientData.target_finrank
    {k Target : Type*} [Field k] [AddCommGroup Target] [Module k Target] {m : ℕ}
    (Q : ResidualQuotientData k Target m) :
    Module.finrank k Target = 2 := Q.finrank_eq_two

/-- RS 附录定理 6.1 的权二提升数据及论文 1426--1442 行的算术后果。 -/
structure WeightTwoLiftData (k Target Form : Type*) [Field k]
    [AddCommGroup Target] [Module k Target] where
  n : ℕ
  p : ℕ
  m : ℕ
  hp : Nat.Prime p
  two_lt_n : 2 < n
  n_lt_p : n < p
  n_eq : n = m + 2
  m_pos : 0 < m
  quotient : ResidualQuotientData k Target m
  liftForm : Form
  liftWeight : ℕ
  liftWeight_eq : liftWeight = 2
  /-- 行列式给出的剩余 nebentypus 在生成元上的值 `ω^{-m}`，其阶为 `p-1`。 -/
  nebentypusGenerator : ℂˣ
  nebentypusOrder : orderOf nebentypusGenerator = p - 1
  level : ℕ
  level_cases : level = 1 ∨ level = p
  levelOne_nebentypus_trivial : level = 1 → nebentypusGenerator ^ (-(m : ℤ)) = 1
  cmConductor : Option ℕ
  cm_forces_conductorOne : ∀ c : ℕ, cmConductor = some c → c = 1
  infinity_minusOne_exponent : ℤ
  infinity_exponent_eq : infinity_minusOne_exponent = 1
  conductorOne_incompatible :
    cmConductor = some 1 → infinity_minusOne_exponent = 1 → False

namespace WeightTwoLiftData

variable {k Target Form : Type*} [Field k] [AddCommGroup Target] [Module k Target]
  (D : WeightTwoLiftData k Target Form)

/-- `m>0` 且 `m<p-1`，故剩余 nebentypus `ω^{-m}` 非平凡。 -/
lemma nebentypus_nontrivial :
    D.nebentypusGenerator ^ (-(D.m : ℤ)) ≠ 1 := by
  intro hpow
  have hdvd : ((D.p - 1 : ℕ) : ℤ) ∣ -(D.m : ℤ) := by
    have h := orderOf_dvd_iff_zpow_eq_one.mpr hpow
    rw [D.nebentypusOrder] at h
    exact h
  have hdvd_pos : ((D.p - 1 : ℕ) : ℤ) ∣ (D.m : ℤ) := (dvd_neg).mp hdvd
  have hm_lt : D.m < D.p - 1 := by
    have h := D.n_lt_p
    rw [D.n_eq] at h
    omega
  have hp1pos : (0 : ℤ) < ((D.p - 1 : ℕ) : ℤ) := by
    have := D.hp.two_le
    have hn := D.two_lt_n
    omega
  obtain ⟨q, hq⟩ := hdvd_pos
  have hmpos : (0 : ℤ) < (D.m : ℤ) := by exact_mod_cast D.m_pos
  have hqpos : 0 < q := by
    by_contra hnot
    have hqle : q ≤ 0 := le_of_not_gt hnot
    have hle : (D.m : ℤ) ≤ 0 := by
      rw [hq]
      exact mul_nonpos_of_nonneg_of_nonpos hp1pos.le hqle
    omega
  have hp1le : ((D.p - 1 : ℕ) : ℤ) ≤ (D.m : ℤ) := by
    calc ((D.p - 1 : ℕ) : ℤ) = ((D.p - 1 : ℕ) : ℤ) * 1 := by ring
      _ ≤ ((D.p - 1 : ℕ) : ℤ) * q := by
          have h1q : (1 : ℤ) ≤ q := by omega
          exact mul_le_mul_of_nonneg_left h1q hp1pos.le
      _ = (D.m : ℤ) := hq.symm
  omega

/-- 非平凡剩余 nebentypus 排除一级，故提升的层为素数 `p`。 -/
lemma level_is_prime : D.level = D.p := by
  rcases D.level_cases with h1 | hp
  · exact False.elim (D.nebentypus_nontrivial (D.levelOne_nebentypus_trivial h1))
  · exact hp

/-- 素数层与无穷型在 `-1` 上指数一不相容，故权二新形式 `g` 非 CM
（论文 1439--1441 行）。 -/
lemma no_CM : D.cmConductor = none := by
  cases hcm : D.cmConductor with
  | none => rfl
  | some c =>
      have hc : c = 1 := D.cm_forces_conductorOne c hcm
      subst hc
      exact False.elim (D.conductorOne_incompatible hcm D.infinity_exponent_eq)

/-- 权二提升的全部已验证性质与指定剩余商维数。 -/
theorem lift_and_residual_properties :
    Nat.Prime D.p ∧ 2 < D.n ∧ D.n < D.p ∧ D.n = D.m + 2 ∧
      D.liftWeight = 2 ∧
      Function.Surjective D.quotient.momentToTarget ∧
      Module.finrank k Target = 2 ∧
      D.nebentypusGenerator ^ (-(D.m : ℤ)) ≠ 1 ∧
      D.level = D.p ∧ D.cmConductor = none :=
  ⟨D.hp, D.two_lt_n, D.n_lt_p, D.n_eq, D.liftWeight_eq,
    D.quotient.surjective, D.quotient.finrank_eq_two,
    D.nebentypus_nontrivial, D.level_is_prime, D.no_CM⟩

end WeightTwoLiftData

/-- 论文 1444--1507 行的共同满层矩比较数据：权二提升、共同满层张量数据、
以及被比较的 `r_0=2` 与 `r_0=n` 两项。 -/
structure WeightTwoMomentData (k Target Form R : Type*) [Field k]
    [AddCommGroup Target] [Module k Target] [CommRing R] where
  lift : WeightTwoLiftData k Target Form
  fullLevel : Harder.Moment.Smoothing.CommonFullLevelData R
  m_match : lift.m = fullLevel.m
  n_match : lift.n = fullLevel.n

/-- 共同满层上 `r_0=2` 与 `r_0=n` 张量项的总和相差圆分扭转 `ζ^m`
（论文 1458--1466 行与 W19 `CommonFullLevelData.cyclotomic_twist_r0_change`）。 -/
theorem moment_tensor_sum_at_r0_two
    {R : Type*} [CommRing R] (F : Harder.Moment.Smoothing.CommonFullLevelData R)
    (ζ : Rˣ) :
    (∑ j : Fin (F.m + 1), F.tensorAtR0Two ζ j) =
      (∑ j : Fin (F.m + 1), F.tensorAtR0N ζ j) *
        Polynomial.C (((ζ : Rˣ) : R) ^ F.m) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact (F.cyclotomic_twist_r0_change ζ j).symm

/-- 权二提升与指定剩余商的矩比较：把 W19 的标记点张量展开、圆分扭转与
`WeightTwoLiftData` 的剩余商性质合并。 -/
theorem weightTwo_lift_and_moment_comparison
    {k Target Form R : Type*} [Field k] [AddCommGroup Target] [Module k Target] [CommRing R]
    (M : WeightTwoMomentData k Target Form R) (ζ : Rˣ) :
    M.lift.m = M.fullLevel.m ∧ M.lift.n = M.fullLevel.n ∧
      Nat.Prime M.lift.p ∧ 2 < M.lift.n ∧ M.lift.n < M.lift.p ∧
      M.lift.n = M.lift.m + 2 ∧ M.lift.liftWeight = 2 ∧
      Function.Surjective M.lift.quotient.momentToTarget ∧
      Module.finrank k Target = 2 ∧
      M.lift.nebentypusGenerator ^ (-(M.lift.m : ℤ)) ≠ 1 ∧
      M.lift.level = M.lift.p ∧ M.lift.cmConductor = none ∧
      (Polynomial.C M.fullLevel.u * Polynomial.X + Polynomial.C M.fullLevel.v) ^
          M.fullLevel.m = ∑ j : Fin (M.fullLevel.m + 1), M.fullLevel.tensorTerm j ∧
      (∑ j : Fin (M.fullLevel.m + 1), M.fullLevel.tensorAtR0Two ζ j) =
        (∑ j : Fin (M.fullLevel.m + 1), M.fullLevel.tensorAtR0N ζ j) *
          Polynomial.C (((ζ : Rˣ) : R) ^ M.fullLevel.m) := by
  refine ⟨M.m_match, M.n_match, M.lift.hp, M.lift.two_lt_n, M.lift.n_lt_p,
    M.lift.n_eq, M.lift.liftWeight_eq, M.lift.quotient.surjective,
    M.lift.quotient.finrank_eq_two, M.lift.nebentypus_nontrivial,
    M.lift.level_is_prime, M.lift.no_CM, M.fullLevel.tensor_expansion, ?_⟩
  exact moment_tensor_sum_at_r0_two M.fullLevel ζ

end WeightTwoLift

/-! ## 3. 权二生成性传到不可约分支的高权行列式 -/

section HighWeightDeterminant

/-- 论文 1549--1603 行的行列式比较数据：W18 的权二乘积分解给出权二坐标
`F_g` 为单位，W19 的共同满层平滑系统给出两侧相同的约化平滑因子，在
`k[[X]]` 中有比较关系 `u F_g = v F_f`，其中 `u` 为单位。 -/
structure HighWeightDeterminantData
    {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing R] [Algebra O R] [Module.Finite O R] [Module.Free O R]
    {ι aux : Type*} [Fintype ι] [DecidableEq aux]
    (k : Type*) [Field k] (C : Type*) [AddCommGroup C] [Module R C] where
  product : Harder.Det.WeightTwo.WeightTwoProductData (O := O) (R := R) ι
  index : ι
  smoothing : Harder.Moment.Smoothing.SmoothedConductorSystem (R := R) (C := C) (ι := aux)
  rho : R →+* k
  u : PowerSeries k
  v : PowerSeries k
  Fg : PowerSeries k
  Ff : PowerSeries k
  Fg_eq : Fg = PowerSeries.C (rho (product.coord index))
  u_unit : IsUnit u
  relation : u * Fg = v * Ff

namespace HighWeightDeterminantData

variable {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [Algebra O R] [Module.Finite O R] [Module.Free O R]
  {ι aux : Type*} [Fintype ι] [DecidableEq aux]
  {k : Type*} [Field k] {C : Type*} [AddCommGroup C] [Module R C]
  (X : HighWeightDeterminantData (O := O) (R := R) (ι := ι) (aux := aux) k C)

/-- 权二坐标在剩余幂级数环中的像仍是单位（W18 `coord_isUnit`）。 -/
lemma Fg_isUnit : IsUnit X.Fg := by
  rw [X.Fg_eq]
  exact (X.product.coord_isUnit X.index).map (PowerSeries.C.comp X.rho)

/-- 在 `k[[X]]` 中，`u` 与 `F_g` 为单位且 `u F_g = v F_f`，故 `F_f` 与 `v`
均为单位（论文 1598--1603 行）。 -/
lemma highWeight_determinant_unit :
    IsUnit X.Ff ∧ IsUnit X.v := by
  have hprod : IsUnit (X.v * X.Ff) := by
    rw [← X.relation]
    exact X.u_unit.mul X.Fg_isUnit
  exact ⟨(IsUnit.mul_iff.mp hprod).2, (IsUnit.mul_iff.mp hprod).1⟩

/-- 结合 W19 的约化平滑因子结论：所有分支与权的共同因子都是
`(1-σ_c)(1-σ_{d'})`，同时高权行列式坐标为单位。 -/
theorem highWeight_determinant_unit_with_smoothing
    (S : Harder.Moment.Smoothing.SmoothingIntegers) [CharP k S.p]
    (r0 j0 r1 j1 : ℕ) :
    IsUnit X.Ff ∧ IsUnit X.v ∧
      X.rho X.smoothing.smoothingFactor =
        (1 - X.rho X.smoothing.σc) * (1 - X.rho X.smoothing.σd) ∧
      Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d r0 j0
          (X.rho X.smoothing.σc) (X.rho X.smoothing.σd) =
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d r1 j1
          (X.rho X.smoothing.σc) (X.rho X.smoothing.σd) := by
  have hdet := X.highWeight_determinant_unit
  refine ⟨hdet.1, hdet.2, ?_, ?_⟩
  · exact Harder.Moment.Smoothing.reduced_smoothing_factor_common
      X.smoothing S X.rho r0 j0
  · exact Harder.Moment.Smoothing.reduced_smoothing_factor_independent
      X.smoothing S X.rho r0 j0 r1 j1

end HighWeightDeterminantData

end HighWeightDeterminant

/-! ## 4. 临界长度、无不变量与剩余短扩张 -/

section CriticalLengthShortClass

/-- 论文 1605--1643 行：W18 的单位行列式、W11 的 Kato 长度数据、W10 的
系数长正合列，以及不变量消失、临界长度正性与有限 Selmer 秩等式。 -/
structure CriticalLengthShortExtensionData
    {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing R] [Algebra O R] [Module.Finite O R] [Module.Free O R]
    {ι : Type*} [Fintype ι]
    {k : Type*} [Field k]
    {H0 H0r H1 H1r H2 : Type*}
    [AddCommGroup H0] [AddCommGroup H0r] [AddCommGroup H1]
    [AddCommGroup H1r] [AddCommGroup H2]
    [Module k H0] [Module k H0r] [Module k H1] [Module k H1r] [Module k H2] where
  product : Harder.Det.WeightTwo.WeightTwoProductData (O := O) (R := R) ι
  kato : Harder.Det.Specialise.KatoLengthData.{_, 0, 0} product.wedge
  invariant_zero : kato.lenH0D' = 0
  critical_positive : 0 < kato.Lp
  exactSeq : Harder.Selmer.Torsion.CoefficientLongExact (k := k) H0 H0r H1 H1r H2
  finiteDimensional : FiniteDimensional k exactSeq.finiteSelmer
  rank_eq_length : Module.finrank k exactSeq.finiteSelmer = kato.lenH1f

/-- 关键代数推论：单位行列式、不变量消失和临界长度正性给出
`len H^1_f = L_𝔭 > 0`、`ϖ` 在 `H¹` 上单射（由无不变量），并由 W10 的
双向比较抽出非零剩余短类（论文 1607--1643 行）。 -/
theorem nonzero_short_extension_from_critical_length
    {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing R] [Algebra O R] [Module.Finite O R] [Module.Free O R]
    {ι : Type*} [Fintype ι]
    {k : Type*} [Field k]
    {H0 H0r H1 H1r H2 : Type*}
    [AddCommGroup H0] [AddCommGroup H0r] [AddCommGroup H1]
    [AddCommGroup H1r] [AddCommGroup H2]
    [Module k H0] [Module k H0r] [Module k H1] [Module k H1r] [Module k H2]
    (D : CriticalLengthShortExtensionData (O := O) (R := R) (ι := ι) (k := k)
      (H0 := H0) (H0r := H0r) (H1 := H1) (H1r := H1r) (H2 := H2)) :
    IsUnit D.product.wedge ∧
      Harder.Det.Specialise.detVal D.product.wedge = 0 ∧
      D.kato.lenH1f = D.kato.Lp ∧ 0 < D.kato.lenH1f ∧
      Function.Injective D.exactSeq.mul ∧
      ∃ q : H1 ⧸ LinearMap.range D.exactSeq.mul, q ≠ 0 := by
  have hwedge : IsUnit D.product.wedge := D.product.wedge_isUnit
  have hdetval := Harder.Det.Specialise.kato_detVal_eq_zero D.kato
  have hlen := Harder.Det.Specialise.unit_det_length_formula_of_invariant_zero
    D.kato D.invariant_zero
  have hpos : 0 < D.kato.lenH1f := by
    rw [hlen]
    exact D.critical_positive
  have hrank : 0 < Module.finrank k D.exactSeq.finiteSelmer := by
    rw [D.rank_eq_length]
    exact hpos
  have hinj : Function.Injective D.exactSeq.mul := D.exactSeq.mul_injective
  haveI : FiniteDimensional k D.exactSeq.finiteSelmer := D.finiteDimensional
  obtain ⟨q, hq⟩ :=
    Harder.Selmer.Torsion.CoefficientLongExact.exists_nonzero_residual_short_class
      (C := D.exactSeq) hrank
  exact ⟨hwedge, hdetval, hlen, hpos, hinj, q, hq⟩

end CriticalLengthShortClass

/-! ## 5. 不可约分支的四项汇合 -/

/-- 前两项（分歧重数一/Fricke 商与权二提升/矩比较）的汇合接口。 -/
theorem ramified_lift_moment_package
    {k V I Target Form R : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group I]
    [AddCommGroup Target] [Module k Target] [CommRing R]
    (F : FrickeHeckeSystem k V) (H : RamifiedMultiplicityOneData k V F I)
    (M : WeightTwoMomentData k Target Form R) (ζ : Rˣ) :
    (Nat.Prime H.p ∧ 2 < H.n ∧ H.n < H.p ∧ (∃ g : I, H.detChar g ≠ 1) ∧
        Module.finrank k F.eigenspace = 2 ∧
        Module.finrank k (V ⧸ F.idealImage) = 2) ∧
      (M.lift.m = M.fullLevel.m ∧ M.lift.n = M.fullLevel.n ∧
        Nat.Prime M.lift.p ∧ 2 < M.lift.n ∧ M.lift.n < M.lift.p ∧
        M.lift.n = M.lift.m + 2 ∧ M.lift.liftWeight = 2 ∧
        Function.Surjective M.lift.quotient.momentToTarget ∧
        Module.finrank k Target = 2 ∧
        M.lift.nebentypusGenerator ^ (-(M.lift.m : ℤ)) ≠ 1 ∧
        M.lift.level = M.lift.p ∧ M.lift.cmConductor = none ∧
        (Polynomial.C M.fullLevel.u * Polynomial.X + Polynomial.C M.fullLevel.v) ^
            M.fullLevel.m = ∑ j : Fin (M.fullLevel.m + 1), M.fullLevel.tensorTerm j ∧
        (∑ j : Fin (M.fullLevel.m + 1), M.fullLevel.tensorAtR0Two ζ j) =
          (∑ j : Fin (M.fullLevel.m + 1), M.fullLevel.tensorAtR0N ζ j) *
            Polynomial.C (((ζ : Rˣ) : R) ^ M.fullLevel.m)) :=
  ⟨ramified_multiplicity_one_to_hecke_quotient F H,
    weightTwo_lift_and_moment_comparison M ζ⟩

/-- 后两项（高权行列式单位性与临界长度/无不变量的非零短类）的汇合接口。 -/
theorem highWeight_and_short_extension_package
    {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing R] [Algebra O R] [Module.Finite O R] [Module.Free O R]
    {ι aux : Type*} [Fintype ι] [DecidableEq aux] {C : Type*} [AddCommGroup C]
    [Module R C] {k : Type*} [Field k]
    {H0 H0r H1 H1r H2 : Type*}
    [AddCommGroup H0] [AddCommGroup H0r] [AddCommGroup H1]
    [AddCommGroup H1r] [AddCommGroup H2]
    [Module k H0] [Module k H0r] [Module k H1] [Module k H1r] [Module k H2]
    (X : HighWeightDeterminantData (O := O) (R := R) (ι := ι) (aux := aux) k C)
    (D : CriticalLengthShortExtensionData (O := O) (R := R) (ι := ι) (k := k)
      (H0 := H0) (H0r := H0r) (H1 := H1) (H1r := H1r) (H2 := H2))
    (S : Harder.Moment.Smoothing.SmoothingIntegers) [CharP k S.p]
    (r0 j0 r1 j1 : ℕ) :
    (IsUnit X.Ff ∧ IsUnit X.v ∧
        X.rho X.smoothing.smoothingFactor =
          (1 - X.rho X.smoothing.σc) * (1 - X.rho X.smoothing.σd) ∧
        Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d r0 j0
            (X.rho X.smoothing.σc) (X.rho X.smoothing.σd) =
          Harder.Moment.Smoothing.smoothingFactor S.p S.c S.d r1 j1
            (X.rho X.smoothing.σc) (X.rho X.smoothing.σd)) ∧
      (IsUnit D.product.wedge ∧
        Harder.Det.Specialise.detVal D.product.wedge = 0 ∧
        D.kato.lenH1f = D.kato.Lp ∧ 0 < D.kato.lenH1f ∧
        Function.Injective D.exactSeq.mul ∧
        ∃ q : H1 ⧸ LinearMap.range D.exactSeq.mul, q ≠ 0) :=
  ⟨X.highWeight_determinant_unit_with_smoothing S r0 j0 r1 j1,
    nonzero_short_extension_from_critical_length D⟩

end Harder.Det.IrredBK
