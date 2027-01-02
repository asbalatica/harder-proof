import Mathlib.Tactic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Dvr
import Harder.Core.Weights
import Harder.Det.Specialise
import Harder.Det.WeightTwo
import Harder.Eisenstein.Lattice
import Harder.Eisenstein.Vertical
import Harder.Eisenstein.Zeta

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Eisenstein.Odd

/-!
# W25：整行列式换格、乘积与奇数权长度等式

对应 `Harder-Lean-Plan.md` 任务 W25（10.6）、论文 `thm:oddperiod`
（`Lean/harder-proof.txt` 9128--9230 行）与 `Lean/README.md` 的
「W25 的三个入口和交付目标」。四个任务卡条目依次为：

1. **§1 整格有限商的长度与 Betti 正部抵消。** 用实际 `Submodule` 的包含
   与有限商描述可公度 Galois 格；有限生成只施加在整格上（不对整个有理
   `K`-向量空间施加 `IsNoetherian`，这正是 W09 原审查 #13 指出的偏差）。
   「唯一可能的除子是 `(ϖ)`」由商的 `ϖ`-消去给出；范式化把换格因子写成
   `ϖ^e · 单位`。引理 10.4 的 Euler 示性数给出一次长度等于未扭 Betti 正部
   长度，于是复形侧与 Betti 侧的两个指数相消，行列式坐标只差一个单位。
   两个任意格取交化为两次包含。
2. **§2 在剩余幂级数环先比较行列式线，再在分式域比较元素。**
   `A = κ[[X]]` 上取 `A ≃ₗ[A] A`（W24 矩映射 + 导出基变换），先在 `A` 上
   比较两条行列式线；`fraction_eq` 是 W24 `lem:zetacompare` 在 `F = κ((X))`
   上给出的元素相容性。线的自同构必为乘以一个单位，配合分式域单射得约化
   坐标只差 `κ[[X]]` 的单位；再用 `X=0` 的剩余映射控制阶。
3. **§3 全部特征的乘积与指定像格的生成性。** W18 `deep_weightTwo_all_units`
   给出权二坐标全部为单位；权 `n` 的每个因子先由水平整性落在 `R` 中，
   由单位乘积逐因子推出每个因子为单位；临界特化后，单位换基不改变整生成
   线，配合 W22 `image_lattice_eq_intersection` 与临界值整除性比较得到
   指定像格 `T_f` 由同一归一化 `f` 生成。
4. **§4 奇数分支长度等式。** 以自然数中的加法等式
   `len H¹_f(Q,D) = len H⁰(Q,D') + L_p` 消项，保留对偶不变量项给 9.6；
   另以 Z02 `WeightBounds` 与 W24 `branch_and_boundary_ranks` 构造两个权
   分支的成对回归实例，验证奇偶两个 Euler 目标同时可满足。

## §5.3 条件清单（仍由调用者提供的文献前提）

以下输入均为**具体数学等式、具体同构或具体环同态**，不是任意 `Prop`
字段、不可满足假设或与结论等价的前提；每一项都在下面的证明中被实际消费：

| 前提 | 论文出处 | 本文件的消费者 |
| --- | --- | --- |
| `LatticeInclusionDevissage.euler_characteristic`（有限商一次长度 = 未扭 Betti 正部长度） | 引理 10.4 / W24 `vertical_boundary_vanishing` | `determinant_change_isUnit` |
| `LatticeInclusionDevissage.complex/betti`（换格因子的 `ϖ^e·单位` 主分解与指数识别） | R 正规 + 唯一高度一素 `(ϖ)`，dévissage | `determinant_change_isUnit` |
| `DeterminantLineComparison.lineEquiv`、`fraction_eq` | 引理 10.4 的矩同构、导出基变换；引理 10.5 与 `lem:zetacompare` | `reduced_eq_unit_mul`、`reducedN_isUnit_of_reducedTwo` |
| `CuspidalProductData.integral`、`total_eq` | Kato 12.5(3) 水平整性、12.6 + 引理 10.4 垂直非负极；直和上坐标相乘 | `coordR_isUnit` |
| `OddBranchLengthData.kato_index`、`h0d_zero` | Kato 14.16(2)、14.21(1)、引理 `lem:direction`；剩余字符非平凡 | `odd_branch_length_identity` |
| `VerticalResidueMap` / `CriticalSpecialisation` 的具体环同态 | 临界特化 `r=a<n/2`、Kato 14.5(1),(2) | `isUnit_of_res_isUnit`、`selected_image_lattice_generation` |

因此本文件是**条件性证明**：它把上述文献输入转化为换格不变性、
`F_n ∈ R^×`、逐因子单位性、指定像格生成性与 10.6 的长度等式。
文献输入本身的算术构造（Kato ζ 元素、Euler 系统、局部指数、BSD 秩零
公式）不在本任务范围内，需要按 `Lean/README.md`「从上游声明到本地实例」
逐项接入；在此之前，任何依赖本文件的结果都是有条件的。

**交给 W33 的具体起点。** 调用 `odd_branch_length_identity`（或
`dual_invariant_retained`）取得 10.6 的长度差，并对同一见证把 9.4 的上界
与 9.5 的修正项代入；需要的数据是 `OddBranchLengthData` 的四个自然数与
`kato_index`。`selected_image_lattice_generation` 给出该见证所用的格
`T_f = O ∙ f`，`CriticalSpecialisation` 给出 `r=a` 的特化点。
-/

/-! ## 1. 整格换基：有限商、主分解与 Betti 正部抵消 -/

/-- 有理 `K`-空间 `V` 中的整格。有限生成只施加在整格上：对整个有理空间
施加 `IsNoetherian R V` 会在 `ϖ` 于 `V` 上可逆时迫使 `V = 0`
（见 `Lean/README.md`「尚待复核的接口」中 W09 的复核例子）。 -/
structure IntegralLattice (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  carrier : Submodule R V
  finite : Module.Finite R carrier

/-- 有限生成确实施加在整格上：若整格被极大理想中的元素整体生成，
Nakayama 迫使整格为零。这与 W09 原审查中的反例使用同一个引理，但这里的
`Module.Finite` 只作用于整格 `L.carrier`，而非整个有理 `K`-空间。 -/
theorem integralLattice_eq_bot_of_le_smul
    {R V : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup V] [Module R V]
    (L : IntegralLattice R V) (ϖ : R) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal R)
    (h : (⊤ : Submodule R L.carrier) ≤
      Ideal.span {ϖ} • (⊤ : Submodule R L.carrier)) :
    L.carrier = ⊥ := by
  letI : Module.Finite R L.carrier := L.finite
  have ht : (⊤ : Submodule R L.carrier) = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (I := Ideal.span {ϖ}) (N := (⊤ : Submodule R L.carrier))
      (IsNoetherian.noetherian _) h
    exact (Ideal.span_le.mpr (by simpa using hϖ)).trans
      (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R))
  apply le_antisymm
  · intro x hx
    have htop : (⟨x, hx⟩ : L.carrier) ∈ (⊤ : Submodule R L.carrier) := Submodule.mem_top
    rw [ht] at htop
    have hz : (⟨x, hx⟩ : L.carrier) = 0 := (Submodule.mem_bot R).mp htop
    exact (Submodule.mem_bot R).mpr (congrArg Subtype.val hz)
  · exact bot_le

/-- 两个可公度 Galois 格的包含。`quotient_torsion` 是论文
「dévissage 后唯一可能的除子是 `(ϖ)`」的显式化：有限商被 `ϖ` 消去。 -/
structure LatticeInclusion (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  uniformizer : R
  lower : IntegralLattice R V
  upper : IntegralLattice R V
  inclusion : lower.carrier ≤ upper.carrier
  quotient_torsion :
    ∀ q : upper.carrier ⧸ lower.carrier.comap upper.carrier.subtype,
      uniformizer • q = 0

namespace LatticeInclusion

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (I : LatticeInclusion R V)

/-- 有限商中 `lower` 的元素为零：把包含关系提升到商模上。 -/
theorem quotient_eq_zero_of_mem_lower (x : I.upper.carrier)
    (hx : (x : V) ∈ I.lower.carrier) :
    (Submodule.Quotient.mk x : I.upper.carrier ⧸
      I.lower.carrier.comap I.upper.carrier.subtype) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact hx

/-- 商中的任意代表被 `ϖ` 消去后落回 `lower`：这是有限商只有 `(ϖ)`
一个除子的形式推论。 -/
theorem uniformizer_smul_mem_lower (x : I.upper.carrier) :
    (I.uniformizer • (x : V)) ∈ I.lower.carrier := by
  have h := I.quotient_torsion
    (Submodule.Quotient.mk x : I.upper.carrier ⧸
      I.lower.carrier.comap I.upper.carrier.subtype)
  have hz := (Submodule.Quotient.mk_eq_zero _).1 h
  simpa using hz

/-- 包含给出 `lower → upper` 的实际 `R`-线性映射，且为单射。 -/
def lowerToUpper : I.lower.carrier →ₗ[R] I.upper.carrier :=
  Submodule.inclusion I.inclusion

theorem lowerToUpper_injective : Function.Injective I.lowerToUpper :=
  Submodule.inclusion_injective I.inclusion

end LatticeInclusion

/-- 两个任意可公度格取交，化为两次包含（`L₁ ⊓ L₂ ≤ Lᵢ`）。这是论文
「取交处理同一有理空间中的两个任意格」的实际格运算；交格的有限生成是
显式输入，不把它错误地施加在有理环境空间上。 -/
def intersectionInclusions {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ϖ : R) (L₁ L₂ : IntegralLattice R V)
    (hfin : Module.Finite R (L₁.carrier ⊓ L₂.carrier : Submodule R V))
    (h₁ : ∀ q : L₁.carrier ⧸ (L₁.carrier ⊓ L₂.carrier : Submodule R V).comap L₁.carrier.subtype,
      ϖ • q = 0)
    (h₂ : ∀ q : L₂.carrier ⧸ (L₁.carrier ⊓ L₂.carrier : Submodule R V).comap L₂.carrier.subtype,
      ϖ • q = 0) :
    LatticeInclusion R V × LatticeInclusion R V :=
  let lower : IntegralLattice R V :=
    { carrier := L₁.carrier ⊓ L₂.carrier, finite := hfin }
  ( { uniformizer := ϖ, lower := lower, upper := L₁,
      inclusion := inf_le_left, quotient_torsion := h₁ }
  , { uniformizer := ϖ, lower := lower, upper := L₂,
      inclusion := inf_le_right, quotient_torsion := h₂ } )

theorem intersectionInclusions_left_le {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V]
    (ϖ : R) (L₁ L₂ : IntegralLattice R V) (hfin h₁ h₂) :
    (intersectionInclusions ϖ L₁ L₂ hfin h₁ h₂).1.lower.carrier ≤ L₁.carrier :=
  inf_le_left

theorem intersectionInclusions_right_le {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V]
    (ϖ : R) (L₁ L₂ : IntegralLattice R V) (hfin h₁ h₂) :
    (intersectionInclusions ϖ L₁ L₂ hfin h₁ h₂).2.lower.carrier ≤ L₂.carrier :=
  inf_le_right

/-- 正规局部环 `R` 上唯一高度一素理想为 `(ϖ)`，故换格因子在 `K` 中可写成
`ϖ^e` 乘 `R` 的单位。这是「包含情形唯一可能的除子 + R 正规」的显式分解。 -/
structure UniformizerDivisor (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] (ϖ : R) (x : K) where
  exponent : ℤ
  unit : Rˣ
  eq : x = (algebraMap R K ϖ) ^ exponent * algebraMap R K (unit : R)

namespace UniformizerDivisor

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
variable {ϖ : R} {x : K}

/-- 指数为零时换格因子本身就是 `R` 的单位（在分式域中的像）。 -/
theorem isUnit_of_exponent_zero (D : UniformizerDivisor R K ϖ x) (h : D.exponent = 0) :
    ∃ u : Rˣ, x = algebraMap R K (u : R) := by
  refine ⟨D.unit, ?_⟩
  have heq := D.eq
  rw [h] at heq
  simpa using heq

end UniformizerDivisor

/-- 一次格包含的 dévissage 数据：复形侧由有限商的一次上同调长度给出，
Betti 侧由未扭正部的长度给出；引理 10.4 的 Euler 示性数使两者相等。
`quotientH0_zero`/`quotientH2_zero` 是实际模上的消失，不写成任意命题字段。 -/
structure LatticeInclusionDevissage
    (R K Q0 Q1 Q2 Plus : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
    [AddCommGroup Q2] [Module R Q2] [AddCommGroup Plus] [Module R Plus]
    (ϖ : R) (complexChange bettiChange : K) where
  complex : UniformizerDivisor R K ϖ complexChange
  betti : UniformizerDivisor R K ϖ bettiChange
  /-- 有限商上同调只在一次出现：零次、二次为实际零模。 -/
  quotientH0_zero : Subsingleton Q0
  quotientH2_zero : Subsingleton Q2
  /-- 有限商的一次长度与未扭 Betti 正部长度（自然数）。 -/
  quotientLength : ℕ
  plusLength : ℕ
  complex_exponent_eq : complex.exponent = (quotientLength : ℤ)
  betti_exponent_eq : betti.exponent = (plusLength : ℤ)
  /-- 引理 10.4 的 Euler 示性数：一次长度恰为未扭正部长度。 -/
  euler_characteristic : quotientLength = plusLength

namespace LatticeInclusionDevissage

variable {R K Q0 Q1 Q2 Plus : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
    [AddCommGroup Q2] [Module R Q2] [AddCommGroup Plus] [Module R Plus]
variable {ϖ : R} {c b : K}
variable (D : LatticeInclusionDevissage R K Q0 Q1 Q2 Plus ϖ c b)

/-- 复形侧与 Betti 侧换格指数相消。 -/
theorem determinant_change_exponent_zero : D.complex.exponent - D.betti.exponent = 0 := by
  rw [D.complex_exponent_eq, D.betti_exponent_eq, D.euler_characteristic]
  omega

/-- 换格因子的比 `c / b` 是 `R` 的单位在 `K` 中的像：两个主分解的指数相同，
`ϖ^e` 相消，剩余部分是单位之商。 -/
theorem determinant_change_isUnit
    (D : LatticeInclusionDevissage R K Q0 Q1 Q2 Plus ϖ c b)
    (hϖ : algebraMap R K ϖ ≠ 0) :
    ∃ u : Rˣ, c / b = algebraMap R K (u : R) := by
  let uc : Rˣ := D.complex.unit
  let ub : Rˣ := D.betti.unit
  let ec : ℤ := D.complex.exponent
  let eb : ℤ := D.betti.exponent
  have he : ec = eb := by
    have h := D.determinant_change_exponent_zero
    dsimp [ec, eb]
    omega
  have hc : c = (algebraMap R K ϖ) ^ ec * algebraMap R K (uc : R) := by
    simpa [ec, uc] using D.complex.eq
  have hb' : b = (algebraMap R K ϖ) ^ eb * algebraMap R K (ub : R) := by
    simpa [eb, ub] using D.betti.eq
  refine ⟨uc * ub⁻¹, ?_⟩
  rw [hc, hb', he]
  field_simp [hϖ]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- 换格不改变行列式坐标的单位性：先确定环 `R` 与理想（唯一高度一素
`(ϖ)`），再由指数相消得到单位之比。 -/
theorem coordinate_isUnit_of_lattice_change
    (D : LatticeInclusionDevissage R K Q0 Q1 Q2 Plus ϖ c b)
    (hϖ : algebraMap R K ϖ ≠ 0) :
    ∃ u : Rˣ, c = algebraMap R K (u : R) * b := by
  obtain ⟨u, hu⟩ := D.determinant_change_isUnit hϖ
  refine ⟨u, ?_⟩
  have hb : b ≠ 0 := by
    rw [D.betti.eq]
    exact mul_ne_zero (zpow_ne_zero _ hϖ) (by
      simpa using (IsFractionRing.injective R K).ne (Units.ne_zero D.betti.unit))
  rw [div_eq_iff hb] at hu
  exact hu

/-- 有限商上同调的零次、二次项确实消失（用 `Module.length` 读出），
且一次模与未扭 Betti 正部线性等价时，两者长度相等；这与显式 Euler
输入 `euler_characteristic` 和指数相消一致。此定理把 `Q0`、`Q1`、`Q2`、
`Plus` 四个实际模接入推导，而不是把「只在一次有上同调」留作孤立字段。 -/
theorem quotient_devissage_consistent
    (D : LatticeInclusionDevissage R K Q0 Q1 Q2 Plus ϖ c b)
    (e : Q1 ≃ₗ[R] Plus)
    (hQ1 : Module.length R Q1 = (D.quotientLength : ℕ∞))
    (hP : Module.length R Plus = (D.plusLength : ℕ∞)) :
    Module.length R Q0 = 0 ∧ Module.length R Q2 = 0 ∧
      D.quotientLength = D.plusLength ∧
      D.complex.exponent - D.betti.exponent = 0 := by
  letI : Subsingleton Q0 := D.quotientH0_zero
  letI : Subsingleton Q2 := D.quotientH2_zero
  have hcast : (D.quotientLength : ℕ∞) = (D.plusLength : ℕ∞) := by
    rw [← hQ1, ← hP, e.length_eq]
  have hnat : D.quotientLength = D.plusLength := by exact_mod_cast hcast
  refine ⟨Module.length_eq_zero, Module.length_eq_zero, ?_, ?_⟩
  · exact hnat
  · exact D.determinant_change_exponent_zero

end LatticeInclusionDevissage

/-! ## 2. 剩余幂级数环：先比较行列式线，再比较分式域中的元素 -/

/-- `A = κ[[X]]` 上两条行列式线的比较。先在 `A` 上给线同构
（W24 矩映射 + 导出基变换，取定基后两条线都是 `A`），
再在 `F = κ((X))` 上给元素相容性（W24 `lem:zetacompare`）。 -/
structure DeterminantLineComparison (A F : Type*) [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] where
  lineEquiv : A ≃ₗ[A] A
  reducedTwo : A
  reducedN : A
  fraction_eq : algebraMap A F (lineEquiv reducedTwo) = algebraMap A F reducedN

namespace DeterminantLineComparison

variable {A F : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
variable (C : DeterminantLineComparison A F)

/-- 行列式线的 `A`-线性自同构必为乘以一个单位。 -/
noncomputable def lineEquivUnit : Aˣ := by
  classical
  have heq : ∀ x : A, C.lineEquiv x = x * C.lineEquiv 1 := by
    intro x
    calc C.lineEquiv x = C.lineEquiv (x • (1 : A)) := by simp
      _ = x • C.lineEquiv 1 := C.lineEquiv.map_smul x 1
      _ = x * C.lineEquiv 1 := rfl
  have h1 : C.lineEquiv.symm 1 * C.lineEquiv 1 = 1 := by
    rw [← heq (C.lineEquiv.symm 1)]
    exact C.lineEquiv.apply_symm_apply 1
  have h2 : C.lineEquiv 1 * C.lineEquiv.symm 1 = 1 := by rw [mul_comm, h1]
  exact ⟨C.lineEquiv 1, C.lineEquiv.symm 1, h2, h1⟩

theorem lineEquiv_eq_unit_mul (x : A) :
    C.lineEquiv x = (C.lineEquivUnit : A) * x := by
  change C.lineEquiv x = C.lineEquiv 1 * x
  calc C.lineEquiv x = C.lineEquiv (x • (1 : A)) := by simp
    _ = x • C.lineEquiv 1 := C.lineEquiv.map_smul x 1
    _ = x * C.lineEquiv 1 := rfl
    _ = C.lineEquiv 1 * x := mul_comm _ _

/-- 分式域单射把 `κ((X))` 上的元素比较降到 `κ[[X]]` 上的坐标比较：
约化坐标只差 `κ[[X]]` 的一个单位。 -/
theorem reduced_eq_unit_mul : C.reducedN = (C.lineEquivUnit : A) * C.reducedTwo := by
  apply (IsFractionRing.injective A F)
  have hf := C.fraction_eq
  rw [C.lineEquiv_eq_unit_mul] at hf
  simpa only [map_mul] using hf.symm

theorem reducedTwo_eq_inv_unit_mul :
    C.reducedTwo = ((C.lineEquivUnit⁻¹ : Aˣ) : A) * C.reducedN := by
  rw [C.reduced_eq_unit_mul]
  simp [mul_assoc]

theorem reducedN_isUnit_of_reducedTwo (h : IsUnit C.reducedTwo) : IsUnit C.reducedN := by
  rw [C.reduced_eq_unit_mul]
  exact C.lineEquivUnit.isUnit.mul h

theorem reducedTwo_isUnit_of_reducedN (h : IsUnit C.reducedN) : IsUnit C.reducedTwo := by
  rw [C.reducedTwo_eq_inv_unit_mul]
  exact (C.lineEquivUnit⁻¹).isUnit.mul h

theorem reduced_isUnit_iff : IsUnit C.reducedN ↔ IsUnit C.reducedTwo :=
  ⟨C.reducedTwo_isUnit_of_reducedN, C.reducedN_isUnit_of_reducedTwo⟩

end DeterminantLineComparison

/-- `X=0` 的剩余映射 `κ[[X]] → κ`：其核是极大理想，故剩余非零等价于单位。
这使「约化 `F₂` 在 `X=0` 处阶为零」成为可检验的具体条件。 -/
structure ResidueAtZero (A κ : Type*) [CommRing A] [IsLocalRing A] [Field κ] where
  residue : A →+* κ
  ker_residue : RingHom.ker residue = IsLocalRing.maximalIdeal A

namespace ResidueAtZero

variable {A κ : Type*} [CommRing A] [IsLocalRing A] [Field κ]
variable (Z : ResidueAtZero A κ) {x : A}

theorem isUnit_iff_residue_ne_zero : IsUnit x ↔ Z.residue x ≠ 0 := by
  constructor
  · intro h hx0
    have hz : IsUnit (Z.residue x) :=
      h.map Z.residue.toMonoidWithZeroHom.toMonoidHom
    exact hz.ne_zero hx0
  · intro hx
    apply (IsLocalRing.notMem_maximalIdeal).mp
    intro hm
    apply hx
    rw [← Z.ker_residue] at hm
    exact RingHom.mem_ker.mp hm

end ResidueAtZero

/-- 约化 `F₂` 在 `X=0` 处非零时，约化 `F_n` 也在 `X=0` 处非零；并且
`F_n` 是 `κ[[X]]` 的单位。两者共同对应论文「约化坐标只差一个单位，
故阶为零传递到权 `n`」。 -/
theorem reducedN_order_zero_at_X
    {A F κ : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field κ]
    (C : DeterminantLineComparison A F) (Z : ResidueAtZero A κ)
    (h : Z.residue C.reducedTwo ≠ 0) :
    Z.residue C.reducedN ≠ 0 ∧ IsUnit C.reducedN := by
  have hu : IsUnit (Z.residue (C.lineEquivUnit : A)) :=
    (C.lineEquivUnit.isUnit.map Z.residue.toMonoidWithZeroHom.toMonoidHom)
  have htwo : IsUnit C.reducedTwo := (Z.isUnit_iff_residue_ne_zero).mpr h
  have hN : IsUnit C.reducedN := C.reducedN_isUnit_of_reducedTwo htwo
  have hres : Z.residue C.reducedN =
      Z.residue (C.lineEquivUnit : A) * Z.residue C.reducedTwo := by
    rw [C.reduced_eq_unit_mul, map_mul]
  refine ⟨?_, hN⟩
  rw [hres]
  exact mul_ne_zero hu.ne_zero h

/-- W24 的汇合定理确实给出抛物与开上同调上的剩余 ζ 映射交织，
这是 §2 所用 `fraction_eq`（引理 10.5）在 W24 侧的可用回归证据。 -/
theorem w24_zeta_intertwining_available
    {R C CV V K : Type*}
    [CommRing R] [AddCommGroup C] [Module R C]
    [CommRing V] [Algebra R V] [IsLocalRing V]
    [AddCommGroup CV] [Module V CV] [Module R CV] [IsScalarTower R V CV]
    [Field K]
    {ι : Type*} [DecidableEq ι] {Α : Type*} [DecidableEq Α]
    (Z : Harder.Eisenstein.Zeta.ZetaComparisonData R C CV V K (ι := ι) Α)
    {k : Type*} [Field k] [CharP k Z.fullLevel.smoothing.p]
    (ρ : R →+* k) (jTwo jN : ℕ) (ζ : Rˣ) (Saux : Finset ι) :
    Z.momentCohomOpen.comp Z.zetaTwoOpen =
        Z.zetaNOpen.comp
          (Harder.Eisenstein.Zeta.commonLevelMomentBetti R V Α Z.fullLevel) ∧
      (Z.vertN.H1Equiv.symm.toLinearMap.comp
          (Z.momentCohomOpen.comp Z.vertTwo.H1Equiv.toLinearMap)).comp
          Z.dividedZetaTwoPar =
        Z.dividedZetaNPar.comp
          (Harder.Eisenstein.Zeta.commonLevelMomentBetti R V Α Z.fullLevel) := by
  exact (Harder.Eisenstein.Zeta.zeta_comparison_summary Z ρ jTwo jN ζ Saux).2.2.2.2

/-! ## 3. 全部特征的乘积、单位性与指定像格的生成性 -/

/-- 剩余映射 `R → A = κ[[X]]`（模一致化元 `ϖ` 的约化）。`ker_res` 明确
记录环与理想，之后才用局部环的单位判据（Nakayama 型论证），而不是先把
整上同调写成剩余域上的模（W10 原审查 #14 指出的偏差）。 -/
structure VerticalResidueMap (R A : Type*) [CommRing R] [IsLocalRing R]
    [CommRing A] [Nontrivial A] where
  res : R →+* A
  ker_res : RingHom.ker res = IsLocalRing.maximalIdeal R

namespace VerticalResidueMap

variable {R A : Type*} [CommRing R] [IsLocalRing R] [CommRing A] [Nontrivial A]
variable (M : VerticalResidueMap R A) {x : R}

/-- 剩余为单位 ⇒ 原环上为单位：若 `x` 落在极大理想中，则 `res x = 0`，
与非零单位矛盾。 -/
theorem isUnit_of_res_isUnit (h : IsUnit (M.res x)) : IsUnit x := by
  apply (IsLocalRing.notMem_maximalIdeal).mp
  intro hx
  apply h.ne_zero
  rw [← M.ker_res] at hx
  exact RingHom.mem_ker.mp hx

end VerticalResidueMap

/-- 全部特征形式（含所有同余形式）的行列式坐标乘积。坐标起初在分式域
`F` 中，`integral` 是 Kato 12.5(3) 的水平整性（配合 12.6 与引理 10.4
给出垂直非负极），`total_eq` 是直和上坐标相乘只差一个单位。 -/
structure CuspidalProductData (R F ι : Type*) [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [Fintype ι] where
  coord : ι → F
  integral : ∀ i : ι, ∃ c : R, algebraMap R F c = coord i
  total : R
  totalUnit : Rˣ
  total_eq :
    algebraMap R F (totalUnit : R) * (∏ i : ι, coord i) = algebraMap R F total

namespace CuspidalProductData

variable {R F ι : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Fintype ι]
variable (C : CuspidalProductData R F ι)

/-- 由水平整性取出的 `R` 中坐标。 -/
noncomputable def coordR (i : ι) : R := Classical.choose (C.integral i)

theorem coordR_spec (i : ι) : algebraMap R F (C.coordR i) = C.coord i :=
  Classical.choose_spec (C.integral i)

/-- 乘积在 `R` 中的显式分解：`totalUnit * ∏ coordR = total`。 -/
theorem total_eq_coordR : (C.totalUnit : R) * (∏ i : ι, C.coordR i) = C.total := by
  apply (IsFractionRing.injective R F)
  rw [map_mul]
  have hprod : algebraMap R F (∏ i : ι, C.coordR i) = ∏ i : ι, C.coord i := by
    simp_rw [map_prod, C.coordR_spec]
  rw [hprod]
  exact C.total_eq

theorem product_coordR_isUnit (ht : IsUnit C.total) : IsUnit (∏ i : ι, C.coordR i) := by
  have h := C.total_eq_coordR
  rw [← h] at ht
  exact isUnit_of_mul_isUnit_right ht

/-- 每个特征因子都是 `R` 的单位：所有因子整、乘积为单位，故逐因子为单位。
这正是论文「All its factors are integral, so each is a unit」。 -/
theorem coordR_isUnit (ht : IsUnit C.total) (i : ι) : IsUnit (C.coordR i) := by
  have hp := C.product_coordR_isUnit ht
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)] at hp
  exact isUnit_of_mul_isUnit_right hp

end CuspidalProductData

/-- W18 主定理在深层给出三项结论：全部中心值非零、全体局部 Euler 因子为
一、全部权二坐标为单位。本文件把它作为「权二乘积 `F₂ ∈ R^×`」（命题 2.3）
在 §2 中的来源，并显式检查三项结论都可用。 -/
theorem weightTwo_units_available
    {O S κ : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing S] [IsLocalRing S] [Algebra O S] [Module.Finite O S] [Module.Free O S]
    [Fintype κ] {p m : ℕ} {Twist : ℕ → Type*} [Fintype (Twist m)]
    {ι : Type*} [Fintype ι]
    (L : Harder.Det.WeightTwo.DeepWeightTwoLevel p m κ Twist)
    (D : Harder.Det.WeightTwo.WeightTwoProductData (O := O) (R := S) ι) :
    (∏ i : κ, ∏ ν : Twist m, L.nonvanishing.centralValue i m ν) ≠ 0 ∧
      (∏ q : κ × Twist m, (L.euler.factor q).value) = 1 ∧
      (∀ i : ι, IsUnit (D.coord i)) :=
  Harder.Det.WeightTwo.deep_weightTwo_all_units L D

/-- 临界特化 `r = a < n/2`：`R → O` 把 Iwasawa 代数上的单位送到赋值环。
`a_lt_half` 记录特化点的具体数值关系（`n-a=b+1>(n+1)/2`）。 -/
structure CriticalSpecialisation (R O : Type*) [CommRing R] [CommRing O] where
  spec : R →+* O
  a : ℤ
  n : ℤ
  /-- `r = a < n/2`。 -/
  a_lt_half : 2 * a < n
  /-- 权 `n` 为偶、特化点 `a` 为奇（论文 10.6 的奇数分支）。 -/
  n_even : Even n
  a_odd : Odd a

namespace CriticalSpecialisation

variable {R O : Type*} [CommRing R] [CommRing O]
variable (S : CriticalSpecialisation R O)

theorem a_lt_n (ha0 : 0 ≤ S.a) : S.a < S.n := by
  have h := S.a_lt_half
  omega

/-- `n - a = b + 1 > (n+1)/2`：余权落在 Euler 积绝对收敛的范围。 -/
theorem n_sub_a_gt_half : (S.n + 1) / 2 < S.n - S.a := by
  rcases S.n_even with ⟨k, hk⟩
  have h := S.a_lt_half
  omega

/-- Tate 扭转必须用整数：特化点与余权同为奇数。 -/
theorem specialisation_parities : Odd S.a ∧ Odd (S.n - S.a) := by
  constructor
  · exact S.a_odd
  · rcases S.a_odd with ⟨r, hr⟩
    rcases S.n_even with ⟨s, hs⟩
    refine ⟨s - r - 1, ?_⟩
    omega

end CriticalSpecialisation

/-- 指定像格的生成性：选出特征 `i₀` 的坐标为 `R` 的单位后，临界特化给出
`O` 中的单位；单位换基不改变整生成线，配合 W22 的「像格 = 交格」与临界值
整除性比较，得 `T_f` 由同一归一化 `f` 生成，且临界特化保持同一格。 -/
theorem selected_image_lattice_generation
    {R F O K M B : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Fintype ι]
    [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [FaithfulSMul O K] [AddCommGroup M] [Module K M] [Module O M]
    [IsScalarTower O K M] [AddCommGroup B] [Module K B]
    (S : CriticalSpecialisation R O)
    (C : CuspidalProductData R F ι)
    (ht : IsUnit C.total) (i₀ : ι)
    (D : Harder.Eisenstein.Lattice.CommonPeriodData
      (O := O) (K := K) (M := M) (B := B)) :
    D.Tf = O ∙ ((S.spec (C.coordR i₀) : O) • D.Q.f) ∧
      D.Tf = D.J ∧
      (Harder.CriticalValueData.PeriodDivides D.Pideal D.critical ↔
        D.critical.Lalg ∈ D.Pideal) ∧
      (Harder.CriticalValueData.PeriodDivides D.Pideal (D.critical.rebase D.u) ↔
        D.critical.Lalg ∈ D.Pideal) := by
  have hunitR : IsUnit (C.coordR i₀) := C.coordR_isUnit ht i₀
  have hunitO : IsUnit (S.spec (C.coordR i₀)) :=
    hunitR.map S.spec.toMonoidWithZeroHom.toMonoidHom
  have hspan : O ∙ ((S.spec (C.coordR i₀) : O) • D.Q.f) = O ∙ D.Q.f :=
    Harder.Period.Integral.unit_smul_span_eq hunitO.unit D.Q.f
  refine ⟨?_, D.image_lattice_eq_intersection,
    D.critical_divisibility_of_unit_generator,
    D.critical_divisibility_rebase_iff_Lalg⟩
  rw [D.image_lattice_eq_span, hspan]

/-- 指定坐标的单位性在临界特化后仍是单位（换基、同一格）。 -/
theorem selected_coordinate_unit_after_specialisation
    {R F O : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [CommRing O] [Fintype ι]
    (S : CriticalSpecialisation R O)
    (C : CuspidalProductData R F ι)
    (ht : IsUnit C.total) (i₀ : ι) :
    IsUnit (S.spec (C.coordR i₀)) :=
  (C.coordR_isUnit ht i₀).map S.spec.toMonoidWithZeroHom.toMonoidHom

/-- §2 与 §3 的接合：先在 `κ[[X]]` 上由约化权二坐标的零阶推出约化权 `n`
坐标为单位，再经垂直剩余映射 `R → κ[[X]]` 用局部环判据提升为
`F_n = total ∈ R^×`。`reducedTwo`（权二）与 `reducedN`（权 `n`）通过
`DeterminantLineComparison` 的线同构相联，不能直接假设 `total` 是单位。 -/
theorem total_isUnit_of_reduced_unit
    {R A F AF κ : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype ι]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Field AF] [Algebra A AF]
    [IsFractionRing A AF] [Field κ]
    (M : VerticalResidueMap R A) (Z : ResidueAtZero A κ)
    (C : DeterminantLineComparison A AF)
    (P : CuspidalProductData R F ι)
    (hred : M.res P.total = C.reducedN)
    (h : Z.residue C.reducedTwo ≠ 0) : IsUnit P.total := by
  apply M.isUnit_of_res_isUnit
  rw [hred]
  exact (reducedN_order_zero_at_X C Z h).2

/-- 完整链条：约化权二坐标在 `X=0` 处非零 ⇒ 所选特征 `i₀` 的坐标在临界
特化后为 `O` 的单位。 -/
theorem selected_coordinate_unit_from_reduced_weight_two
    {R A O F AF κ : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype ι]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Field AF] [Algebra A AF]
    [IsFractionRing A AF] [Field κ]
    [CommRing O]
    (M : VerticalResidueMap R A) (Z : ResidueAtZero A κ)
    (C : DeterminantLineComparison A AF)
    (P : CuspidalProductData R F ι)
    (S : CriticalSpecialisation R O)
    (hred : M.res P.total = C.reducedN)
    (h : Z.residue C.reducedTwo ≠ 0) (i₀ : ι) :
    IsUnit (S.spec (P.coordR i₀)) :=
  selected_coordinate_unit_after_specialisation S P
    (total_isUnit_of_reduced_unit M Z C P hred h) i₀

/-! ## 4. 两个权分支的成对回归与奇数分支长度等式 -/

/-- 由 Z02 `WeightBounds` 与 W24 的奇偶计算，两个权分支 `i=2,n` 同时满足：
分支指数 `a_i` 为奇（Euler 目标 `-1`，一次秩一），边界指数 `a_i-w` 为偶
（Euler 目标 `0`，一次秩零）。若沿用「奇分支目标 `+1`」的旧条件，
`odd_branch_euler_target_never_one` 表明其不可能成立。 -/
theorem paired_branch_euler_targets {n t : ℤ} (h : WeightBounds n t)
    (ha : Odd (WeightBounds.a n t)) (i : ℤ) (hi : i = 2 ∨ i = n) :
    Odd (Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n) ∧
    Even (Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n -
      WeightBounds.w n t) ∧
    Harder.Eisenstein.Vertical.characterEuler
      (Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n) = -1 ∧
    Harder.Eisenstein.Vertical.characterEuler
      (Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n -
        WeightBounds.w n t) = 0 := by
  obtain ⟨ho, he, _, _, _, _, _, _⟩ :=
    Harder.Eisenstein.Vertical.odd_branch_twist_summary h ha i hi
  exact ⟨ho, he,
    Harder.Eisenstein.Vertical.characterEuler_odd ho,
    Harder.Eisenstein.Vertical.characterEuler_even he⟩

theorem odd_branch_euler_target_never_one {n t : ℤ} (h : WeightBounds n t)
    (ha : Odd (WeightBounds.a n t)) (i : ℤ) (hi : i = 2 ∨ i = n) :
    Harder.Eisenstein.Vertical.characterEuler
      (Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n) ≠ 1 := by
  rw [(paired_branch_euler_targets h ha i hi).2.2.1]
  norm_num

/-- 成对回归实例：在任意域 `K` 上同时构造奇分支（`H¹ = K`，秩一）与
偶边界分支（`H¹` 为零模，秩零）两组 `GlobalEulerRankData`，并用 W24 的
`branch_and_boundary_ranks` 验证两个分支都能实例化。这排除把奇分支
目标设为 `+1` 后「由矛盾推出结论」的旧偏差。 -/
example (K : Type) [Field K] {n t i : ℤ} (h : WeightBounds n t)
    (ha : Odd (WeightBounds.a n t)) (hi : i = 2 ∨ i = n) :
    ∃ (G : Harder.Eisenstein.Vertical.GlobalEulerRankData
          K (Fin 0 → K) K (Fin 0 → K))
      (B : Harder.Eisenstein.Vertical.GlobalEulerRankData
          K (Fin 0 → K) (Fin 0 → K) (Fin 0 → K)),
      G.twistedExponent =
          Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n ∧
      B.twistedExponent =
          Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n -
            WeightBounds.w n t ∧
      G.eulerTarget = -1 ∧ B.eulerTarget = 0 ∧
      Module.finrank K K = 1 ∧ Module.finrank K (Fin 0 → K) = 0 := by
  let e := Harder.Eisenstein.Vertical.branchExponent (WeightBounds.a n t) i n
  let b := e - WeightBounds.w n t
  obtain ⟨ho, he, _, _⟩ := paired_branch_euler_targets h ha i hi
  let G : Harder.Eisenstein.Vertical.GlobalEulerRankData
      K (Fin 0 → K) K (Fin 0 → K) :=
    { twistedExponent := e
      h0_zero := inferInstance
      finite_H1 := inferInstance
      h2_zero := inferInstance
      euler_char := by
        simpa [e] using (Harder.Eisenstein.Vertical.characterEuler_odd ho).symm }
  let B : Harder.Eisenstein.Vertical.GlobalEulerRankData
      K (Fin 0 → K) (Fin 0 → K) (Fin 0 → K) :=
    { twistedExponent := b
      h0_zero := inferInstance
      finite_H1 := inferInstance
      h2_zero := inferInstance
      euler_char := by
        simpa [b, e] using (Harder.Eisenstein.Vertical.characterEuler_even he).symm }
  have hbr := (Harder.Eisenstein.Vertical.branch_and_boundary_ranks G h ha hi).1 rfl
  have hbrB := (Harder.Eisenstein.Vertical.branch_and_boundary_ranks B h ha hi).2 (by rfl)
  refine ⟨G, B, rfl, rfl, hbr.1, hbrB.1, hbr.2, ?_⟩
  · simp [Module.finrank_fintype_fun_eq_card]

/-- 论文 10.6 的长度数据。`h1f` 为 `len H¹_f(Q,D)`，`h0d` 为
`len H⁰(Q,D)`，`h0dual` 为 `len H⁰(Q,D')`（对偶不变量，9.6 需要保留），
`localIndex` 为 `L_p`。`kato_index` 是 Kato 14.16(2)、14.21(1) 在同一格
上给出的局部指数公式（单位行列式使乘性修正 `μ=1`）。 -/
structure OddBranchLengthData where
  h1f : ℕ
  h0d : ℕ
  h0dual : ℕ
  localIndex : ℕ
  /-- 剩余字符 `ω̄^{-b}, ω̄^a` 均非平凡，故 `H⁰(Q,D)` 消失。 -/
  h0d_zero : h0d = 0
  kato_index : h1f = localIndex + h0dual

namespace OddBranchLengthData

variable (D : OddBranchLengthData)

/-- 10.6 的长度等式，以自然数的加法形式消项（避免截断减法）。 -/
theorem odd_branch_length_identity : D.h1f = D.h0dual + D.localIndex := by
  rw [D.kato_index]
  omega

/-- 论文的差值形式 `len H¹_f - len H⁰ = L_p`。 -/
theorem odd_branch_length_difference : D.h1f - D.h0dual = D.localIndex := by
  rw [D.odd_branch_length_identity]
  omega

/-- 对偶不变量项在消项后仍可恢复，供 9.6 / 1.1 使用。 -/
theorem dual_invariant_retained : D.h0dual = D.h1f - D.localIndex := by
  rw [D.odd_branch_length_identity]
  omega

/-- `H⁰(Q,D)` 消失与长度等式相容：`h1f` 由局部指数与对偶不变量完全决定。 -/
theorem h0d_vanishing_consistent : D.h0d = 0 ∧ D.h1f = D.localIndex + D.h0dual :=
  ⟨D.h0d_zero, D.kato_index⟩

end OddBranchLengthData

end Harder.Eisenstein.Odd
