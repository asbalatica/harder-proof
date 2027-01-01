import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

import Harder.Core.Weights

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.checkUnivs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open scoped BigOperators

/-!
# W10 短扩张和剩余有限 Selmer 类的双向比较

对应 `Harder-Lean-Plan.md` 任务 W10（§02 算术、§9，前置 Z06，直接下游 W20）与论文 §9：

1. 在同一精度 `r` 下比较有限条件的原像 `ϖ^{-r}L/L` 与短扩张 `L/ϖ^r L`，
   由 `v ↦ ϖ^r v` 与 `v ↦ v/ϖ^r` 给出互逆的 `R`-线性同构。
2. 固定滤过两端 `[0,w]`，提升分次 Frobenius 的非对角项（严格提升滤过），
   在饱和滤过与 `ϖ` 无扭格上构造除以 `ϖ` 的线性逆映射。
3. 在全局与局部不变量消失（以系数长正合列的 `δ = 0` 与两端正合性为显式输入）
   下用系数长正合列识别有限 Selmer 群，并从正长度抽出非零剩余短类；
   `p` 外惯性平凡使非分歧条件由有限条件拉回。

晶体比较、Hom 扭转与全局/局部上同调输入按计划 §5 作为显式结构数据与假设给出；
格同构、除法逆向、长正合列识别与非零类抽取均为具体证明。
-/

namespace Harder.Selmer.Torsion

/-! ## 1. 同一精度下有限条件的原像与短扩张 -/

section Preimage

variable {R K V : Type*} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [FaithfulSMul R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- 由 `K` 中标量 `c` 给出的 `R`-线性缩放。 -/
def scaleK (c : K) : V →ₗ[R] V where
  toFun := fun x => c • x
  map_add' := by intro x y; exact smul_add c x y
  map_smul' := by
    intro r x
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul K r x,
        ← IsScalarTower.algebraMap_smul K r (c • x)]
    rw [smul_smul, smul_smul, mul_comm]

lemma scaleK_apply (c : K) (x : V) : scaleK (R := R) c x = c • x := rfl

lemma scaleK_mul (c d : K) :
    scaleK (R := R) (V := V) (c * d) = (scaleK (R := R) (V := V) c).comp (scaleK (R := R) (V := V) d) := by
  ext x
  simp [scaleK, smul_smul]

/-- 均匀化元在 `K` 中的像非零。 -/
lemma uniformizerK_ne_zero (ϖ : R) (hϖ : ϖ ≠ 0) : algebraMap R K ϖ ≠ 0 :=
  by simpa using (FaithfulSMul.algebraMap_injective R K).ne hϖ

/-- 精度 `r` 的有限条件原像：`ϖ^r • x ∈ L`，即有理短扩张格 `ϖ^{-r}L`。 -/
def preimageAt (ϖ : R) (hϖ : ϖ ≠ 0) (L : Submodule R V) (r : ℕ) : Submodule R V :=
  L.comap (scaleK (R := R) (V := V) ((algebraMap R K ϖ) ^ r))

/-- 精度 `r` 的短扩张格：`ϖ^{-r}L`。 -/
def downLattice (ϖ : R) (hϖ : ϖ ≠ 0) (L : Submodule R V) (r : ℕ) : Submodule R V :=
  L.map (scaleK (R := R) (V := V) ((algebraMap R K ϖ) ^ r)⁻¹)

/-- 有限条件原像恰为除以 `ϖ^r` 后的短扩张格。 -/
theorem preimageAt_eq_downLattice (ϖ : R) (hϖ : ϖ ≠ 0) (L : Submodule R V) (r : ℕ) :
    preimageAt (K := K) ϖ hϖ L r = downLattice (K := K) ϖ hϖ L r := by
  have hK : (algebraMap R K ϖ) ^ r ≠ 0 :=
    pow_ne_zero r (uniformizerK_ne_zero (R := R) (K := K) ϖ hϖ)
  ext x
  constructor
  · intro hx
    refine ⟨((algebraMap R K ϖ) ^ r) • x, hx, ?_⟩
    rw [scaleK_apply, smul_smul, inv_mul_cancel₀ hK, one_smul]
  · rintro ⟨y, hy, rfl⟩
    change ((algebraMap R K ϖ) ^ r) • (((algebraMap R K ϖ) ^ r)⁻¹ • y) ∈ L
    rw [smul_smul, mul_inv_cancel₀ hK, one_smul]
    exact hy

/-- 精度 `r` 的短扩张商 `L / ϖ^r L`（在 `L` 的载体上取商）。 -/
abbrev shortQuot (ϖ : R) (L : Submodule R V) (r : ℕ) :=
  L ⧸ (((Ideal.span {ϖ ^ r} : Ideal R) • L).comap L.subtype)

/-- 同精度原像模 `L` 到短扩张 `L / ϖ^r L` 的映射 `v ↦ ϖ^r v`。 -/
noncomputable def preimageToShortQuot (ϖ : R) (hϖ : ϖ ≠ 0) (L : Submodule R V) (r : ℕ) :
    (preimageAt (K := K) ϖ hϖ L r ⧸
      L.comap ((preimageAt (K := K) ϖ hϖ L r).subtype)) →ₗ[R] shortQuot ϖ L r :=
  Submodule.liftQ (L.comap ((preimageAt (K := K) ϖ hϖ L r).subtype))
    ((Submodule.mkQ (((Ideal.span {ϖ ^ r} : Ideal R) • L).comap L.subtype)).comp
      (((scaleK (R := R) (V := V) ((algebraMap R K ϖ) ^ r)).comp
          ((preimageAt (K := K) ϖ hϖ L r).subtype)).codRestrict L (by
        intro x
        exact x.2))) (by
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).2
    change ((algebraMap R K ϖ) ^ r) • (x : V) ∈ (Ideal.span {ϖ ^ r} : Ideal R) • L
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨x, hx, ?_⟩
    simpa [map_pow] using (IsScalarTower.algebraMap_smul K (ϖ ^ r) (x : V)).symm)

/-- 反向除法映射 `L / ϖ^r L → ϖ^{-r}L / L`，即 `v ↦ v/ϖ^r`。 -/
noncomputable def shortQuotToPreimage (ϖ : R) (hϖ : ϖ ≠ 0) (L : Submodule R V) (r : ℕ) :
    shortQuot ϖ L r →ₗ[R]
      (preimageAt (K := K) ϖ hϖ L r ⧸
        L.comap ((preimageAt (K := K) ϖ hϖ L r).subtype)) :=
  Submodule.liftQ (((Ideal.span {ϖ ^ r} : Ideal R) • L).comap L.subtype)
    ((Submodule.mkQ (L.comap ((preimageAt (K := K) ϖ hϖ L r).subtype))).comp
      (((scaleK (R := R) (V := V) (((algebraMap R K ϖ) ^ r)⁻¹)).comp
          L.subtype).codRestrict (preimageAt (K := K) ϖ hϖ L r) (by
          intro x
          change ((algebraMap R K ϖ) ^ r) •
            (((algebraMap R K ϖ) ^ r)⁻¹ • (x : V)) ∈ L
          rw [smul_smul, mul_inv_cancel₀
            (pow_ne_zero r (uniformizerK_ne_zero (R := R) (K := K) ϖ hϖ)), one_smul]
          exact x.2))) (by
    intro x hx
    have hK : (algebraMap R K ϖ) ^ r ≠ 0 :=
      pow_ne_zero r (uniformizerK_ne_zero (R := R) (K := K) ϖ hϖ)
    have hx' : (x : V) ∈ (Ideal.span {ϖ ^ r} : Ideal R) • L := hx
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx'
    rcases hx' with ⟨y, hy, hy_eq⟩
    have hy_eq' : (ϖ ^ r) • (y : V) = (x : V) := hy_eq
    apply (Submodule.Quotient.mk_eq_zero _).2
    change ((algebraMap R K ϖ) ^ r)⁻¹ • (x : V) ∈ L
    rw [← hy_eq']
    have hdiv : ((algebraMap R K ϖ) ^ r)⁻¹ • ((ϖ ^ r) • (y : V)) = (y : V) := by
      rw [← IsScalarTower.algebraMap_smul K (ϖ ^ r) (y : V), map_pow,
        smul_smul, inv_mul_cancel₀ hK, one_smul]
    rwa [hdiv])

/-- 双向比较：有限条件原像模 `L` 与短扩张 `L / ϖ^r L` 由 `v ↦ ϖ^r v`、
    `v ↦ v/ϖ^r` 互为 `R`-线性同构。 -/
noncomputable def preimageShortEquiv (ϖ : R) (hϖ : ϖ ≠ 0) (L : Submodule R V) (r : ℕ) :
    (preimageAt (K := K) ϖ hϖ L r ⧸
      L.comap ((preimageAt (K := K) ϖ hϖ L r).subtype)) ≃ₗ[R] shortQuot ϖ L r := by
  have hK : (algebraMap R K ϖ) ^ r ≠ 0 :=
    pow_ne_zero r (uniformizerK_ne_zero (R := R) (K := K) ϖ hϖ)
  refine LinearEquiv.ofLinearMap (preimageToShortQuot ϖ hϖ L r)
    (shortQuotToPreimage ϖ hϖ L r) ?_ ?_
  · apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on (((Ideal.span {ϖ ^ r} : Ideal R) • L).comap L.subtype) q ?_
    intro x
    apply (Submodule.Quotient.eq _).2
    change ((algebraMap R K ϖ) ^ r) •
      (((algebraMap R K ϖ) ^ r)⁻¹ • (x : V)) - (x : V) ∈
        ((Ideal.span {ϖ ^ r} : Ideal R) • L)
    rw [smul_smul, mul_inv_cancel₀ hK, one_smul, sub_self]
    exact ((Ideal.span {ϖ ^ r} : Ideal R) • L).zero_mem
  · apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on (L.comap ((preimageAt (K := K) ϖ hϖ L r).subtype)) q ?_
    intro x
    apply (Submodule.Quotient.eq _).2
    change ((algebraMap R K ϖ) ^ r)⁻¹ •
      (((algebraMap R K ϖ) ^ r) • (x : V)) - (x : V) ∈ L
    rw [smul_smul, inv_mul_cancel₀ hK, one_smul, sub_self]
    exact L.zero_mem

end Preimage

/-! ## 2. 固定两端、分次 Frobenius 非对角项与除法逆向 -/

section OffDiagonal

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- 权落在 `[0,w]` 的整饱和滤过格；`F 0 = ⊤`、`F (w+1) = ⊥` 固定两端。
    `F_sat` 表示各级滤过在原格中饱和，保证除以 `ϖ` 后仍保持滤过。 -/
structure FilteredLattice (ϖ : R) (w : ℕ) where
  L : Submodule R V
  F : ℕ → Submodule R L
  F_zero : F 0 = ⊤
  F_succ : ∀ i, F (i + 1) ≤ F i
  F_last : F (w + 1) = ⊥
  F_sat : ∀ i (x : L), ϖ • x ∈ F i → x ∈ F i

namespace FilteredLattice

variable {ϖ : R} {w : ℕ} (S : FilteredLattice (R := R) (V := V) ϖ w)

/-- 权 `i` 的分次商 `F^i / F^{i+1}`。 -/
def graded (i : ℕ) : Type _ :=
  S.F i ⧸ (S.F (i + 1)).comap (S.F i).subtype

/-- 非对角（严格提升滤过次数）的短提升映射：两端固定，分次对角项为零。 -/
structure ShortOffDiag where
  N : S.L →ₗ[R] S.L
  N_raises : ∀ i ≤ w, ∀ x ∈ S.F i, N x ∈ S.F (i + 1)

/-- 两端固定的 Frobenius 非对角提升数据：`gr^0`、`gr^w` 的端点数据，
    以及可被 `ϖ` 整除的非对角短提升。 -/
structure EndpointFrozenLift where
  offDiag : ShortOffDiag S
  lower : S.graded 0
  upper : S.graded w
  offDiag_divisible : ∀ x : S.L, ∃ y : S.L, ϖ • y = offDiag.N x

/-- `ϖ` 在 `L` 上无扭时，任一可被 `ϖ` 整除的元素有唯一的商。 -/
noncomputable def divUniformizer (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (x : S.L) (hx : ∃ y : S.L, ϖ • y = x) : S.L :=
  Classical.choose hx

lemma divUniformizer_spec (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (x : S.L) (hx : ∃ y : S.L, ϖ • y = x) :
    ϖ • divUniformizer S htf x hx = x :=
  Classical.choose_spec hx

lemma divUniformizer_unique (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (x y z : S.L) (hy : ϖ • y = x) (hz : ϖ • z = x) : y = z := by
  apply sub_eq_zero.mp
  apply htf
  rw [smul_sub, hy, hz, sub_self]

/-- 对映入 `ϖ • L` 的线性映射逐点除以 `ϖ`，得到线性映射。 -/
noncomputable def divideLinear (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (N : S.L →ₗ[R] S.L) (hN : ∀ x : S.L, ∃ y : S.L, ϖ • y = N x) : S.L →ₗ[R] S.L where
  toFun := fun x => divUniformizer S htf (N x) (hN x)
  map_add' := by
    intro x y
    apply divUniformizer_unique S htf
    · exact divUniformizer_spec S htf (N (x + y)) (hN (x + y))
    · rw [smul_add, divUniformizer_spec S htf (N x) (hN x),
        divUniformizer_spec S htf (N y) (hN y), ← map_add]
  map_smul' := by
    intro c x
    apply divUniformizer_unique S htf
    · exact divUniformizer_spec S htf (N (c • x)) (hN (c • x))
    · rw [RingHom.id_apply, smul_comm ϖ c, divUniformizer_spec S htf (N x) (hN x), ← map_smul]

lemma mul_divideLinear (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (N : S.L →ₗ[R] S.L) (hN : ∀ x : S.L, ∃ y : S.L, ϖ • y = N x) :
    (ϖ • divideLinear S htf N hN) = N := by
  ext x
  change (ϖ • divUniformizer S htf (N x) (hN x) : V) = (N x : V)
  exact congrArg Subtype.val (divUniformizer_spec S htf (N x) (hN x))

lemma divideLinear_mul (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (N : S.L →ₗ[R] S.L) (hN : ∀ x : S.L, ∃ y : S.L, ϖ • y = (ϖ • N) x) :
    divideLinear S htf (ϖ • N) hN = N := by
  ext x
  apply congrArg Subtype.val
  apply divUniformizer_unique S htf
  · exact divUniformizer_spec S htf ((ϖ • N) x) (hN x)
  · simp

/-- 除以 `ϖ` 保持非对角短提升性质（由各级滤过饱和保证）。 -/
noncomputable def ShortOffDiag.divide (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (A : ShortOffDiag S)
    (hA : ∀ x : S.L, ∃ y : S.L, ϖ • y = A.N x) : ShortOffDiag S where
  N := divideLinear S htf A.N hA
  N_raises := by
    intro i hi x hx
    apply S.F_sat (i + 1) (divideLinear S htf A.N hA x)
    change ϖ • divUniformizer S htf (A.N x) (hA x) ∈ S.F (i + 1)
    rw [divUniformizer_spec S htf (A.N x) (hA x)]
    exact A.N_raises i hi x hx

/-- 两端固定、非对角项可除时，除以 `ϖ` 与非对角短提升的乘 `ϖ` 互为逆。 -/
theorem endpoint_frozen_division_inverse (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (E : EndpointFrozenLift S) :
    ϖ • (ShortOffDiag.divide S htf E.offDiag E.offDiag_divisible).N = E.offDiag.N :=
  mul_divideLinear S htf E.offDiag.N E.offDiag_divisible

/-- 下端 `gr⁰` 端点被非对角提升杀掉：取 `E.lower` 的一个商代表 `x`，
    由 `N_raises 0` 得 `N x ∈ F¹`，即端点类在分次商中为零。 -/
theorem endpoint_frozen_lower (E : EndpointFrozenLift S) :
    ∃ x : S.F 0, Submodule.Quotient.mk x = E.lower ∧
      E.offDiag.N (x : S.L) ∈ S.F 1 := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective
    ((S.F 1).comap (S.F 0).subtype) E.lower
  exact ⟨x, hx, E.offDiag.N_raises 0 (Nat.zero_le _) (x : S.L) x.property⟩

/-- 上端 `gr^w` 端点被非对角提升杀掉：`F^{w+1} = ⊥`，故端点类为零。 -/
theorem endpoint_frozen_upper (E : EndpointFrozenLift S) :
    ∃ x : S.F w, Submodule.Quotient.mk x = E.upper ∧
      E.offDiag.N (x : S.L) ∈ S.F (w + 1) := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective
    ((S.F (w + 1)).comap (S.F w).subtype) E.upper
  exact ⟨x, hx, E.offDiag.N_raises w (le_refl w) (x : S.L) x.property⟩

/-- 除以 `ϖ` 后的提升仍冻结两个端点，且乘回 `ϖ` 恢复原提升：
    把 `lower`、`upper`、`offDiag_divisible` 与除法互逆结论接在一起。 -/
theorem endpoint_frozen_division_complete (htf : ∀ x : S.L, ϖ • x = 0 → x = 0)
    (E : EndpointFrozenLift S) :
    (∃ x : S.F 0, Submodule.Quotient.mk x = E.lower ∧
      (ShortOffDiag.divide S htf E.offDiag E.offDiag_divisible).N (x : S.L) ∈ S.F 1) ∧
    (∃ x : S.F w, Submodule.Quotient.mk x = E.upper ∧
      (ShortOffDiag.divide S htf E.offDiag E.offDiag_divisible).N (x : S.L) ∈ S.F (w + 1)) ∧
    ϖ • (ShortOffDiag.divide S htf E.offDiag E.offDiag_divisible).N = E.offDiag.N := by
  let A := ShortOffDiag.divide S htf E.offDiag E.offDiag_divisible
  have hlow := endpoint_frozen_lower S E
  have hupp := endpoint_frozen_upper S E
  refine ⟨?_, ?_, endpoint_frozen_division_inverse S htf E⟩
  · rcases hlow with ⟨x, hx, _⟩
    exact ⟨x, hx, A.N_raises 0 (Nat.zero_le _) (x : S.L) x.property⟩
  · rcases hupp with ⟨x, hx, _⟩
    exact ⟨x, hx, A.N_raises w (le_refl w) (x : S.L) x.property⟩

end FilteredLattice

end OffDiagonal

/-! ## 3. 不变量消失下由正长度抽出非零剩余短类 -/

section ResidualClass

variable {k : Type*} [Field k]

/-- 系数短正合列 `0 → L --ϖ--> L → L/ϖ L → 0` 的低次上同调长正合列数据。
    `δ` 是 `H⁰(L/ϖ L) → H¹(L)` 的连接映射，`δ = 0` 编码全局与局部不变量消失；
    `boundary` 的核是有限平坦 Selmer 条件，`p` 外非分歧条件由 `unram_pullback` 拉回。 -/
structure CoefficientLongExact
    (H0 H0r H1 H1r H2 : Type*)
    [AddCommGroup H0] [AddCommGroup H0r] [AddCommGroup H1]
    [AddCommGroup H1r] [AddCommGroup H2]
    [Module k H0] [Module k H0r] [Module k H1] [Module k H1r] [Module k H2] where
  δ : H0r →ₗ[k] H1
  mul : H1 →ₗ[k] H1
  res : H1 →ₗ[k] H1r
  boundary : H1r →ₗ[k] H2
  localUnram : Submodule k H1r
  δ_zero : δ = 0
  exact_delta : LinearMap.ker mul = LinearMap.range δ
  exact_mul : LinearMap.range mul = LinearMap.ker res
  exact_res : LinearMap.range res = LinearMap.ker boundary
  /-- `p` 外惯性平凡，非分歧条件由有限条件拉回。 -/
  unram_pullback : LinearMap.ker boundary ≤ localUnram

namespace CoefficientLongExact

variable {H0 H0r H1 H1r H2 : Type*}
  [AddCommGroup H0] [AddCommGroup H0r] [AddCommGroup H1]
  [AddCommGroup H1r] [AddCommGroup H2]
  [Module k H0] [Module k H0r] [Module k H1] [Module k H1r] [Module k H2]
  (C : CoefficientLongExact (k := k) H0 H0r H1 H1r H2)

/-- 有限条件子空间（精度一的有限平坦 Selmer 群）。 -/
def finiteSelmer : Submodule k H1r := LinearMap.ker C.boundary

/-- `H⁰` 不变量消失（`δ = 0`）与 `ker mul = range δ` 推出 `ϖ` 在 `H¹` 上单射。 -/
lemma mul_injective : Function.Injective C.mul := by
  rw [← LinearMap.ker_eq_bot, C.exact_delta, C.δ_zero, LinearMap.range_zero]

/-- 有限条件满足 `p` 外非分歧条件。 -/
lemma finiteSelmer_le_unram : C.finiteSelmer ≤ C.localUnram := C.unram_pullback

/-- 不变量消失时 `H¹ / ϖH¹` 与有限 Selmer 群同构。 -/
noncomputable def quotientEquivFiniteSelmer : (H1 ⧸ LinearMap.range C.mul) ≃ₗ[k] C.finiteSelmer := by
  let f : H1 ⧸ LinearMap.range C.mul →ₗ[k] C.finiteSelmer :=
    Submodule.liftQ (LinearMap.range C.mul) (C.res.codRestrict C.finiteSelmer (by
      intro x
      change C.res x ∈ LinearMap.ker C.boundary
      rw [← C.exact_res]
      exact ⟨x, rfl⟩)) (by
      intro x hx
      rcases (LinearMap.mem_range.mp hx) with ⟨y, rfl⟩
      ext
      change C.res (C.mul y) = 0
      have hy : C.mul y ∈ LinearMap.ker C.res := by
        rw [← C.exact_mul]
        exact ⟨y, rfl⟩
      exact LinearMap.mem_ker.mp hy)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro q hq
    refine Submodule.Quotient.induction_on (LinearMap.range C.mul) q ?_
    intro x
    refine Submodule.Quotient.induction_on (LinearMap.range C.mul) hq ?_
    intro y hy'
    apply (Submodule.Quotient.eq _).2
    have hres : C.res (x - y) = 0 := by
      have hxy : C.res x = C.res y := by
        have := congrArg Subtype.val hy'
        simpa [f] using this
      rw [map_sub, hxy, sub_self]
    rw [C.exact_mul]
    exact LinearMap.mem_ker.mpr hres
  · intro y
    have hy : (y : H1r) ∈ LinearMap.ker C.boundary := y.2
    rw [← C.exact_res] at hy
    rcases hy with ⟨x, hx⟩
    refine ⟨Submodule.mkQ (LinearMap.range C.mul) x, ?_⟩
    ext
    change C.res x = (y : H1r)
    exact hx

/-- 正长度（有限维正维数）与不变量消失推出存在非零剩余短类。 -/
theorem exists_nonzero_residual_short_class [FiniteDimensional k C.finiteSelmer]
    (hpos : 0 < Module.finrank k C.finiteSelmer) :
    ∃ q : H1 ⧸ LinearMap.range C.mul, q ≠ 0 := by
  haveI : Nontrivial C.finiteSelmer := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨y, hy⟩ := exists_ne (0 : C.finiteSelmer)
  refine ⟨C.quotientEquivFiniteSelmer.symm y, ?_⟩
  intro h
  apply hy
  have := congrArg C.quotientEquivFiniteSelmer h
  simpa using this

end CoefficientLongExact

end ResidualClass

end Harder.Selmer.Torsion
