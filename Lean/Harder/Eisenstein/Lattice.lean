import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

import Harder.Core.Target
import Harder.Core.Weights
import Harder.Eisenstein.Moment
import Harder.Period.Integral
import Harder.Det.Specialise
import Harder.Deform.Short

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open scoped BigOperators

/-!
# W22 确定负号特征线、非裂格与共同周期

对应 `Harder-Lean-Plan.md` 任务 W22（10.2；前置 W09、W21，直接下游 W23、W25、Z36），
计划 §6「10.2 的方向」（306 行）、§6「周期桥须单独成包」（313 行）、
§7「10.2 的一维性」（331 行）、§11 分层表 10.2（1059 行），以及论文
`\label{lem:direction}`（8690–8760 行）与 WWE、HII、Kato 的整周期比较段。

1. **负号同时特征线。** 由 WWE 的两个同构 `H⁺ ≃ h`、`H⁻ ≃ Hom_{Λ_D}(h,Λ_D)`
   与在剩余权上的有限自由特化（`h/Ih ≃ κ`）出发，用对偶函子与一维空间的
   自同态必为位似，实推所有 Hecke 算子（包括普通根）与 Galois 作用在
   剩余负号模上都是标量；于是负号同时特征空间就是整个一维模，其对偶
   具体等价于剩余域 `κ`，并且任何一维特征线唯一。
2. **非裂方向。** 在 `+,-` 排序的 2×2 矩阵模型里，先证明对角元由
   `(tr ρ(g) ± tr ρ(cg))/2` 唯一确定，其对角特征乘法性缺陷恰为
   `(ρ g) 0 1 * (ρ h) 1 0`；由此以理想乘积的双向归纳证明
   `C_f B_f = I O`。负线模 `I` 稳定给 `C_f ⊆ I O`，有理不可约给
   `I O ≠ 0`，剩余可约给 `I O` 真；在 DVR 上用 W11 的归一化赋值
   `detVal` 比较阶得 `B_f = O`。模 `ϖ` 分裂若保持两条符号线则下左条目
   全落在 `(ϖ)`，与 `B_f = O` 且 `ϖ` 不可约矛盾；故负线是子模，
   去扭转再对偶得到非裂短扩张。
3. **共同周期与生成元。** 取 `f` 商中的像格 `T_f`。用 W09 的 q 展开本原性
   识别交格 `J_f = O ∙ f`、像格 `T_f = O ∙ f`（从而 `T_f = J_f`）、
   像线 `K ∙ (c • f)` 与单位轨道 `O ∙ (u • f)`；由共同标量 `S.c = c`
   实推两条 Betti 符号线与 de Rham 顶线在周期比中约去，故换格后周期不变；
   余特征 `p ≥ 13` 经 `CharP` 给出 `2` 可逆，使 §2 的迹分解唯一性
   在剩余域上可用。再用 W03 的单位换基
   `CriticalValueData.rebase` 证明临界值整除性与同一生成元无关，并把它
   接到 `CongruenceWitness` 的临界点、`Lalg ∈ 𝔭` 与 `L_𝔭 > 0`。
   这样临界值与剩余扩张共用同一个整生成元，且不依赖交格或像格的选取。

按计划 §5，WWE 对偶与有限自由特化、Kuga–Sato 顶形式本原性、q 展开原理、
共同标量数据等几何/解析输入以显式结构数据与蕴涵传入；本文件给出其上的
全部代数推导、具体的理想乘积归纳、赋值比较、线性等价与周期比计算，
不把最终结论写成假设，也不使用任何公理或占位声明。
-/

namespace Harder.Eisenstein.Lattice

/-! ## 1. 普通 Hecke 模对偶与负号同时特征线 -/

section NegativeSign

variable {k Hminus V : Type*} [Field k]
  [AddCommGroup Hminus] [Module k Hminus]
  [AddCommGroup V] [Module k V]

/-- 对偶函子：`V` 的自同态 `A` 在 `H⁻` 的对偶模型上给出预复合。 -/
def dualPrecomp (A : V →ₗ[k] V) : Module.Dual k V →ₗ[k] Module.Dual k V where
  toFun φ := φ.comp A
  map_add' := by
    intro φ ψ
    ext x
    simp
  map_smul' := by
    intro c φ
    ext x
    simp

/-- 「通过 Hecke 代数在剩余权上的特化作用」：所有这类算子都是
    `H⁺ ≃ h` 与 `H⁻ ≃ Hom(h,Λ)` 经 `h/Ih ≃ κ` 诱导的预复合。 -/
def ActsThroughSpecialisation (E : Hminus ≃ₗ[k] Module.Dual k V)
    (f : Hminus →ₗ[k] Hminus) : Prop :=
  ∃ A : V →ₗ[k] V,
    f = E.symm.toLinearMap.comp ((dualPrecomp A).comp E.toLinearMap)

/-- WWE §10.2 的两个同构与特化数据。
    `duality` 是 `H⁻ ≃ Hom_{Λ_D}(h,Λ_D)` 在剩余权上的特化，
    `residue` 是有限自由特化给出的 `h/Ih ≃ κ`（剩余域），
    `T` 为 Hecke 算子（含普通根 `T_p`），`σ` 为 Galois/复共轭作用，
    `T_factor`、`σ_factor` 是「作用都经特化的 Hecke 代数」这一结构性输入。 -/
structure MinusSignDuality where
  duality : Hminus ≃ₗ[k] Module.Dual k V
  residue : V ≃ₗ[k] k
  T : ℕ → Hminus →ₗ[k] Hminus
  σ : ℕ → Hminus →ₗ[k] Hminus
  T_factor : ∀ n, ActsThroughSpecialisation duality (T n)
  σ_factor : ∀ n, ActsThroughSpecialisation duality (σ n)

namespace MinusSignDuality

variable (D : MinusSignDuality (k := k) (Hminus := Hminus) (V := V))
include D

/-- 剩余权上的对偶模是一维的：`finrank (Vᵛ) = finrank V = finrank κ = 1`。 -/
lemma finrank_dualV : Module.finrank k (Module.Dual k V) = 1 := by
  rw [Subspace.dual_finrank_eq, LinearEquiv.finrank_eq D.residue]
  exact CommSemiring.finrank_self k

/-- 由 WWE 对偶，`H⁻/I H⁻` 也是一维。 -/
lemma finrank_Hminus : Module.finrank k Hminus = 1 := by
  rw [LinearEquiv.finrank_eq D.duality, D.finrank_dualV]

/-- 一维空间的任何自同态都是位似（对偶预复合亦不例外）。 -/
lemma dualPrecomp_eq_smul (A : V →ₗ[k] V) :
    ∃ c : k, dualPrecomp A =
      c • (LinearMap.id : Module.Dual k V →ₗ[k] Module.Dual k V) := by
  exact (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
    D.finrank_dualV (dualPrecomp A)).exists

/-- 任何经特化的算子都是位似。 -/
lemma scalar_of_acts (f : Hminus →ₗ[k] Hminus)
    (hf : ActsThroughSpecialisation D.duality f) :
    ∃ c : k, f = c • (LinearMap.id : Hminus →ₗ[k] Hminus) := by
  rcases hf with ⟨A, rfl⟩
  let c := Classical.choose (D.dualPrecomp_eq_smul A)
  have hA := Classical.choose_spec (D.dualPrecomp_eq_smul A)
  refine ⟨c, ?_⟩
  ext x
  rw [hA]
  simp [c, LinearMap.comp_apply]

/-- Hecke 特征值的取法（普通根 `T_p` 只是其中一个）。 -/
noncomputable def eigenvalue (n : ℕ) : k :=
  Classical.choose (D.scalar_of_acts (D.T n) (D.T_factor n))

theorem T_eq_smul (n : ℕ) :
    D.T n = (D.eigenvalue n) • (LinearMap.id : Hminus →ₗ[k] Hminus) := by
  simpa [eigenvalue] using
    Classical.choose_spec (D.scalar_of_acts (D.T n) (D.T_factor n))

/-- 负号同时特征空间：被所有 `T_n - a_n` 杀掉的子空间。 -/
noncomputable def minusEigenspace : Submodule k Hminus :=
  ⨅ n : ℕ, LinearMap.ker
    (D.T n - (D.eigenvalue n) • (LinearMap.id : Hminus →ₗ[k] Hminus))

/-- 一维性使同时特征空间是整个剩余负号模（论文 `lem:direction` 第一步）。 -/
theorem minusEigenspace_eq_top : D.minusEigenspace = ⊤ := by
  ext x
  simp [minusEigenspace, D.T_eq_smul]

/-- 负号同时特征空间维数一；其对偶是剩余域的对偶。 -/
theorem minusEigenspace_finrank_one : Module.finrank k D.minusEigenspace = 1 := by
  rw [D.minusEigenspace_eq_top, finrank_top, D.finrank_Hminus]

theorem minusEigenspace_dual_finrank_one :
    Module.finrank k (Module.Dual k D.minusEigenspace) = 1 := by
  rw [Subspace.dual_finrank_eq, D.minusEigenspace_finrank_one]

/-- 具体地：`Vᵛ ≃ₗ κ`，由 `residue` 的选取给出。 -/
noncomputable def residueDualEquiv : Module.Dual k V ≃ₗ[k] k where
  toFun φ := φ (D.residue.symm 1)
  invFun c := c • D.residue.toLinearMap
  left_inv := by
    intro φ
    ext x
    change φ (D.residue.symm 1) * D.residue x = φ x
    have hx : x = (D.residue x) • D.residue.symm (1 : k) := by
      calc
        x = D.residue.symm (D.residue x) := (D.residue.symm_apply_apply x).symm
        _ = D.residue.symm ((D.residue x) • (1 : k)) := by simp
        _ = (D.residue x) • D.residue.symm (1 : k) := by rw [map_smul]
    rw [hx, map_smul]
    simp [smul_eq_mul, mul_comm]
  right_inv := by
    intro c
    simp
  map_add' := by
    intro φ ψ
    simp
  map_smul' := by
    intro c φ
    simp [smul_eq_mul, mul_assoc]

/-- 由 WWE 对偶与特化构造「负号特征线 ≃ 剩余域」的具体线性等价。 -/
noncomputable def minusLineEquivResidue : D.minusEigenspace ≃ₗ[k] k :=
  let E := D.duality.trans D.residueDualEquiv
  { toFun := fun x => E (x : Hminus)
    invFun := fun c => ⟨E.symm c, by rw [D.minusEigenspace_eq_top]; trivial⟩
    left_inv := by
      intro x
      ext
      simp
    right_inv := by
      intro c
      simp
    map_add' := by
      intro x y
      simp
    map_smul' := by
      intro c x
      simp }

/-- 负号特征线唯一：任何一维的同时特征线只能是这一条。 -/
theorem eigenline_unique (L : Submodule k Hminus) (hL : Module.finrank k L = 1) :
    L = D.minusEigenspace := by
  letI : FiniteDimensional k Hminus :=
    LinearEquiv.finiteDimensional (D.duality.trans D.residueDualEquiv).symm
  have htop : L = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hL, D.finrank_Hminus])
  rw [htop, D.minusEigenspace_eq_top]

/-- 模可约理想的负线稳定：Galois 作用经特化后是位似，因此保持任何特征线。 -/
theorem minusEigenspace_galois_stable (n : ℕ) :
    D.minusEigenspace ≤ D.minusEigenspace.comap (D.σ n) := by
  rcases D.scalar_of_acts (D.σ n) (D.σ_factor n) with ⟨c, hc⟩
  rw [D.minusEigenspace_eq_top]
  intro x hx
  simp [hc]

end MinusSignDuality

end NegativeSign

/-! ## 2. 可约理想、两非对角理想与非裂方向 -/

/- 迹分解唯一性只在整环上需要 `2` 可逆，不依赖 DVR：
   单独成节以便之后在特征 `p ≥ 13` 的剩余域上实例化。 -/
section TraceDecomposition

variable {O : Type*} [CommRing O] [IsDomain O]

/-- `2` 可逆时，由迹与共轭迹可唯一确定两个对角字符
    （即 `(tr ± tr∘c)/2` 是任何迹分解必取的坐标）。 -/
lemma diagonal_unique_of_traces (h2 : IsUnit (2 : O))
    {a a' d d' tr trc : O}
    (ha : a + d = tr) (hac : a - d = trc)
    (ha' : a' + d' = tr) (hac' : a' - d' = trc) :
    a = a' ∧ d = d' := by
  have h2ne : (2 : O) ≠ 0 := h2.ne_zero
  have h2a : (2 : O) * a = tr + trc := by rw [← ha, ← hac]; ring
  have h2a' : (2 : O) * a' = tr + trc := by rw [← ha', ← hac']; ring
  have h2d : (2 : O) * d = tr - trc := by rw [← ha, ← hac]; ring
  have h2d' : (2 : O) * d' = tr - trc := by rw [← ha', ← hac']; ring
  constructor
  · exact mul_left_cancel₀ h2ne (h2a.trans h2a'.symm)
  · exact mul_left_cancel₀ h2ne (h2d.trans h2d'.symm)

end TraceDecomposition

section OffDiagonal

variable {O G : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Group G]

/-- 复共轭在 `+,-` 符号基上的符号矩阵 `diag(1,-1)`。 -/
def conjSign : Matrix (Fin 2) (Fin 2) O :=
  fun i j => if i = j then (if (i : ℕ) = 0 then 1 else -1) else 0

/-- `tr(CM) = a - d`：共轭迹分离两个对角字符。 -/
lemma trace_conjSign_mul (M : Matrix (Fin 2) (Fin 2) O) :
    (conjSign (O := O) * M) 0 0 + (conjSign (O := O) * M) 1 1 = M 0 0 - M 1 1 := by
  simp [Matrix.mul_apply, conjSign]
  ring

/-- 2×2 矩阵乘法中 `(+,+)` 对角元的乘法性缺陷等于相反非对角项之积。 -/
lemma mul_diag_defect (A B : Matrix (Fin 2) (Fin 2) O) :
    (A * B) 0 0 - A 0 0 * B 0 0 = A 0 1 * B 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- 符号有序的 2×2 整表示与复共轭元。
    `ρ` 是 Galois 群到矩阵环的乘法同态（论文 `lem:direction` 的 `f` 商矩阵），
    `conj` 为复共轭，`conj_trace` 是 `diag(1,-1)` 在共轭迹上的作用。 -/
structure SignOrderedRepresentation where
  ρ : G →* Matrix (Fin 2) (Fin 2) O
  conj : G
  conj_trace : ∀ g : G,
      (ρ (conj * g)) 0 0 + (ρ (conj * g)) 1 1 = (ρ g) 0 0 - (ρ g) 1 1

namespace SignOrderedRepresentation

variable (R : SignOrderedRepresentation (O := O) (G := G))

/-- 迹 `tr ρ(g)`。 -/
def traceChar (g : G) : O := (R.ρ g) 0 0 + (R.ρ g) 1 1

/-- 共轭迹 `tr ρ(cg)`。 -/
def conjTrace (g : G) : O := (R.ρ (R.conj * g)) 0 0 + (R.ρ (R.conj * g)) 1 1

/-- 上右条目生成的理想 `C_f`，下左条目生成的理想 `B_f`。 -/
def upperRightIdeal : Ideal O := Ideal.span (Set.range fun g : G => (R.ρ g) 0 1)
def lowerLeftIdeal : Ideal O := Ideal.span (Set.range fun g : G => (R.ρ g) 1 0)

/-- `(+,+)` 对角字符的乘法性缺陷。 -/
def diagonalDefect (g h : G) : O :=
  (R.ρ (g * h)) 0 0 - (R.ρ g) 0 0 * (R.ρ h) 0 0

/-- 可约理想 `I O`：由对角元乘法性缺陷生成。 -/
def reducibilityIdeal : Ideal O :=
  Ideal.span (Set.range fun gh : G × G => R.diagonalDefect gh.1 gh.2)

/-- 缺陷恰是相反非对角项之积（论文的「乘法性缺陷」计算）。 -/
theorem diagonalDefect_eq_offDiagonal (g h : G) :
    R.diagonalDefect g h = (R.ρ g) 0 1 * (R.ρ h) 1 0 := by
  unfold diagonalDefect
  rw [map_mul]
  exact mul_diag_defect (R.ρ g) (R.ρ h)

/-- 任何把迹分解成两字符的尝试都必须给出矩阵对角元
    （论文：`In any quotient a decomposition of the trace into two characters
    must give these entries`）。 -/
theorem diagonal_eq_of_trace_decomposition (h2 : IsUnit (2 : O))
    (χ₁ χ₂ : G → O) (g : G)
    (hsum : χ₁ g + χ₂ g = R.traceChar g)
    (hdiff : χ₁ g - χ₂ g = R.conjTrace g) :
    χ₁ g = (R.ρ g) 0 0 ∧ χ₂ g = (R.ρ g) 1 1 := by
  apply diagonal_unique_of_traces h2
  · exact hsum
  · exact hdiff
  · rfl
  · simpa [conjTrace] using (R.conj_trace g).symm

/-- 由对角元写出的字符缺陷等于非对角项之积。 -/
theorem charDefect_eq_offDiagonal (χ₁ : G → O)
    (hχ₁ : ∀ g, χ₁ g = (R.ρ g) 0 0) (g h : G) :
    χ₁ (g * h) - χ₁ g * χ₁ h = (R.ρ g) 0 1 * (R.ρ h) 1 0 := by
  rw [hχ₁, hχ₁, hχ₁]
  change R.diagonalDefect g h = (R.ρ g) 0 1 * (R.ρ h) 1 0
  exact R.diagonalDefect_eq_offDiagonal g h

/-- `C_f B_f = I O`：用 `Ideal.mul_le` 与 `span_induction₂` 双向归纳，
    把「缺陷 = 相反非对角项之积」提升为理想的等式。 -/
theorem offDiagonal_ideal_product_eq_reducibility :
    R.upperRightIdeal * R.lowerLeftIdeal = R.reducibilityIdeal := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    change x ∈ R.upperRightIdeal at hx
    change y ∈ R.lowerLeftIdeal at hy
    refine Submodule.span_induction₂
      (p := fun x y _ _ => x * y ∈ R.reducibilityIdeal)
      (s := Set.range fun g : G => (R.ρ g) 0 1)
      (t := Set.range fun g : G => (R.ρ g) 1 0) ?mm ?zl ?zr ?al ?ar ?sl ?sr hx hy
    · intro x y hx hy
      rcases hx with ⟨g, rfl⟩
      rcases hy with ⟨h, rfl⟩
      rw [← R.diagonalDefect_eq_offDiagonal g h]
      exact Ideal.subset_span ⟨(g, h), rfl⟩
    · intro y hy
      simp
    · intro x hx
      simp
    · intro x y z hx hy hz h₁ h₂
      simpa [add_mul] using R.reducibilityIdeal.add_mem h₁ h₂
    · intro x y z hx hy hz h₁ h₂
      simpa [mul_add] using R.reducibilityIdeal.add_mem h₁ h₂
    · intro r x y hx hy h
      simpa [smul_eq_mul, mul_assoc] using R.reducibilityIdeal.mul_mem_left r h
    · intro r x y hx hy h
      simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
        R.reducibilityIdeal.mul_mem_left r h
  · apply Ideal.span_le.mpr
    rintro _ ⟨gh, rfl⟩
    change R.diagonalDefect gh.1 gh.2 ∈ R.upperRightIdeal * R.lowerLeftIdeal
    rw [R.diagonalDefect_eq_offDiagonal gh.1 gh.2]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨gh.1, rfl⟩)
      (Ideal.subset_span ⟨gh.2, rfl⟩)

/-- 若共轭元在符号基上确为 `diag(1,-1)`，则 `conj_trace` 的具体矩阵计算成立：
    把结构里的显式输入接回 `trace_conjSign_mul`。 -/
theorem conj_trace_of_conjSign (R : SignOrderedRepresentation (O := O) (G := G))
    (hconj : R.ρ R.conj = conjSign (O := O)) (g : G) :
    (R.ρ (R.conj * g)) 0 0 + (R.ρ (R.conj * g)) 1 1 =
      (R.ρ g) 0 0 - (R.ρ g) 1 1 := by
  rw [map_mul, hconj]
  exact trace_conjSign_mul (R.ρ g)

/-- 可约理想同样由「任何迹分解中第一个字符」的乘法性缺陷生成。 -/
theorem reducibility_eq_charDefect_span (R : SignOrderedRepresentation (O := O) (G := G))
    (χ₁ : G → O) (hχ₁ : ∀ g, χ₁ g = (R.ρ g) 0 0) :
    R.reducibilityIdeal = Ideal.span (Set.range fun gh : G × G =>
      χ₁ (gh.1 * gh.2) - χ₁ gh.1 * χ₁ gh.2) := by
  have hgen : (fun gh : G × G => R.diagonalDefect gh.1 gh.2) =
      (fun gh : G × G => χ₁ (gh.1 * gh.2) - χ₁ gh.1 * χ₁ gh.2) := by
    funext gh
    exact (R.diagonalDefect_eq_offDiagonal gh.1 gh.2).trans
      (R.charDefect_eq_offDiagonal χ₁ hχ₁ gh.1 gh.2).symm
  unfold SignOrderedRepresentation.reducibilityIdeal
  rw [hgen]

end SignOrderedRepresentation

/-- 在 DVR 上把三个理想取成主理想后的方向数据。
    `c`、`b` 是 `C_f`、`B_f` 的生成元；`hC_le` 是负线模 `I` 稳定给出的
    `C_f ⊆ I O`（由下文 `reducibility_eq_span_mul` 知 `I O = (c*b)`），
    `hproper` 是剩余可约给出的 `I O` 真理想，`hc`、`hb` 是有理不可约
    给出的共同理想非零。 -/
structure OffDiagonalDirection where
  R : SignOrderedRepresentation (O := O) (G := G)
  c : O
  b : O
  hc : c ≠ 0
  hb : b ≠ 0
  hC : R.upperRightIdeal = Ideal.span ({c} : Set O)
  hB : R.lowerLeftIdeal = Ideal.span ({b} : Set O)
  hC_le : c ∈ Ideal.span ({c * b} : Set O)
  hproper : ¬ IsUnit (c * b)

namespace OffDiagonalDirection

variable (D : OffDiagonalDirection (O := O) (G := G))

/-- `I O = (c*b)`，即 `C_f B_f = I O` 的主理想写法。 -/
theorem reducibility_eq_span_mul :
    D.R.reducibilityIdeal = Ideal.span ({D.c * D.b} : Set O) := by
  rw [← D.R.offDiagonal_ideal_product_eq_reducibility, D.hC, D.hB,
    Ideal.span_singleton_mul_span_singleton]

/-- `C_f ⊆ I O`：负号线的稳定性。 -/
theorem upperRight_le_reducibility :
    D.R.upperRightIdeal ≤ D.R.reducibilityIdeal := by
  rw [D.hC, D.reducibility_eq_span_mul]
  exact Ideal.span_le.mpr (by simpa using D.hC_le)

/-- `I O` 是真理想（剩余特征不同使可约理想真）。 -/
theorem reducibility_proper : D.R.reducibilityIdeal ≠ ⊤ := by
  rw [D.reducibility_eq_span_mul]
  intro htop
  exact D.hproper (Ideal.span_singleton_eq_top.mp htop)

/-- DVR 中的阶比较：`v(c) ≥ v(c*b)` 与 `v(c*b) = v(c) + v(b)`
    强制 `v(b) = 0`，故 `B_f = O`。消费 W11 的 `detVal_mul` 与
    `detVal_eq_zero_iff_unit`。 -/
theorem lower_generator_isUnit : IsUnit D.b := by
  have hcb : D.c * D.b ≠ 0 := mul_ne_zero D.hc D.hb
  obtain ⟨d, hd⟩ := (Ideal.mem_span_singleton.mp D.hC_le)
  have hd0 : d ≠ 0 := by
    intro hdz
    apply D.hc
    rw [hd, hdz, mul_zero]
  have hv_c : Harder.Det.Specialise.detVal D.c =
      Harder.Det.Specialise.detVal (D.c * D.b) + Harder.Det.Specialise.detVal d := by
    conv_lhs => rw [hd]
    exact Harder.Det.Specialise.detVal_mul (D.c * D.b) d hcb hd0
  have hv_cb : Harder.Det.Specialise.detVal (D.c * D.b) =
      Harder.Det.Specialise.detVal D.c + Harder.Det.Specialise.detVal D.b := by
    rw [Harder.Det.Specialise.detVal_mul D.c D.b D.hc D.hb]
  have hv_b : Harder.Det.Specialise.detVal D.b = 0 := by omega
  exact (Harder.Det.Specialise.detVal_eq_zero_iff_unit D.b D.hb).mp hv_b

/-- `B_f = O`。 -/
theorem lowerLeft_eq_top : D.R.lowerLeftIdeal = ⊤ := by
  rw [D.hB, Ideal.span_singleton_eq_top]
  exact D.lower_generator_isUnit

/-- 可约理想落在 `ϖ` 生成的极大理想中时，上右条目模 `ϖ` 全为零，
    即负号符号线是剩余表示的子线。 -/
theorem minus_line_is_residual_submodule (ϖ : O)
    (hI_le : Ideal.span ({D.c * D.b} : Set O) ≤ Ideal.span ({ϖ} : Set O)) :
    ∀ g : G, (D.R.ρ g) 0 1 ∈ Ideal.span ({ϖ} : Set O) := by
  intro g
  apply hI_le
  rw [← D.reducibility_eq_span_mul]
  exact D.upperRight_le_reducibility (Ideal.subset_span ⟨g, rfl⟩)

end OffDiagonalDirection

/-- 模 `ϖ` 的分裂若保持两条符号线，则所有下左条目落在 `(ϖ)`。 -/
structure SignLineSplitting (D : OffDiagonalDirection (O := O) (G := G)) (ϖ : O) where
  lower_left_zero : ∀ g : G, (D.R.ρ g) 1 0 ∈ Ideal.span ({ϖ} : Set O)

/-- `B_f = O` 与 `ϖ` 不可约矛盾：模 `ϖ` 不能分裂成两条符号线。 -/
theorem not_split_of_lowerLeft_eq_top (D : OffDiagonalDirection (O := O) (G := G))
    (ϖ : O) (hϖ : Irreducible ϖ) : IsEmpty (SignLineSplitting D ϖ) := by
  constructor
  intro S
  have hle : D.R.lowerLeftIdeal ≤ Ideal.span ({ϖ} : Set O) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact S.lower_left_zero g
  have hbmem : D.b ∈ Ideal.span ({ϖ} : Set O) :=
    hle (by rw [D.hB]; exact Ideal.mem_span_singleton_self D.b)
  have htop : Ideal.span ({ϖ} : Set O) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    rcases D.lower_generator_isUnit with ⟨u, hu⟩
    rw [← hu] at hbmem
    simpa using (Ideal.span ({ϖ} : Set O)).mul_mem_left (↑u⁻¹ : O) hbmem
  exact hϖ.not_isUnit (Ideal.span_singleton_eq_top.mp htop)

/-- 负线为子模、去扭转再对偶：以 `B_f = O` 与不分裂为输入，
    输出 `0 → 1 → \bar{T_f^∨} → κ(w) → 0` 的非裂性数据。 -/
theorem nonsplit_residual_extension (D : OffDiagonalDirection (O := O) (G := G))
    (ϖ : O) (hϖ : Irreducible ϖ)
    (hI_le : Ideal.span ({D.c * D.b} : Set O) ≤ Ideal.span ({ϖ} : Set O)) :
    IsUnit D.b ∧ D.R.lowerLeftIdeal = ⊤ ∧ D.R.reducibilityIdeal ≠ ⊤ ∧
      D.R.upperRightIdeal ≤ D.R.reducibilityIdeal ∧
      (∀ g : G, (D.R.ρ g) 0 1 ∈ Ideal.span ({ϖ} : Set O)) ∧
      IsEmpty (SignLineSplitting D ϖ) :=
  ⟨D.lower_generator_isUnit, D.lowerLeft_eq_top, D.reducibility_proper,
    D.upperRight_le_reducibility,
    D.minus_line_is_residual_submodule ϖ hI_le,
    not_split_of_lowerLeft_eq_top D ϖ hϖ⟩

end OffDiagonal

/-! ## 3. 指定像格、共同周期与共用的整生成元 -/

section CommonGenerator

variable {O K M B : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
  [FaithfulSMul O K] [AddCommGroup M] [Module K M] [Module O M]
  [IsScalarTower O K M] [AddCommGroup B] [Module K B]

/-- 取 `f` 商中的像格 `T_f` 后，固定临界值与剩余扩张共用的生成元所需数据。
    `Q` 与 `J` 是 W09 的 q 展开本原性与整交格；`c` 是同一标量（W09 的
    `u⁻¹`），`S` 是 Betti 两符号线与 de Rham 顶线的共同标量数据；
    `critical`、`Ω`、`u` 是 W03 的临界值数据与单位换基。 -/
structure CommonPeriodData where
  Q : Harder.Period.Integral.QExpansionPrimitive O K M
  J : Submodule O M
  hfJ : Q.f ∈ J
  hJline : ∀ x ∈ J, ∃ c : K, x = c • Q.f
  hJint : ∀ x ∈ J, ∀ n : ℕ, Q.q x n ∈ O ∙ (1 : K)
  /-- `T_f(m)`：把 Hecke 代数 `h` 在 `f` 处特化得到的像格（论文 10.2）。 -/
  Tf : Submodule O M
  hfTf : Q.f ∈ Tf
  hTfline : ∀ x ∈ Tf, ∃ c : K, x = c • Q.f
  hTfint : ∀ x ∈ Tf, ∀ n : ℕ, Q.q x n ∈ O ∙ (1 : K)
  c : K
  hc : c ≠ 0
  S : Harder.Period.Integral.CommonLatticeScalar K B M
  hS_c : S.c = c
  P : M →ₗ[K] B →ₗ[K] K
  critical : Harder.CriticalValueData O
  Ω : Oˣ
  hΩ : critical.Ω = (Ω : O)
  u : Oˣ
  Pideal : Ideal O

namespace CommonPeriodData

variable (D : CommonPeriodData (O := O) (K := K) (M := M) (B := B))

/-- W09：归一化首项一与整 q 展开识别整交线 `J_f = O ∙ f`。 -/
theorem intersection_lattice_eq_span : D.J = O ∙ D.Q.f :=
  Harder.Period.Integral.intersection_eq_span_of_primitive
    D.Q D.J D.hfJ D.hJline D.hJint

/-- W09：像格 `T_f` 同样由归一化 `f` 整生成。 -/
theorem image_lattice_eq_span : D.Tf = O ∙ D.Q.f :=
  Harder.Period.Integral.intersection_eq_span_of_primitive
    D.Q D.Tf D.hfTf D.hTfline D.hTfint

/-- 论文 10.2：用 `T_f` 或用有理 `f`-和项与 `P_n` 的交格 `J_f` 计算周期，
    两条整格实际相同，故共用同一个整生成元。 -/
theorem image_lattice_eq_intersection : D.Tf = D.J :=
  D.image_lattice_eq_span.trans D.intersection_lattice_eq_span.symm

/-- W09：顶像线 `K ∙ (c • f)` 与 `K ∙ f` 是同一条线（像线为 `cf`）。 -/
theorem image_line_eq_scalar : K ∙ (D.c • D.Q.f) = K ∙ D.Q.f :=
  Harder.Period.Integral.top_image_line_eq_scalar D.Q.f D.c D.hc

/-- W09：局部单位轨道不改变整生成线，故可固定同一个生成元。 -/
theorem unit_orbit_line : O ∙ ((D.u : O) • D.Q.f) = O ∙ D.Q.f :=
  Harder.Period.Integral.unit_smul_span_eq D.u D.Q.f

/-- `hS_c` 的实质内容：W09 的共同标量（交替配对矩阵元素的逆 `u⁻¹`）
    就是本文件为像线选出的 `c`，于是 Betti 两符号线与 de Rham 顶线
    都以同一个 `c` 缩放。 -/
theorem common_scalar_is_selected_c :
    D.S.γp' = D.c • D.S.γp ∧ D.S.γm' = D.c • D.S.γm ∧
      D.S.ω' = D.c • D.S.ω := by
  rw [← D.hS_c]
  exact ⟨D.S.hγp, D.S.hγm, D.S.hω⟩

/-- W09：共同标量确实是交替配对矩阵元素的逆（`c = u⁻¹`）时不退化。 -/
theorem common_scalar_nonzero : D.S.c ≠ 0 := by
  rw [D.hS_c]
  exact D.hc

/-- 同一标量 `c` 在 Betti 两符号周期之比中约去：由 `common_scalar_is_selected_c`
    实推（消费 `hS_c` 与 `hc`），不直接把 W09 的结论当作本文件的定理。
    结合 `image_lattice_eq_intersection`，用 `T_f` 或用交格 `J_f` 计算
    周期得到同一结果。 -/
theorem period_ratio_independent :
    D.P D.S.ω' D.S.γp' / D.P D.S.ω' D.S.γm' =
      D.P D.S.ω D.S.γp / D.P D.S.ω D.S.γm := by
  have hω : D.S.ω' = D.c • D.S.ω := D.common_scalar_is_selected_c.2.2
  have hγp : D.S.γp' = D.c • D.S.γp := D.common_scalar_is_selected_c.1
  have hγm : D.S.γm' = D.c • D.S.γm := D.common_scalar_is_selected_c.2.1
  rw [hω, hγp, hγm]
  simp_rw [Harder.Period.Integral.period_scale_left,
    Harder.Period.Integral.period_scale_right]
  by_cases hB : D.P D.S.ω D.S.γm = 0
  · simp [hB]
  · field_simp [D.hc, hB]

/-- W03 + `Ω` 是单位：临界值整除性等价于 `Lalg ∈ 𝔭`。 -/
theorem critical_divisibility_of_unit_generator :
    Harder.CriticalValueData.PeriodDivides D.Pideal D.critical ↔
      D.critical.Lalg ∈ D.Pideal := by
  change (∃ q ∈ D.Pideal, D.critical.Lalg = q * D.critical.Ω) ↔
    D.critical.Lalg ∈ D.Pideal
  rw [D.hΩ]
  exact Harder.CriticalValueData.periodDivides_unit_generator D.Pideal D.Ω D.critical.Lalg

/-- W03：单位换基不改临界值整除性，因此同一生成元可用于剩余扩张。 -/
theorem critical_divisibility_after_rebase :
    Harder.CriticalValueData.PeriodDivides D.Pideal D.critical ↔
      Harder.CriticalValueData.PeriodDivides D.Pideal (D.critical.rebase D.u) :=
  Harder.CriticalValueData.PeriodDivides_rebase D.Pideal D.critical D.u

theorem critical_divisibility_rebase_iff_Lalg :
    Harder.CriticalValueData.PeriodDivides D.Pideal (D.critical.rebase D.u) ↔
      D.critical.Lalg ∈ D.Pideal :=
  D.critical_divisibility_after_rebase.symm.trans D.critical_divisibility_of_unit_generator

/-- W03：连续两次单位换基等价于一次，同一临界点 `s` 不变。 -/
theorem rebase_mul_keeps_critical_point (u₁ u₂ : Oˣ) :
    (D.critical.rebase (u₁ * u₂)).s = (D.critical.rebase u₁).s ∧
    (Harder.CriticalValueData.PeriodDivides D.Pideal D.critical ↔
      Harder.CriticalValueData.PeriodDivides D.Pideal (D.critical.rebase (u₁ * u₂))) := by
  refine ⟨?_, ?_⟩
  · simp [Harder.CriticalValueData.rebase_s]
  · exact Harder.CriticalValueData.PeriodDivides_rebase_mul D.Pideal D.critical u₁ u₂

end CommonPeriodData

/-- 余特征至少 13 时 `p ∤ 2`：这是用 `(tr ± tr(cg))/2` 分离两个对角字符
    （`diagonal_unique_of_traces` 中 `2` 可逆）所需要的数值前提。 -/
lemma prime_not_dvd_two_of_p_ge_13 {p : ℕ} (hp13 : 13 ≤ p) : ¬ p ∣ 2 := by
  intro h
  have hp_le_two := Nat.le_of_dvd (by norm_num : 0 < 2) h
  omega

/-- W03 见证给出的整数形式权下界转回自然数比较。 -/
lemma prime_not_dvd_two_of_int_bound {p : ℕ} (hp13 : (13 : ℤ) ≤ (p : ℤ)) : ¬ p ∣ 2 := by
  have hp13' : 13 ≤ p := by omega
  exact prime_not_dvd_two_of_p_ge_13 hp13'

/-- W21 的一级尖形式权下界给出同一个数值前提。 -/
lemma prime_not_dvd_two_of_residual (D : Harder.Eisenstein.Moment.ResidualEisensteinData) :
    ¬ D.p ∣ 2 :=
  prime_not_dvd_two_of_p_ge_13 (Harder.Eisenstein.Moment.p_ge_13_of_residual D)

/-- W03 见证的权下界转成自然数比较 `p ≥ 13`。 -/
lemma p_ge_13_of_witness {O κ Form : Type*} [CommRing O] [IsDomain O]
    [CommRing κ] (W : Harder.CongruenceWitness O κ Form)
    (hn12 : (12 : ℤ) ≤ W.n) : 13 ≤ W.p := by
  have h := W.p_ge_13 hn12
  omega

/-- 余特征 `p ≥ 13` 且剩余域特征为 `p` 时 `(2 : κ)` 是单位：
    `CharP.cast_eq_zero_iff` 把 `(2 : κ) = 0` 变成 `p ∣ 2`，与
    `prime_not_dvd_two_of_p_ge_13` 矛盾。这把 W21/W03 的数值前提与
    §2 的迹分解唯一性所需的 `IsUnit (2 : κ)` 真正接通。 -/
theorem residual_two_isUnit {κ : Type*} [Field κ] (p : ℕ) [CharP κ p]
    (hp13 : 13 ≤ p) : IsUnit (2 : κ) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff κ p 2).mp (by simpa using h)
  exact prime_not_dvd_two_of_p_ge_13 hp13 hdvd

/-- 在特征 `p ≥ 13` 的剩余域上实例化 §2 的迹分解唯一性：
    任何把迹分解成两字符的尝试都必取 `(tr ± tr∘c)/2`。 -/
theorem diagonal_unique_of_residual_char {κ : Type*} [Field κ]
    (p : ℕ) [CharP κ p] (hp13 : 13 ≤ p)
    {a a' d d' tr trc : κ}
    (ha : a + d = tr) (hac : a - d = trc)
    (ha' : a' + d' = tr) (hac' : a' - d' = trc) :
    a = a' ∧ d = d' :=
  diagonal_unique_of_traces (residual_two_isUnit p hp13) ha hac ha' hac'

/-- W03 见证通道：临界值数据的余特征满足同一单位前提。 -/
theorem witness_residual_two_isUnit {O κ Form : Type*} [CommRing O] [IsDomain O]
    [Field κ] (W : Harder.CongruenceWitness O κ Form) [CharP κ W.p]
    (hn12 : (12 : ℤ) ≤ W.n) : IsUnit (2 : κ) :=
  residual_two_isUnit W.p (p_ge_13_of_witness W hn12)

/-- W21 通道：一级尖形式剩余数据给出同一单位前提。 -/
theorem residual_eisenstein_two_isUnit
    (E : Harder.Eisenstein.Moment.ResidualEisensteinData) {κ : Type*} [Field κ]
    [CharP κ E.p] : IsUnit (2 : κ) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have hdvd : E.p ∣ 2 := (CharP.cast_eq_zero_iff κ E.p 2).mp (by simpa using h)
  exact prime_not_dvd_two_of_residual E hdvd

/-- 把共同生成元接到 W03 的主定理见证：`(eq:harderdata)` 的第二个假设在
    单位换基后仍成立，临界点是 `b+1`，且 `L_𝔭 > 0`。这说明所选的
    整生成元同时服务于临界值与 §10.2 的剩余非裂扩张。 -/
theorem common_generator_of_witness
    {O κ Form : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing κ] (W : Harder.CongruenceWitness O κ Form) (u : Oˣ)
    (hΩ : IsUnit W.critical.Ω) (hn12 : (12 : ℤ) ≤ W.n) :
    Harder.CriticalValueData.PeriodDivides W.pIdeal (W.critical.rebase u) ∧
      (W.critical.s : ℤ) = (W.b : ℤ) + 1 ∧
      0 < (IsDiscreteValuationRing.addVal O) W.critical.Lalg ∧ ¬ W.p ∣ 2 := by
  refine ⟨?_, W.critical_point_eq_b_add_one, W.Lp_positive hΩ,
    prime_not_dvd_two_of_int_bound (W.p_ge_13 hn12)⟩
  exact (Harder.CriticalValueData.PeriodDivides_rebase W.pIdeal W.critical u).mp W.Lp_divides

end CommonGenerator

end Harder.Eisenstein.Lattice
