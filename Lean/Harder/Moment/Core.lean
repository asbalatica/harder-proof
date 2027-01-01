import Mathlib.Tactic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.unusedSectionVars false

open scoped BigOperators Matrix

namespace Harder

/-! # W08 · 矩映射及全体 Hecke 算子相容性

本文件形式化标记 `p` 扭点的置换系数与矩映射，用 Mathlib 的
`Matrix.det_vandermonde_ne_zero_iff` 证明互异斜率上的 Vandermonde 满射；
给出逐个同源核的 Hecke 等变接口与 p 处 `U_p` 关系，证明诱导算子的唯一性
和关系传递；最后传递上同调满性、核对对偶单射与 diamond 逆作用。
自守侧同源核和 Hecke 算子的算术来源保留为显式命题参数。
-/

/-! ## 1. 置换系数、矩映射与 Vandermonde 满射 -/

section Moment

variable {k P : Type*} [Field k] [Fintype P] [DecidableEq P]

/-- 置换 `σ` 对系数函数 `P → k` 的拉回作用。 -/
def permAct (σ : Equiv.Perm P) (f : P → k) : P → k := fun x => f (σ x)

@[simp] theorem permAct_apply (σ : Equiv.Perm P) (f : P → k) (x : P) :
    permAct σ f x = f (σ x) := rfl

theorem permAct_comp (σ τ : Equiv.Perm P) (f : P → k) :
    permAct σ (permAct τ f) = permAct (σ.trans τ) f := by
  ext x
  simp [permAct, Equiv.trans_apply]

/-- 标记扭点上的矩映射：第 `j` 个分量为 `∑_x f(x) v(x)^j`，`0 ≤ j ≤ m`。 -/
noncomputable def momentMap (m : ℕ) (v : P → k) : (P → k) →ₗ[k] (Fin (m + 1) → k) where
  toFun f j := ∑ x : P, f x * v x ^ (j : ℕ)
  map_add' := by
    intro f g
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro x _
    ring

@[simp] theorem momentMap_apply (m : ℕ) (v : P → k) (f : P → k) (j : Fin (m + 1)) :
    momentMap m v f j = ∑ x : P, f x * v x ^ (j : ℕ) := rfl

/-- 在 `m + 1` 个互异斜率上，矩映射的矩阵为 Vandermonde 转置，行列式非零，
故矩映射满射（论文 §2.7 的 Vandermonde 满射）。 -/
theorem momentMap_surjective_of_injective_slopes {m : ℕ}
    (s : Fin (m + 1) → k) (hs : Function.Injective s) :
    Function.Surjective (momentMap (P := Fin (m + 1)) m s) := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) k := (Matrix.vandermonde s)ᵀ
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hs
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hdet)
  have hsurj : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hA
  intro y
  obtain ⟨f, hf⟩ := hsurj y
  refine ⟨f, ?_⟩
  ext j
  have hfj := congr_fun hf j
  simpa [A, Matrix.mulVec, dotProduct, Matrix.vandermonde, momentMap, mul_comm] using hfj

/-- diamond 逆作用：`σ` 把斜率乘 `u` 时，拉回作用把第 `j` 阶矩乘 `u⁻¹^j`。 -/
theorem momentMap_permAct_inv (m : ℕ) (v : P → k) (σ : Equiv.Perm P) (u : kˣ)
    (hv : ∀ x, v (σ x) = (u : k) * v x) (f : P → k) (j : Fin (m + 1)) :
    momentMap m v (permAct σ f) j = (↑u⁻¹ : k) ^ (j : ℕ) * momentMap m v f j := by
  have hv_inv : ∀ x, v (σ.symm x) = (↑u⁻¹ : k) * v x := by
    intro x
    have h := hv (σ.symm x)
    rw [Equiv.apply_symm_apply] at h
    have h' : (↑u⁻¹ : k) * v x = (↑u⁻¹ : k) * ((u : k) * v (σ.symm x)) := by rw [h]
    rw [← mul_assoc, Units.inv_mul, one_mul] at h'
    exact h'.symm
  simp only [momentMap_apply, permAct_apply]
  calc
    (∑ x : P, f (σ x) * v x ^ (j : ℕ)) =
        ∑ x : P, f x * v (σ.symm x) ^ (j : ℕ) := by
      simpa [permAct] using
        (Equiv.sum_comp σ.symm (fun x : P => f (σ x) * v x ^ (j : ℕ))).symm
    _ = ∑ x : P, (↑u⁻¹ : k) ^ (j : ℕ) * (f x * v x ^ (j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hv_inv x, mul_pow]
      ring
    _ = (↑u⁻¹ : k) ^ (j : ℕ) * ∑ x : P, f x * v x ^ (j : ℕ) := by
      rw [Finset.mul_sum]

/-- 推移作用 `permAct σ.symm`（diamond 正方向）把第 `j` 阶矩乘 `u^j`；
特别在最高阶 `j = m` 上作用为 `u^m`。 -/
theorem momentMap_permAct_symm (m : ℕ) (v : P → k) (σ : Equiv.Perm P) (u : kˣ)
    (hv : ∀ x, v (σ x) = (u : k) * v x) (f : P → k) (j : Fin (m + 1)) :
    momentMap m v (permAct σ.symm f) j = (u : k) ^ (j : ℕ) * momentMap m v f j := by
  have hv' : ∀ x, v (σ.symm x) = (↑u⁻¹ : k) * v x := by
    intro x
    have h := hv (σ.symm x)
    rw [Equiv.apply_symm_apply] at h
    have h' : (↑u⁻¹ : k) * v x = (↑u⁻¹ : k) * ((u : k) * v (σ.symm x)) := by rw [h]
    rw [← mul_assoc, Units.inv_mul, one_mul] at h'
    exact h'.symm
  simpa using momentMap_permAct_inv m v σ.symm u⁻¹ hv' f j

/-- diamond 逆作用在最高阶矩 `j = m` 上恰为 `u^m`（论文 §2.3.1）。 -/
theorem momentMap_permAct_symm_top (m : ℕ) (v : P → k) (σ : Equiv.Perm P) (u : kˣ)
    (hv : ∀ x, v (σ x) = (u : k) * v x) (f : P → k) :
    momentMap m v (permAct σ.symm f) ⟨m, Nat.lt_succ_self m⟩ =
      (u : k) ^ m * momentMap m v f ⟨m, Nat.lt_succ_self m⟩ := by
  simpa using momentMap_permAct_symm m v σ u hv f ⟨m, Nat.lt_succ_self m⟩

end Moment

/-! ## 2. 逐个同源核的 Hecke 等变与 p 处算子关系 -/

section Hecke

variable {k P : Type*} [Field k] [Fintype P] [DecidableEq P]

/-- 同源核上的 Hecke 算子（逐核 `T a` 与 p 处 `U`），以及矩映射等变接口。
算术构造（同源核和 Hecke 作用的具体来源）作为带参数数据给出。 -/
structure HeckeMomentData (k : Type*) [Field k] (P : Type*) [Fintype P] [DecidableEq P]
    (Kel : Type*) [Fintype Kel] [DecidableEq Kel] (m : ℕ) (v : P → k) where
  T : Kel → (P → k) →ₗ[k] (P → k)
  U : (P → k) →ₗ[k] (P → k)
  /-- 有理素数 `p`：一级对应在 `p` 处对 `p+1` 个阶 `p` 的同源核求和。 -/
  p : ℕ
  /-- 阶 `p` 的同源核恰有 `p + 1` 个（论文 §2.3.1）。 -/
  card_kernels : Fintype.card Kel = p + 1
  /-- Vandermonde 满射所需的 `m < p - 1`。 -/
  m_lt_p : m < p - 1
  /-- 含标记点 `P` 的那个核。 -/
  markedKernel : Kel
  /-- 含标记点的核贡献零（`m > 0`）。 -/
  markedKernel_zero : (momentMap m v).comp (T markedKernel) = 0
  /-- 其余 `p` 个核之和给出 `U_p`。 -/
  Up_relation : U = ∑ a ∈ Finset.univ.erase markedKernel, T a
  /-- 逐个同源核上的矩等变：存在目标侧线性算子使图交换。 -/
  T_equiv : ∀ a : Kel, ∃ Ta : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k),
    Ta.comp (momentMap m v) = (momentMap m v).comp (T a)
  /-- p 处算子的矩等变，给出 `U_p` 关系。 -/
  U_equiv : ∃ Up : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k),
    Up.comp (momentMap m v) = (momentMap m v).comp U

namespace HeckeMomentData

variable {Kel : Type*} [Fintype Kel] [DecidableEq Kel] {m : ℕ} {v : P → k}
  (H : HeckeMomentData k P Kel m v)

/-- 矩目标的维数 `m + 1` 严格小于 `p`：由 `m < p - 1` 与 `p+1` 个同源核
    的计数给出的相容性条件（§2.3.1），把 `m_lt_p` 接入实际推导。 -/
theorem moment_target_dim_lt_p : m + 1 < H.p := by
  have h := H.m_lt_p
  omega

/-- 除去含标记点的核后恰剩 `p` 个同源核。 -/
theorem kernel_count_eq_p : (Finset.univ.erase H.markedKernel).card = H.p := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have h := H.card_kernels
  omega

/-- `U_p` 的矩等变由其余 `p` 个核的矩等变给出：含标记点的核贡献零。 -/
theorem U_moment_eq_sum_kernels :
    (momentMap m v).comp H.U =
      ∑ a ∈ Finset.univ.erase H.markedKernel, (momentMap m v).comp (H.T a) := by
  rw [H.Up_relation]
  apply LinearMap.ext
  intro f
  simp [LinearMap.comp_apply]

/-- 含标记点核的矩映射贡献为零，故全部 `p+1` 个核的矩等变之和
与 `U_p` 的矩等变一致。 -/
theorem U_moment_eq_sum_all_kernels :
    (momentMap m v).comp H.U = ∑ a : Kel, (momentMap m v).comp (H.T a) := by
  rw [H.U_moment_eq_sum_kernels, ← Finset.sum_erase_add _ _ (Finset.mem_univ H.markedKernel)]
  rw [H.markedKernel_zero, add_zero]

/-- 逐核等变的存在量词取出的目标侧算子；这是 `T_equiv` 的具体化。 -/
noncomputable def Ta_of_T_equiv (a : Kel) :
    (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k) :=
  Classical.choose (H.T_equiv a)

lemma Ta_of_T_equiv_spec (a : Kel) :
    (H.Ta_of_T_equiv a).comp (momentMap m v) = (momentMap m v).comp (H.T a) :=
  Classical.choose_spec (H.T_equiv a)

/-- 由其余 `p` 个核的诱导算子求和构造 `U_p` 的目标侧算子。 -/
noncomputable def Up_of_T_equiv :
    (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k) :=
  ∑ a ∈ Finset.univ.erase H.markedKernel, H.Ta_of_T_equiv a

/-- `U_equiv` 不是独立前提：由 `T_equiv`、`Up_relation` 与
    `markedKernel_zero` 实际构造目标侧 `U_p` 算子并证明等变性。
    这把「全体 Hecke 算子相容性」中 p 处的存在量词消去。 -/
theorem U_equiv_of_T_equiv :
    ∃ Up : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k),
      Up.comp (momentMap m v) = (momentMap m v).comp H.U := by
  refine ⟨H.Up_of_T_equiv, ?_⟩
  apply LinearMap.ext
  intro f
  have hU := LinearMap.congr_fun H.U_moment_eq_sum_kernels f
  rw [LinearMap.comp_apply, hU]
  change (∑ a ∈ Finset.univ.erase H.markedKernel, H.Ta_of_T_equiv a)
      ((momentMap m v) f) =
    (∑ a ∈ Finset.univ.erase H.markedKernel, (momentMap m v).comp (H.T a)) f
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro a ha
  exact LinearMap.congr_fun (H.Ta_of_T_equiv_spec a) f

/-- 含标记点核的诱导算子在矩像上为零：逐核等变与 `markedKernel_zero`
    一起消去第 `p+1` 个核。 -/
theorem Ta_marked_zero_on_moment_image (f : P → k) :
    (H.Ta_of_T_equiv H.markedKernel) (momentMap m v f) = 0 := by
  have h := LinearMap.congr_fun (H.Ta_of_T_equiv_spec H.markedKernel) f
  have h0 := LinearMap.congr_fun H.markedKernel_zero f
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using h.trans h0

/-- 由矩映射满射推出诱导同源算子的唯一性。 -/
theorem induced_T_unique (hM : Function.Surjective (momentMap m v)) {a : Kel}
    {F G : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k)}
    (hF : F.comp (momentMap m v) = (momentMap m v).comp (H.T a))
    (hG : G.comp (momentMap m v) = (momentMap m v).comp (H.T a)) : F = G := by
  apply LinearMap.ext
  intro y
  obtain ⟨f, rfl⟩ := hM y
  exact congrArg (fun L : (P → k) →ₗ[k] (Fin (m + 1) → k) => L f) (hF.trans hG.symm)

/-- 由矩映射满射推出 p 处诱导算子的唯一性。 -/
theorem induced_U_unique (hM : Function.Surjective (momentMap m v))
    {F G : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k)}
    (hF : F.comp (momentMap m v) = (momentMap m v).comp H.U)
    (hG : G.comp (momentMap m v) = (momentMap m v).comp H.U) : F = G := by
  apply LinearMap.ext
  intro y
  obtain ⟨f, rfl⟩ := hM y
  exact congrArg (fun L : (P → k) →ₗ[k] (Fin (m + 1) → k) => L f) (hF.trans hG.symm)

/-- Hecke 关系从置换层传递到矩目标：若 `f₁.comp f₂ = g₁.comp g₂`，
且两侧均与矩映射等变，则诱导算子满足同一关系。 -/
theorem transfer_relation (hM : Function.Surjective (momentMap m v))
    {f₁ f₂ g₁ g₂ : (P → k) →ₗ[k] (P → k)}
    {F₁ F₂ G₁ G₂ : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k)}
    (h₁ : F₁.comp (momentMap m v) = (momentMap m v).comp f₁)
    (h₂ : F₂.comp (momentMap m v) = (momentMap m v).comp f₂)
    (g₁' : G₁.comp (momentMap m v) = (momentMap m v).comp g₁)
    (g₂' : G₂.comp (momentMap m v) = (momentMap m v).comp g₂)
    (hrel : f₁.comp f₂ = g₁.comp g₂) :
    F₁.comp F₂ = G₁.comp G₂ := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hM y
  have hleft : (F₁.comp F₂) (momentMap m v x) =
      (momentMap m v) (f₁ (f₂ x)) := by
    change F₁ (F₂ (momentMap m v x)) = (momentMap m v) (f₁ (f₂ x))
    have h2x : F₂ (momentMap m v x) = (momentMap m v) (f₂ x) := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun h₂ x
    have h1x : F₁ (momentMap m v (f₂ x)) = (momentMap m v) (f₁ (f₂ x)) := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun h₁ (f₂ x)
    rw [h2x, h1x]
  have hright : (G₁.comp G₂) (momentMap m v x) =
      (momentMap m v) (g₁ (g₂ x)) := by
    change G₁ (G₂ (momentMap m v x)) = (momentMap m v) (g₁ (g₂ x))
    have h2x : G₂ (momentMap m v x) = (momentMap m v) (g₂ x) := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun g₂' x
    have h1x : G₁ (momentMap m v (g₂ x)) = (momentMap m v) (g₁ (g₂ x)) := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun g₁' (g₂ x)
    rw [h2x, h1x]
  have hrelx : f₁ (f₂ x) = g₁ (g₂ x) := by
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hrel x
  rw [hleft, hright, hrelx]

end HeckeMomentData

end Hecke

/-! ## 3. 上同调满性传递、同调对偶与 diamond 逆作用 -/

section CohomologyTransfer

variable {k V W U : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- 若矩映射与同源核提升的复合满射，则矩映射自身满射（上同调满性传递）。 -/
theorem surjective_of_comp_surjective {M : V →ₗ[k] W} {L : U →ₗ[k] V}
    (h : Function.Surjective (M.comp L)) : Function.Surjective M := by
  intro w
  obtain ⟨u, hu⟩ := h w
  exact ⟨L u, hu⟩

/-- 矩映射满射 ⇒ 对偶映射单射（同调对偶一致性）。 -/
theorem dual_injective_of_moment_surjective {M : V →ₗ[k] W}
    (hM : Function.Surjective M) : Function.Injective M.dualMap :=
  LinearMap.dualMap_injective_of_surjective hM

end CohomologyTransfer

end Harder
