import Harder.Algebra.WeightProjection.Localization
import Mathlib.Data.Matrix.Mul

/-!
# Z01 · 逐权正合

核心引理 `exists_homogeneous_weight_preimage`：设 `f : M → N`、`g : N → P` 是 `R`-线性映射，
`g ∘ f = 0` 且在 `N` 处正合；两端的投影族幂等，`f`、`g` 都与投影交换。若 `z ∈ ker g`，
则 `z` 的权 `γ` 分量仍是循环，并且是某个权 `γ` 元素（被 `pM γ` 固定）的 `f`-像。
这正是"循环的一个原像经投影仍是原像"。

本文件把它实例化到两类自由模：

* `Fin n → MvPowerSeries ι R`，投影逐分量作用（`projVec`），微分为权 `κ` 的齐次矩阵
  （`IsHomogeneousWeightMatrix`）：`pr_γ (C *ᵥ x) = C *ᵥ pr_{γ - κ} x`，于是核中权 `γ` 分量
  有权 `γ - κ` 的齐次原像（`exists_homogeneous_preimage_vec`）。
* `Fin n → Localization S`（`projLocVec`），微分为分子齐次的矩阵
  （`IsHomogeneousLocalizationMatrix`），结论相同（`exists_homogeneous_preimage_locVec`）。
-/

open scoped BigOperators
open Matrix

namespace Harder

variable {ι Γ R : Type*} [Fintype ι] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]

/-! ### 核心引理 -/

omit [AddCommGroup Γ] [DecidableEq Γ] in
/-- 与投影交换的线性映射把循环映为循环。 -/
lemma map_proj_cycle {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {g : M →ₗ[R] N} (pM : Γ → (M →ₗ[R] M)) (pN : Γ → (N →ₗ[R] N))
    (hg : ∀ γ x, g (pM γ x) = pN γ (g x)) (x : M) (hx : g x = 0) (γ : Γ) :
    g (pM γ x) = 0 := by
  rw [hg, hx, map_zero]

omit [AddCommGroup Γ] [DecidableEq Γ] in
/-- 核心：在中间模处正合，投影幂等且 `f`、`g` 与投影交换，则循环的权 `γ` 分量
是某个权 `γ` 元素的 `f`-像。 -/
lemma exists_homogeneous_weight_preimage {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hexact : ∀ z, g z = 0 → ∃ y, f y = z)
    (pM : Γ → (M →ₗ[R] M)) (pN : Γ → (N →ₗ[R] N)) (pP : Γ → (P →ₗ[R] P))
    (hMidem : ∀ γ y, pM γ (pM γ y) = pM γ y) (hNidem : ∀ γ z, pN γ (pN γ z) = pN γ z)
    (hf : ∀ γ y, f (pM γ y) = pN γ (f y)) (hg : ∀ γ x, g (pN γ x) = pP γ (g x))
    (z : N) (hz : g z = 0) (γ : Γ) :
    ∃ y, pM γ y = y ∧ f y = pN γ z := by
  have hcycle : g (pN γ z) = 0 := by rw [hg, hz, map_zero]
  obtain ⟨y₀, hy₀⟩ := hexact _ hcycle
  refine ⟨pM γ y₀, hMidem γ y₀, ?_⟩
  rw [hf, hy₀, hNidem]

omit [AddCommGroup Γ] [DecidableEq Γ] in
/-- 不要求原像齐次的版本：循环的权 `γ` 分量有原像。 -/
lemma exists_weight_preimage {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hexact : ∀ z, g z = 0 → ∃ y, f y = z) (pN : Γ → (N →ₗ[R] N)) (pP : Γ → (P →ₗ[R] P))
    (hg : ∀ γ x, g (pN γ x) = pP γ (g x)) (z : N) (hz : g z = 0) (γ : Γ) :
    ∃ y, f y = pN γ z :=
  hexact _ (map_proj_cycle pN pP hg z hz γ)

/-! ### 幂级数自由模与齐次矩阵 -/

/-- 有限秩自由模 `Fin n → MvPowerSeries ι R` 上的逐权投影（逐分量）。 -/
def projVec (χ : ι → Γ) (γ : Γ) {n : ℕ} (x : Fin n → MvPowerSeries ι R) :
    Fin n → MvPowerSeries ι R :=
  fun k => projWeight χ γ (x k)

@[simp] lemma projVec_apply (χ : ι → Γ) (γ : Γ) {n : ℕ} (x : Fin n → MvPowerSeries ι R)
    (k : Fin n) : projVec χ γ x k = projWeight χ γ (x k) :=
  rfl

@[simp] lemma projVec_idem (χ : ι → Γ) (γ : Γ) {n : ℕ} (x : Fin n → MvPowerSeries ι R) :
    projVec χ γ (projVec χ γ x) = projVec χ γ x := by
  funext k
  exact projWeight_idem χ γ (x k)

@[simp] lemma projVec_zero (χ : ι → Γ) (γ : Γ) {n : ℕ} : projVec χ γ (0 : Fin n → MvPowerSeries ι R) = 0 := by
  funext k
  simp

/-- 权 `κ` 的齐次矩阵：每个元素齐次且权为 `κ`。 -/
def IsHomogeneousWeightMatrix (χ : ι → Γ) (κ : Γ) {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (MvPowerSeries ι R)) : Prop :=
  ∀ i j, IsHomogeneousWeight χ κ (C i j)

lemma projVec_mulVec {m n : ℕ} (χ : ι → Γ) (κ : Γ) (C : Matrix (Fin m) (Fin n) (MvPowerSeries ι R))
    (x : Fin n → MvPowerSeries ι R) (hC : IsHomogeneousWeightMatrix χ κ C) (γ : Γ) :
    projVec χ γ (C *ᵥ x) = C *ᵥ projVec χ (γ - κ) x := by
  classical
  funext i
  have happly : ∀ (v : Fin n → MvPowerSeries ι R), (C *ᵥ v) i = ∑ j, C i j * v j := by
    intro v
    simp [Matrix.mulVec_apply, dotProduct]
  simp only [projVec, happly, projWeight_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact projWeight_mul_left χ (C i j) (x j) γ (hC i j)

/-- 齐次矩阵把循环映为循环：`C *ᵥ z = 0` 蕴含 `C *ᵥ pr_γ z = 0`。 -/
lemma mulVec_projVec_eq_zero {m n : ℕ} (χ : ι → Γ) (κ : Γ) (C : Matrix (Fin m) (Fin n) (MvPowerSeries ι R))
    (hC : IsHomogeneousWeightMatrix χ κ C) (z : Fin n → MvPowerSeries ι R) (hz : C *ᵥ z = 0)
    (γ : Γ) : C *ᵥ projVec χ γ z = 0 := by
  have h := projVec_mulVec χ κ C z hC (γ + κ)
  rw [hz, add_sub_cancel_right] at h
  simpa using h.symm

/-- 逐权正合（自由模版）：`B`（权 `κ`）、`C`（权 `μ`）为齐次矩阵，`ker C = range B`，
则 `C` 的核中权 `γ` 分量有权 `γ - κ` 的齐次 `B`-原像。 -/
lemma exists_homogeneous_preimage_vec {m n k : ℕ}
    (B : Matrix (Fin n) (Fin k) (MvPowerSeries ι R)) (C : Matrix (Fin m) (Fin n) (MvPowerSeries ι R))
    (hB : IsHomogeneousWeightMatrix χ κ B) (hC : IsHomogeneousWeightMatrix χ μ C)
    (hexact : ∀ z : Fin n → MvPowerSeries ι R, C *ᵥ z = 0 → ∃ y, B *ᵥ y = z)
    (z : Fin n → MvPowerSeries ι R) (hz : C *ᵥ z = 0) (γ : Γ) :
    ∃ y, projVec χ (γ - κ) y = y ∧ B *ᵥ y = projVec χ γ z := by
  obtain ⟨y, hy⟩ := hexact (projVec χ γ z) (mulVec_projVec_eq_zero χ μ C hC z hz γ)
  refine ⟨projVec χ (γ - κ) y, projVec_idem χ (γ - κ) y, ?_⟩
  rw [← projVec_mulVec χ κ B y hB γ, hy]
  exact projVec_idem χ γ z

/-- 线性映射版：齐次矩阵给出的乘法与投影交换（权移 `κ`）。 -/
lemma toLin_mulVec_projVec {m n : ℕ} (χ : ι → Γ) (κ : Γ) (C : Matrix (Fin m) (Fin n) (MvPowerSeries ι R))
    (hC : IsHomogeneousWeightMatrix χ κ C) (x : Fin n → MvPowerSeries ι R) (γ : Γ) :
    projVec χ (γ + κ) (C *ᵥ x) = C *ᵥ projVec χ γ x := by
  have h := projVec_mulVec χ κ C x hC (γ + κ)
  rwa [add_sub_cancel_right] at h

/-! ### 局部化自由模 -/

/-- 局部化中的齐次元素：可写成 `g / s` 且 `g` 齐次权 `κ + σ s`。 -/
def IsHomogeneousLocalizationWeight (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (κ : Γ) (x : Localization S) : Prop :=
  ∃ (g : MvPowerSeries ι R) (s : S), x = Localization.mk g s ∧ IsHomogeneousWeight χ (κ + σ s) g

/-- 齐次元素乘法的权移。 -/
lemma projLocalization_mul_homogeneous (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) {κ : Γ} {c : Localization S}
    (hc : IsHomogeneousLocalizationWeight χ S σ κ c) (y : Localization S) (γ : Γ) :
    projLocalization χ γ S σ hσ hmul (c * y) = c * projLocalization χ (γ - κ) S σ hσ hmul y := by
  obtain ⟨g, s, rfl, hg⟩ := hc
  refine Localization.induction_on y (fun p => ?_)
  obtain ⟨h, t⟩ := p
  show projLocalization χ γ S σ hσ hmul (Localization.mk g s * Localization.mk h t) =
    Localization.mk g s * projLocalization χ (γ - κ) S σ hσ hmul (Localization.mk h t)
  rw [Localization.mk_mul, projLocalization_mk, hmul s t, projWeight_mul_left χ g h _ hg]
  have e : γ + (σ s + σ t) - (κ + σ s) = γ - κ + σ t := by abel
  rw [e, projLocalization_mk, ← Localization.mk_mul]

/-- 有限秩自由模 `Fin n → Localization S` 上的逐权投影（逐分量）。 -/
noncomputable def projLocVec (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) {n : ℕ} (x : Fin n → Localization S) :
    Fin n → Localization S :=
  fun k => projLocalization χ γ S σ hσ hmul (x k)

@[simp] lemma projLocVec_apply (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) {n : ℕ} (x : Fin n → Localization S) (k : Fin n) :
    projLocVec χ γ S σ hσ hmul x k = projLocalization χ γ S σ hσ hmul (x k) :=
  rfl

@[simp] lemma projLocVec_idem (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) {n : ℕ} (x : Fin n → Localization S) :
    projLocVec χ γ S σ hσ hmul (projLocVec χ γ S σ hσ hmul x) = projLocVec χ γ S σ hσ hmul x := by
  funext k
  exact projLocalization_idem χ γ S σ hσ hmul (x k)

@[simp] lemma projLocVec_zero (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) {n : ℕ} :
    projLocVec χ γ S σ hσ hmul (0 : Fin n → Localization S) = 0 := by
  funext k
  simp

/-- 权 `κ` 的齐次局部化矩阵：每个元素是权 `κ` 的齐次局部化元素。 -/
def IsHomogeneousLocalizationMatrix (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (κ : Γ) {m n : ℕ} (C : Matrix (Fin m) (Fin n) (Localization S)) : Prop :=
  ∀ i j, IsHomogeneousLocalizationWeight χ S σ κ (C i j)

lemma projLocVec_mulVec {m n : ℕ} (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (κ : Γ)
    (C : Matrix (Fin m) (Fin n) (Localization S)) (x : Fin n → Localization S)
    (hC : IsHomogeneousLocalizationMatrix χ S σ κ C) (γ : Γ) :
    projLocVec χ γ S σ hσ hmul (C *ᵥ x) = C *ᵥ projLocVec χ (γ - κ) S σ hσ hmul x := by
  classical
  funext i
  have happly : ∀ (v : Fin n → Localization S), (C *ᵥ v) i = ∑ j, C i j * v j := by
    intro v
    simp [Matrix.mulVec_apply, dotProduct]
  simp only [projLocVec, happly, projLocalization_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact projLocalization_mul_homogeneous χ S σ hσ hmul (hC i j) (x j) γ

/-- 齐次局部化矩阵把循环映为循环。 -/
lemma mulVec_projLocVec_eq_zero {m n : ℕ} (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (κ : Γ)
    (C : Matrix (Fin m) (Fin n) (Localization S))
    (hC : IsHomogeneousLocalizationMatrix χ S σ κ C) (z : Fin n → Localization S)
    (hz : C *ᵥ z = 0) (γ : Γ) : C *ᵥ projLocVec χ γ S σ hσ hmul z = 0 := by
  have h := projLocVec_mulVec χ S σ hσ hmul κ C z hC (γ + κ)
  rw [hz, add_sub_cancel_right] at h
  simpa using h.symm

/-- 逐权正合（局部化自由模版）。 -/
lemma exists_homogeneous_preimage_locVec {m n k : ℕ}
    (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (κ μ : Γ)
    (B : Matrix (Fin n) (Fin k) (Localization S)) (C : Matrix (Fin m) (Fin n) (Localization S))
    (hB : IsHomogeneousLocalizationMatrix χ S σ κ B)
    (hC : IsHomogeneousLocalizationMatrix χ S σ μ C)
    (hexact : ∀ z : Fin n → Localization S, C *ᵥ z = 0 → ∃ y, B *ᵥ y = z)
    (z : Fin n → Localization S) (hz : C *ᵥ z = 0) (γ : Γ) :
    ∃ y, projLocVec χ (γ - κ) S σ hσ hmul y = y ∧ B *ᵥ y = projLocVec χ γ S σ hσ hmul z := by
  obtain ⟨y, hy⟩ := hexact (projLocVec χ γ S σ hσ hmul z)
    (mulVec_projLocVec_eq_zero χ S σ hσ hmul μ C hC z hz γ)
  refine ⟨projLocVec χ (γ - κ) S σ hσ hmul y, projLocVec_idem χ (γ - κ) S σ hσ hmul y, ?_⟩
  rw [← projLocVec_mulVec χ S σ hσ hmul κ B y hB γ, hy]
  exact projLocVec_idem χ γ S σ hσ hmul z

/-- 线性映射版：齐次局部化矩阵给出的乘法与投影交换（权移 `κ`）。 -/
lemma toLin_mulVec_projLocVec {m n : ℕ} (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (κ : Γ)
    (C : Matrix (Fin m) (Fin n) (Localization S)) (x : Fin n → Localization S)
    (hC : IsHomogeneousLocalizationMatrix χ S σ κ C) (γ : Γ) :
    projLocVec χ (γ + κ) S σ hσ hmul (C *ᵥ x) = C *ᵥ projLocVec χ γ S σ hσ hmul x := by
  have h := projLocVec_mulVec χ S σ hσ hmul κ C x hC (γ + κ)
  rwa [add_sub_cancel_right] at h

end Harder
