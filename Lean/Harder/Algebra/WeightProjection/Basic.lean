import Mathlib.Tactic
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Z01 · 完备幂级数环上的逐权投影：基础部分

设 `ι` 为有限变量集，`Γ` 为加法群（应用中取 `ℤ` 或 `ℤ × ℤ`），`χ : ι → Γ` 为带符号的权表，
`R` 为交换环（允许零因子）。`MvPowerSeries ι R` 的系数由单项式 `d : ι →₀ ℕ` 索引，其权为
`Harder.monoWeight χ d = ∑ i, d i • χ i`。逐权投影 `Harder.projWeight χ γ` 逐系数保留权为 `γ`
的单项式。

本文件证明：

* 投影幂等、两两正交、线性，且按所有权检测相等（`projWeight_idem`、`projWeight_orthogonal`、
  `eq_of_projWeight_eq`）；
* 齐次性 `IsHomogeneousWeight` 与 `projWeight χ δ f = f` 等价，齐次元素对乘法封闭且权相加；
* 齐次因子的卷积权移 `projWeight_mul_left`：`f` 齐次权 `δ` 时
  `pr_γ (f * g) = f * pr_{γ - δ} g`。对固定单项式 `d`，`Finsupp.antidiagonal d` 有限，
  故 `MvPowerSeries.coeff_mul` 的和只有有限多项。

注意：这里**不**断言完备环是其各权子空间的代数直和——所有权 `γ` 上的无限和没有定义，
`projWeight` 只按系数定义。
-/

open scoped BigOperators

namespace Harder

variable {ι Γ R : Type*} [Fintype ι] [AddCommGroup Γ] [CommRing R]

/-! ### 单项式的权 -/

/-- 单项式 `d : ι →₀ ℕ` 关于权表 `χ : ι → Γ` 的权 `∑ i, d i • χ i`；允许 `χ i` 为负。 -/
def monoWeight (χ : ι → Γ) (d : ι →₀ ℕ) : Γ := ∑ i, d i • χ i

@[simp] lemma monoWeight_zero (χ : ι → Γ) : monoWeight χ 0 = 0 := by
  simp [monoWeight]

lemma monoWeight_add (χ : ι → Γ) (d e : ι →₀ ℕ) :
    monoWeight χ (d + e) = monoWeight χ d + monoWeight χ e := by
  simp [monoWeight, Finset.sum_add_distrib, add_smul]

lemma monoWeight_single (χ : ι → Γ) (i : ι) (n : ℕ) :
    monoWeight χ (Finsupp.single i n) = n • χ i := by
  classical
  simp only [monoWeight]
  calc ∑ j, Finsupp.single i n j • χ j = Finsupp.single i n i • χ i :=
        Finset.sum_eq_single (M := Γ) i (fun j _ hj => by simp [hj])
          (fun h => absurd (Finset.mem_univ i) h)
    _ = n • χ i := by simp

lemma monoWeight_nsmul (χ : ι → Γ) (d : ι →₀ ℕ) (n : ℕ) :
    monoWeight χ (n • d) = n • monoWeight χ d := by
  simp [monoWeight, Finset.smul_sum, mul_smul]

/-! ### 逐权投影 -/

section Proj

variable [DecidableEq Γ]

/-- 逐权投影：按每个单项式的权逐系数保留权为 `γ` 的项。 -/
def projWeight (χ : ι → Γ) (γ : Γ) (f : MvPowerSeries ι R) : MvPowerSeries ι R :=
  fun d => if monoWeight χ d = γ then f d else 0

lemma coeff_projWeight (χ : ι → Γ) (γ : Γ) (f : MvPowerSeries ι R) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (projWeight χ γ f) = if monoWeight χ d = γ then MvPowerSeries.coeff d f else 0 :=
  rfl

@[simp] lemma projWeight_zero (χ : ι → Γ) (γ : Γ) : projWeight χ γ (0 : MvPowerSeries ι R) = 0 := by
  ext d
  rw [coeff_projWeight]
  simp

@[simp] lemma projWeight_idem (χ : ι → Γ) (γ : Γ) (f : MvPowerSeries ι R) :
    projWeight χ γ (projWeight χ γ f) = projWeight χ γ f := by
  ext d
  by_cases h : monoWeight χ d = γ <;> simp [coeff_projWeight, h]

lemma projWeight_orthogonal (χ : ι → Γ) {γ δ : Γ} (h : γ ≠ δ) (f : MvPowerSeries ι R) :
    projWeight χ γ (projWeight χ δ f) = 0 := by
  ext d
  simp only [MvPowerSeries.coeff_zero]
  rw [coeff_projWeight, coeff_projWeight]
  by_cases hd : monoWeight χ d = γ
  · rw [ite_eq_left hd, ite_eq_right (fun he => h (hd.symm.trans he))]
  · rw [ite_eq_right hd]

@[simp] lemma projWeight_add (χ : ι → Γ) (γ : Γ) (f g : MvPowerSeries ι R) :
    projWeight χ γ (f + g) = projWeight χ γ f + projWeight χ γ g := by
  ext d
  by_cases h : monoWeight χ d = γ <;> simp [coeff_projWeight, h]

@[simp] lemma projWeight_neg (χ : ι → Γ) (γ : Γ) (f : MvPowerSeries ι R) :
    projWeight χ γ (-f) = -projWeight χ γ f := by
  ext d
  by_cases h : monoWeight χ d = γ <;> simp [coeff_projWeight, h]

lemma projWeight_sub (χ : ι → Γ) (γ : Γ) (f g : MvPowerSeries ι R) :
    projWeight χ γ (f - g) = projWeight χ γ f - projWeight χ γ g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, projWeight_add, projWeight_neg]

lemma projWeight_smul (χ : ι → Γ) (γ : Γ) (c : R) (f : MvPowerSeries ι R) :
    projWeight χ γ (c • f) = c • projWeight χ γ f := by
  ext d
  by_cases h : monoWeight χ d = γ <;> simp [coeff_projWeight, h]

/-- 逐权投影作为 `R`-线性自同态。 -/
def projWeightLinearMap (χ : ι → Γ) (γ : Γ) : MvPowerSeries ι R →ₗ[R] MvPowerSeries ι R where
  toFun := projWeight χ γ
  map_add' _ _ := projWeight_add _ _ _ _
  map_smul' _ _ := projWeight_smul _ _ _ _

@[simp] lemma projWeightLinearMap_apply (χ : ι → Γ) (γ : Γ) (f : MvPowerSeries ι R) :
    projWeightLinearMap χ γ f = projWeight χ γ f :=
  rfl

lemma projWeight_sum (χ : ι → Γ) (γ : Γ) {α : Type*} (s : Finset α) (f : α → MvPowerSeries ι R) :
    projWeight χ γ (∑ a ∈ s, f a) = ∑ a ∈ s, projWeight χ γ (f a) :=
  map_sum (projWeightLinearMap χ γ) f s

lemma projWeight_C_mul (χ : ι → Γ) (γ : Γ) (c : R) (f : MvPowerSeries ι R) :
    projWeight χ γ (MvPowerSeries.C c * f) = MvPowerSeries.C c * projWeight χ γ f := by
  rw [← MvPowerSeries.smul_eq_C_mul, projWeight_smul, MvPowerSeries.smul_eq_C_mul]

/-- 按权检测相等：所有权上的投影都相同，则原级数相同。 -/
lemma eq_of_projWeight_eq (χ : ι → Γ) {f g : MvPowerSeries ι R}
    (h : ∀ γ, projWeight χ γ f = projWeight χ γ g) : f = g := by
  ext d
  have hd := MvPowerSeries.ext_iff.mp (h (monoWeight χ d)) d
  rw [coeff_projWeight, coeff_projWeight, ite_eq_left rfl, ite_eq_left rfl] at hd
  exact hd

lemma projWeight_injective_iff (χ : ι → Γ) {f g : MvPowerSeries ι R} :
    f = g ↔ ∀ γ, projWeight χ γ f = projWeight χ γ g :=
  ⟨fun h γ => by rw [h], eq_of_projWeight_eq χ⟩

end Proj

/-! ### 齐次元素 -/

/-- `f` 齐次且权为 `δ`：所有系数非零的单项式的权都等于 `δ`。 -/
def IsHomogeneousWeight (χ : ι → Γ) (δ : Γ) (f : MvPowerSeries ι R) : Prop :=
  ∀ d, monoWeight χ d ≠ δ → MvPowerSeries.coeff d f = 0

namespace IsHomogeneousWeight

variable {χ : ι → Γ} {δ ε : Γ} {f g : MvPowerSeries ι R}

@[simp] lemma zero : IsHomogeneousWeight χ δ (0 : MvPowerSeries ι R) := fun _ _ => rfl

lemma add (hf : IsHomogeneousWeight χ δ f) (hg : IsHomogeneousWeight χ δ g) :
    IsHomogeneousWeight χ δ (f + g) := by
  intro d hd
  rw [map_add, hf d hd, hg d hd, add_zero]

lemma neg (hf : IsHomogeneousWeight χ δ f) : IsHomogeneousWeight χ δ (-f) := by
  intro d hd
  rw [map_neg, hf d hd, neg_zero]

lemma sub (hf : IsHomogeneousWeight χ δ f) (hg : IsHomogeneousWeight χ δ g) :
    IsHomogeneousWeight χ δ (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma smul (c : R) (hf : IsHomogeneousWeight χ δ f) : IsHomogeneousWeight χ δ (c • f) := by
  intro d hd
  rw [MvPowerSeries.coeff_smul, hf d hd, mul_zero]

section DecEq

variable [DecidableEq ι]

lemma one : IsHomogeneousWeight χ 0 (1 : MvPowerSeries ι R) := by
  intro d hd
  rw [MvPowerSeries.coeff_one]
  by_cases h : d = 0
  · exact absurd h (fun hc => hd (by rw [hc]; simp))
  · rw [ite_eq_right h]

lemma C (c : R) : IsHomogeneousWeight χ 0 (MvPowerSeries.C c) := by
  intro d hd
  rw [MvPowerSeries.coeff_C]
  by_cases h : d = 0
  · exact absurd h (fun hc => hd (by rw [hc]; simp))
  · rw [ite_eq_right h]

lemma X (i : ι) : IsHomogeneousWeight χ (χ i) (MvPowerSeries.X i : MvPowerSeries ι R) := by
  intro d hd
  rw [MvPowerSeries.coeff_X]
  by_cases h : d = Finsupp.single i 1
  · exact absurd h (fun hc => hd (by rw [hc, monoWeight_single, one_nsmul]))
  · rw [ite_eq_right h]

lemma monomial (d : ι →₀ ℕ) (a : R) :
    IsHomogeneousWeight χ (monoWeight χ d) (MvPowerSeries.monomial d a) := by
  intro e he
  rw [MvPowerSeries.coeff_monomial]
  by_cases h : e = d
  · exact absurd h (fun hc => he (by rw [← hc]))
  · rw [ite_eq_right h]

/-- 变量 `X i` 的 `n` 次幂齐次，权为 `n • χ i`。 -/
lemma X_pow (i : ι) (n : ℕ) :
    IsHomogeneousWeight χ (n • χ i) ((MvPowerSeries.X i : MvPowerSeries ι R) ^ n) := by
  rw [MvPowerSeries.X_pow_eq (σ := ι) (R := R) i n]
  simpa [monoWeight_single] using monomial (Finsupp.single i n) (1 : R)

end DecEq

/-- 齐次元素的乘积齐次，权相加。 -/
lemma mul (hf : IsHomogeneousWeight χ δ f) (hg : IsHomogeneousWeight χ ε g) :
    IsHomogeneousWeight χ (δ + ε) (f * g) := by
  intro d hd
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  by_cases h1 : monoWeight χ p.1 = δ
  · by_cases h2 : monoWeight χ p.2 = ε
    · exact absurd (by rw [← hp', monoWeight_add, h1, h2]) hd
    · rw [hg p.2 h2, mul_zero]
  · rw [hf p.1 h1, zero_mul]

/-- 非零齐次元素的权唯一。 -/
lemma eq_weight_or_eq_zero (hf : IsHomogeneousWeight χ δ f) (hg : IsHomogeneousWeight χ ε g)
    (h : f = g) : δ = ε ∨ f = 0 := by
  by_cases hf0 : f = 0
  · exact Or.inr hf0
  · left
    obtain ⟨d, hd⟩ := MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f |>.mp hf0
    have key : monoWeight χ d = δ := by
      by_contra hc
      exact hd (hf d hc)
    have key2 : monoWeight χ d = ε := by
      by_contra hc
      apply hd
      rw [MvPowerSeries.ext_iff.mp h d]
      exact hg d hc
    exact key.symm.trans key2

end IsHomogeneousWeight

/-! ### 齐次性与投影、齐次因子的卷积权移 -/

section Homog

variable [DecidableEq Γ]

lemma isHomogeneousWeight_iff_projWeight {χ : ι → Γ} {δ : Γ} {f : MvPowerSeries ι R} :
    IsHomogeneousWeight χ δ f ↔ projWeight χ δ f = f := by
  constructor
  · intro h
    ext d
    rw [coeff_projWeight]
    by_cases hd : monoWeight χ d = δ
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd, h d hd]
  · intro h d hd
    have hh := MvPowerSeries.ext_iff.mp h d
    rw [coeff_projWeight, ite_eq_right hd] at hh
    exact hh.symm

/-- 齐次因子的卷积权移：`f` 齐次权 `δ` 时 `pr_γ (f * g) = f * pr_{γ - δ} g`。 -/
lemma projWeight_mul_left (χ : ι → Γ) {δ : Γ} (f g : MvPowerSeries ι R) (γ : Γ)
    (hf : IsHomogeneousWeight χ δ f) :
    projWeight χ γ (f * g) = f * projWeight χ (γ - δ) g := by
  classical
  ext d
  rw [coeff_projWeight]
  by_cases hd : monoWeight χ d = γ
  · rw [ite_eq_left hd, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    have hw : monoWeight χ p.1 + monoWeight χ p.2 = γ := by rw [← monoWeight_add, hp', hd]
    by_cases h1 : monoWeight χ p.1 = δ
    · have h2 : monoWeight χ p.2 = γ - δ := by
        rw [h1] at hw
        exact eq_sub_of_add_eq' hw
      rw [coeff_projWeight, ite_eq_left h2]
    · have h2 : monoWeight χ p.2 ≠ γ - δ := by
        intro h2
        apply h1
        rw [h2] at hw
        rw [eq_sub_of_add_eq hw, sub_sub_cancel]
      rw [coeff_projWeight, ite_eq_right h2, hf p.1 h1, mul_zero, zero_mul]
  · rw [ite_eq_right hd, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    rw [coeff_projWeight]
    by_cases h2 : monoWeight χ p.2 = γ - δ
    · have h1 : monoWeight χ p.1 ≠ δ := by
        intro h1
        apply hd
        rw [← hp', monoWeight_add, h1, h2, add_sub_cancel]
      rw [ite_eq_left h2, hf p.1 h1, zero_mul]
    · rw [ite_eq_right h2, mul_zero]

/-- 齐次因子的卷积权移：`g` 齐次权 `ε` 时 `pr_γ (f * g) = pr_{γ - ε} f * g`。 -/
lemma projWeight_mul_right (χ : ι → Γ) {ε : Γ} (f g : MvPowerSeries ι R) (γ : Γ)
    (hg : IsHomogeneousWeight χ ε g) :
    projWeight χ γ (f * g) = projWeight χ (γ - ε) f * g := by
  rw [mul_comm f g, projWeight_mul_left χ g f γ hg, mul_comm g]

end Homog

end Harder
