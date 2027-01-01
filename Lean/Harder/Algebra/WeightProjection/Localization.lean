import Harder.Algebra.WeightProjection.Basic
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero
import Mathlib.RingTheory.Localization.Basic

/-!
# Z01 · 齐次分母局部化上的逐权投影

设 `A = MvPowerSeries ι R`，`S ≤ A` 为分母子幺半群，`σ : S → Γ` 为分母的权函数，满足每个
`s ∈ S` 齐次权 `σ s`，且 `σ` 把乘法转为加法。局部化 `Localization S` 上的逐权投影定义为

`pr_γ (g / s) = pr_{γ + σ s} (g) / s`，

即分子取权 `γ + wt(s)`，分母不变。良定义性（`projLocalization_sound`）用局部化的等值关系
`Localization.r` 证明：若 `c * (s₂ * g₁) = c * (s₁ * g₂)`（`c ∈ S`），两边施以权
`γ + σ s₁ + σ s₂ + σ c` 的投影，齐次因子 `c, s₁, s₂` 用卷积权移移出，恰好得到
`c * (s₂ * pr_{γ+σ s₁} g₁) = c * (s₁ * pr_{γ+σ s₂} g₂)`。全程允许 `R` 有零因子，
`c` 不能消去也不需要。

共同分母（`exists_common_denominator`）：一族元素可写成同一分母 `s`，于是所有权 `γ` 的投影
都保持这个分母，负指数的下界 `σ s` 对所有权一致（`projLocalization_common_denominator`）。
最后给出单项式分母子幺半群 `monomialDenominators` 及其权函数 `monomialWeight`。
-/

open scoped BigOperators

namespace Harder

variable {ι Γ R : Type*} [Fintype ι] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]

/-- 良定义性：局部化等值的两个表示 `(g₁, s₁) ≈ (g₂, s₂)` 给出相同的投影。 -/
lemma projLocalization_sound (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    {g₁ g₂ : MvPowerSeries ι R} {s₁ s₂ : S}
    (h : Localization.r S (g₁, s₁) (g₂, s₂)) :
    Localization.mk (projWeight χ (γ + σ s₁) g₁) s₁ =
      Localization.mk (projWeight χ (γ + σ s₂) g₂) s₂ := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
  refine ⟨c, ?_⟩
  have key := congrArg (projWeight χ (γ + σ s₁ + σ s₂ + σ c)) hc
  rw [projWeight_mul_left χ (c : MvPowerSeries ι R) (s₂ * g₁) _ (hσ c),
    projWeight_mul_left χ (c : MvPowerSeries ι R) (s₁ * g₂) _ (hσ c),
    projWeight_mul_left χ (s₂ : MvPowerSeries ι R) g₁ _ (hσ s₂),
    projWeight_mul_left χ (s₁ : MvPowerSeries ι R) g₂ _ (hσ s₁)] at key
  have e₁ : γ + σ s₁ + σ s₂ + σ c - σ c - σ s₂ = γ + σ s₁ := by abel
  have e₂ : γ + σ s₁ + σ s₂ + σ c - σ c - σ s₁ = γ + σ s₂ := by abel
  rw [e₁, e₂] at key
  exact key

set_option linter.unusedVariables false in
/-- 局部化上的逐权投影：分子取权 `γ + σ s`，分母不变。`hmul` 在定义本身中不出现，
但后续的线性性与权移引理需要它。 -/
noncomputable def projLocalization (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) :
    Localization S → Localization S :=
  fun x => Localization.liftOn x (fun g s => Localization.mk (projWeight χ (γ + σ s) g) s)
    (fun h => projLocalization_sound χ γ S σ hσ h)

@[simp] lemma projLocalization_mk (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (g : MvPowerSeries ι R) (s : S) :
    projLocalization χ γ S σ hσ hmul (Localization.mk g s) =
      Localization.mk (projWeight χ (γ + σ s) g) s :=
  Localization.liftOn_mk _ _ _ _

omit [Fintype ι] [DecidableEq Γ] in
/-- 权函数在单位元处为零。 -/
lemma weightFun_one (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) : σ 1 = 0 := by
  have h := hmul 1 1
  rw [mul_one] at h
  exact add_eq_right.mp h.symm

@[simp] lemma projLocalization_zero (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) :
    projLocalization χ γ S σ hσ hmul 0 = 0 := by
  rw [← Localization.mk_zero (1 : S), projLocalization_mk, weightFun_one S σ hmul, add_zero,
    projWeight_zero]

@[simp] lemma projLocalization_idem (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (x : Localization S) :
    projLocalization χ γ S σ hσ hmul (projLocalization χ γ S σ hσ hmul x) =
      projLocalization χ γ S σ hσ hmul x := by
  refine Localization.induction_on x (fun ⟨g, s⟩ => ?_)
  simp only [projLocalization_mk]
  rw [projWeight_idem]

lemma projLocalization_orthogonal (χ : ι → Γ) {γ δ : Γ} (h : γ ≠ δ)
    (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (x : Localization S) :
    projLocalization χ γ S σ hσ hmul (projLocalization χ δ S σ hσ hmul x) = 0 := by
  refine Localization.induction_on x (fun ⟨g, s⟩ => ?_)
  have hne : γ + σ s ≠ δ + σ s := fun hh => h (add_right_cancel hh)
  simp only [projLocalization_mk]
  rw [projWeight_orthogonal χ hne, Localization.mk_zero]

omit [Fintype ι] in
/-- 每个局部化元素都可写成 `g / s`。 -/
lemma exists_localization_mk (S : Submonoid (MvPowerSeries ι R)) (x : Localization S) :
    ∃ (g : MvPowerSeries ι R) (s : S), x = Localization.mk g s := by
  refine Localization.induction_on x (fun ⟨g, s⟩ => ?_)
  exact ⟨g, s, rfl⟩

@[simp] lemma projLocalization_add (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (x y : Localization S) :
    projLocalization χ γ S σ hσ hmul (x + y) =
      projLocalization χ γ S σ hσ hmul x + projLocalization χ γ S σ hσ hmul y := by
  refine Localization.induction_on₂ x y (fun ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ => ?_)
  simp only [projLocalization_mk, Localization.add_mk, hmul s₁ s₂, projWeight_add,
    projWeight_mul_left χ (s₁ : MvPowerSeries ι R) g₂ _ (hσ s₁),
    projWeight_mul_left χ (s₂ : MvPowerSeries ι R) g₁ _ (hσ s₂)]
  have e₁ : γ + (σ s₁ + σ s₂) - σ s₂ = γ + σ s₁ := by abel
  have e₂ : γ + (σ s₁ + σ s₂) - σ s₁ = γ + σ s₂ := by abel
  rw [e₁, e₂]

lemma projLocalization_smul (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (c : R) (x : Localization S) :
    projLocalization χ γ S σ hσ hmul (c • x) = c • projLocalization χ γ S σ hσ hmul x := by
  refine Localization.induction_on x (fun ⟨g, s⟩ => ?_)
  rw [Localization.smul_mk, projLocalization_mk, projLocalization_mk, projWeight_smul,
    Localization.smul_mk]

/-- 局部化上的逐权投影作为 `R`-线性自同态。 -/
noncomputable def projLocalizationLinearMap (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R))
    (σ : S → Γ) (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) :
    Localization S →ₗ[R] Localization S where
  toFun := projLocalization χ γ S σ hσ hmul
  map_add' := projLocalization_add χ γ S σ hσ hmul
  map_smul' := projLocalization_smul χ γ S σ hσ hmul

@[simp] lemma projLocalizationLinearMap_apply (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R))
    (σ : S → Γ) (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (x : Localization S) :
    projLocalizationLinearMap χ γ S σ hσ hmul x = projLocalization χ γ S σ hσ hmul x :=
  rfl

/-- 局部化上的投影与有限和交换。 -/
lemma projLocalization_sum (χ : ι → Γ) (γ : Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) {α : Type*} (s : Finset α)
    (f : α → Localization S) :
    projLocalization χ γ S σ hσ hmul (∑ a ∈ s, f a) =
      ∑ a ∈ s, projLocalization χ γ S σ hσ hmul (f a) :=
  map_sum (projLocalizationLinearMap χ γ S σ hσ hmul) f s

/-- 用齐次元素 `r`（权 `ρ`）乘局部化的元素，权移 `ρ`。 -/
lemma projLocalization_smul_homogeneous (χ : ι → Γ) (γ ρ : Γ) (S : Submonoid (MvPowerSeries ι R))
    (σ : S → Γ) (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (r : MvPowerSeries ι R)
    (hr : IsHomogeneousWeight χ ρ r) (x : Localization S) :
    projLocalization χ γ S σ hσ hmul (r • x) =
      r • projLocalization χ (γ - ρ) S σ hσ hmul x := by
  refine Localization.induction_on x (fun ⟨g, s⟩ => ?_)
  have hsmul : ∀ (g : MvPowerSeries ι R) (s : S),
      r • (Localization.mk g s : Localization S) = Localization.mk (r * g) s := by
    intro g s
    rw [Algebra.smul_def, show (algebraMap (MvPowerSeries ι R) (Localization S)) r =
      Localization.mk r 1 from rfl, Localization.mk_mul, one_mul]
  rw [hsmul]
  simp only [projLocalization_mk]
  rw [projWeight_mul_left χ r g _ hr, hsmul]
  have e : γ + σ s - ρ = γ - ρ + σ s := by abel
  rw [e]

/-! ### 共同分母与一致的负指数下界 -/

variable {α : Type*}

omit [Fintype ι] in
/-- 有限族元素可写成同一分母 `s`。 -/
lemma exists_common_denominator (S : Submonoid (MvPowerSeries ι R)) (x : α → Localization S)
    (s₀ : Finset α) :
    ∃ (s : S) (g : α → MvPowerSeries ι R), ∀ i ∈ s₀, x i = Localization.mk (g i) s := by
  classical
  induction s₀ using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, by simp⟩
  | insert a s₀ ha ih =>
      obtain ⟨s, g, hg⟩ := ih
      obtain ⟨gₐ, sₐ, hxa⟩ := exists_localization_mk S (x a)
      refine ⟨s * sₐ,
        fun i => if i = a then gₐ * (s : MvPowerSeries ι R) else g i * (sₐ : MvPowerSeries ι R), ?_⟩
      intro i hi
      dsimp only
      by_cases hia : i = a
      · subst hia
        rw [hxa]
        split_ifs with h
        · rw [mul_comm gₐ (s : MvPowerSeries ι R), ← Localization.mk_mul, Localization.mk_self,
            one_mul]
        · exact absurd rfl h
      · have hi' : i ∈ s₀ := by
          rcases Finset.mem_insert.mp hi with h | h
          · exact absurd h hia
          · exact h
        rw [ite_eq_right hia, hg i hi', mul_comm (g i) (sₐ : MvPowerSeries ι R), mul_comm s sₐ,
          ← Localization.mk_mul, Localization.mk_self, one_mul]

/-- 共同分母 `s` 下，所有权 `γ` 的投影都保持分母 `s`，负指数下界 `σ s` 对所有权一致。 -/
lemma projLocalization_common_denominator (χ : ι → Γ) (S : Submonoid (MvPowerSeries ι R)) (σ : S → Γ)
    (hσ : ∀ s, IsHomogeneousWeight χ (σ s) (s : MvPowerSeries ι R))
    (hmul : ∀ s t : S, σ (s * t) = σ s + σ t) (x : α → Localization S) (s₀ : Finset α) :
    ∃ (s : S) (g : α → MvPowerSeries ι R), ∀ i ∈ s₀,
      x i = Localization.mk (g i) s ∧
        ∀ γ, projLocalization χ γ S σ hσ hmul (x i) = Localization.mk (projWeight χ (γ + σ s) (g i)) s := by
  obtain ⟨s, g, hg⟩ := exists_common_denominator S x s₀
  refine ⟨s, g, fun i hi => ⟨hg i hi, fun γ => ?_⟩⟩
  rw [hg i hi, projLocalization_mk]

/-! ### 单项式分母 -/

section Monomial

variable [DecidableEq ι] [Nontrivial R]

/-- 单项式分母子幺半群：所有 `monomial d 1`，`d : ι →₀ ℕ`。 -/
def monomialDenominators : Submonoid (MvPowerSeries ι R) where
  carrier := {f | ∃ d, f = MvPowerSeries.monomial d (1 : R)}
  one_mem' := ⟨0, MvPowerSeries.monomial_zero_one⟩
  mul_mem' := by
    rintro _ _ ⟨d, rfl⟩ ⟨e, rfl⟩
    exact ⟨d + e, by rw [MvPowerSeries.monomial_mul_monomial, mul_one]⟩

omit [Fintype ι] [DecidableEq ι] [Nontrivial R] in
lemma mem_monomialDenominators {f : MvPowerSeries ι R} :
    f ∈ monomialDenominators (ι := ι) (R := R) ↔ ∃ d, f = MvPowerSeries.monomial d (1 : R) :=
  Iff.rfl

omit [Fintype ι] in
/-- 在非平凡环中 `monomial d 1` 决定 `d`。 -/
lemma monomial_one_inj {d e : ι →₀ ℕ}
    (h : MvPowerSeries.monomial d (1 : R) = MvPowerSeries.monomial e (1 : R)) : d = e := by
  classical
  by_contra hde
  have h0 : MvPowerSeries.coeff d (MvPowerSeries.monomial e (1 : R)) = 0 :=
    MvPowerSeries.coeff_monomial_ne hde _
  rw [← h, MvPowerSeries.coeff_monomial_same] at h0
  exact one_ne_zero h0

/-- 单项式分母 `s` 的指数。 -/
noncomputable def monomialExp (s : monomialDenominators (ι := ι) (R := R)) : ι →₀ ℕ :=
  Classical.choose (show ∃ d, (s : MvPowerSeries ι R) = MvPowerSeries.monomial d (1 : R) from s.2)

omit [Fintype ι] [DecidableEq ι] [Nontrivial R] in
lemma monomialExp_spec (s : monomialDenominators (ι := ι) (R := R)) :
    MvPowerSeries.monomial (monomialExp s) (1 : R) = (s : MvPowerSeries ι R) :=
  (Classical.choose_spec (show ∃ d, (s : MvPowerSeries ι R) = MvPowerSeries.monomial d (1 : R) from s.2)).symm

/-- 单项式分母的权：其指数的单项式权。 -/
noncomputable def monomialWeight (χ : ι → Γ) (s : monomialDenominators (ι := ι) (R := R)) : Γ :=
  monoWeight χ (monomialExp s)

omit [DecidableEq Γ] [Nontrivial R] in
lemma monomialWeight_homogeneous (χ : ι → Γ) (s : monomialDenominators (ι := ι) (R := R)) :
    IsHomogeneousWeight χ (monomialWeight χ s) (s : MvPowerSeries ι R) := by
  rw [← monomialExp_spec]
  exact IsHomogeneousWeight.monomial _ _

omit [DecidableEq Γ] in
lemma monomialWeight_mul (χ : ι → Γ) (s t : monomialDenominators (ι := ι) (R := R)) :
    monomialWeight χ (s * t) = monomialWeight χ s + monomialWeight χ t := by
  have h : MvPowerSeries.monomial (monomialExp (s * t)) (1 : R) =
      MvPowerSeries.monomial (monomialExp s + monomialExp t) (1 : R) := by
    rw [monomialExp_spec, Submonoid.coe_mul, ← monomialExp_spec, ← monomialExp_spec,
      MvPowerSeries.monomial_mul_monomial, mul_one]
  have hde := monomial_one_inj h
  unfold monomialWeight
  rw [hde, monoWeight_add]

/-- 单项式分母局部化上的逐权投影。 -/
noncomputable def projMonomialLocalization (χ : ι → Γ) (γ : Γ) :
    Localization (monomialDenominators (ι := ι) (R := R)) →
      Localization (monomialDenominators (ι := ι) (R := R)) :=
  projLocalization χ γ _ (monomialWeight χ) (monomialWeight_homogeneous χ) (monomialWeight_mul χ)

end Monomial

end Harder
