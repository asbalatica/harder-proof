import Harder.Algebra.CechWeight.Koszul

/-!
# Z03 · 坐标 Čech 复形与 Laurent 系数

设 `R` 为交换环，`ι` 为变量集；在需要分母指数唯一的地方假定 `R` 非平凡，在需要位置符号的地方
假定 `ι` 线性序。

* `invSubmonoid S`：由 `S` 中变量的单项式组成的分母子幺半群；`Laurent S := Localization (invSubmonoid S)`。
* `expOf`：分母单项式的指数；`psExt F e`：幂级数 `F` 在整数指数 `e` 处的系数（负指数处为零）。
  `laurentCoeff S β`：Laurent 分式在整数指数 `β` 处的系数，`mk F s ↦ psExt F (β + expOf s)`，
  良定义性直接用局部化的等值关系验证；分母给出指数下界。
* `invWeight` / `projLaurent`：Z01 的逐权投影在 `Laurent S` 上的实例。
* `laurentIncl`：分母子幺半群扩大时的典范包含。
* `cechTerm R T p`：对 `T` 的 `p+1` 元子集 `S` 取 `Laurent S`；微分 `cechD` 用 `laurentIncl` 把 `ω_{S \ i}`
  送入 `Laurent S` 并按位置取符号。本文件证明 `cechD² = 0`、逐权投影与典范包含及 Čech 微分交换
  （逐权基变换），并给出自由模上的同基比较。
-/

open scoped BigOperators

namespace Harder

variable {ι R : Type*} [CommRing R]

/-! ### 单项式分母子幺半群 -/

/-- 由 `S` 中变量的单项式组成的子幺半群。 -/
def invSubmonoid (S : Finset ι) : Submonoid (MvPowerSeries ι R) where
  carrier := {g | ∃ α : ι →₀ ℕ, (∀ i ∈ α.support, i ∈ S) ∧ g = mono R α}
  one_mem' := ⟨0, by simp, (mono_zero).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
    refine ⟨α + β, fun i hi => ?_, (mono_add α β).symm⟩
    have hne : (α + β) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [Finsupp.add_apply] at hne
    by_cases ha : α i = 0
    · rw [ha, zero_add] at hne
      exact hβ i (Finsupp.mem_support_iff.mpr hne)
    · exact hα i (Finsupp.mem_support_iff.mpr ha)

lemma mem_invSubmonoid {S : Finset ι} {g : MvPowerSeries ι R} :
    g ∈ invSubmonoid (R := R) S ↔ ∃ α : ι →₀ ℕ, (∀ i ∈ α.support, i ∈ S) ∧ g = mono R α := Iff.rfl

lemma X_mem_invSubmonoid {S : Finset ι} {i : ι} (hi : i ∈ S) :
    MvPowerSeries.X i ∈ invSubmonoid (R := R) S := by
  refine mem_invSubmonoid.mpr ⟨Finsupp.single i 1, ?_, (mono_single_one i).symm⟩
  intro j hj
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hj) with rfl
  exact hi

lemma invSubmonoid_mono {S T : Finset ι} (h : S ⊆ T) :
    invSubmonoid (R := R) S ≤ invSubmonoid (R := R) T := by
  intro g hg
  obtain ⟨α, hα, rfl⟩ := mem_invSubmonoid.mp hg
  exact mem_invSubmonoid.mpr ⟨α, fun i hi => h (hα i hi), rfl⟩

/-- Laurent 分式：对 `S` 中变量的单项式局部化。 -/
abbrev Laurent (S : Finset ι) := Localization (invSubmonoid (R := R) S)

/-! ### 分母单项式的指数 -/

/-- 分母单项式的指数。 -/
noncomputable def expOf (S : Finset ι) (s : ↥(invSubmonoid (R := R) S)) : ι →₀ ℕ :=
  Classical.choose (mem_invSubmonoid.mp s.2)

lemma support_expOf {S : Finset ι} (s : ↥(invSubmonoid (R := R) S)) {i : ι}
    (hi : i ∈ (expOf S s).support) : i ∈ S :=
  (Classical.choose_spec (mem_invSubmonoid.mp s.2)).1 i hi

lemma mono_expOf {S : Finset ι} (s : ↥(invSubmonoid (R := R) S)) :
    mono R (expOf S s) = (s : MvPowerSeries ι R) :=
  (Classical.choose_spec (mem_invSubmonoid.mp s.2)).2.symm

lemma expOf_mono [Nontrivial R] [DecidableEq ι] {S : Finset ι} (α : ι →₀ ℕ) (hα : ∀ i ∈ α.support, i ∈ S) :
    expOf S ⟨mono R α, mem_invSubmonoid.mpr ⟨α, hα, rfl⟩⟩ = α :=
  mono_inj (mono_expOf ⟨mono R α, mem_invSubmonoid.mpr ⟨α, hα, rfl⟩⟩)

lemma expOf_mul [Nontrivial R] [DecidableEq ι] {S : Finset ι} (s t : ↥(invSubmonoid (R := R) S)) :
    expOf S (s * t) = expOf S s + expOf S t := by
  refine mono_inj (R := R) ?_
  rw [mono_expOf, Submonoid.coe_mul, mono_add, mono_expOf, mono_expOf]

lemma expOf_one [Nontrivial R] [DecidableEq ι] {S : Finset ι} :
    expOf S (1 : ↥(invSubmonoid (R := R) S)) = 0 := by
  refine mono_inj (R := R) ?_
  rw [mono_expOf, Submonoid.coe_one, mono_zero]

/-! ### 整数指数处的系数 -/

/-- 自然指数的整数像。 -/
noncomputable def intExp (α : ι →₀ ℕ) : ι →₀ ℤ :=
  Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero α

lemma intExp_apply (α : ι →₀ ℕ) (i : ι) : intExp α i = (α i : ℤ) := Finsupp.mapRange_apply

lemma intExp_add (α β : ι →₀ ℕ) : intExp (α + β) = intExp α + intExp β := by
  ext i
  simp only [intExp_apply, Finsupp.add_apply, Nat.cast_add]

lemma intExp_zero : intExp (0 : ι →₀ ℕ) = 0 := by
  ext i
  rw [intExp_apply]
  simp

lemma intExp_nonneg (α : ι →₀ ℕ) (i : ι) : 0 ≤ intExp α i := by
  rw [intExp_apply]
  exact Nat.cast_nonneg (α i)

/-- 整数指数的非负部分。 -/
noncomputable def toNatExp (e : ι →₀ ℤ) : ι →₀ ℕ :=
  Finsupp.mapRange (Int.toNat : ℤ → ℕ) Int.toNat_zero e

lemma toNatExp_apply (e : ι →₀ ℤ) (i : ι) : toNatExp e i = (e i).toNat := Finsupp.mapRange_apply

lemma toNatExp_intExp (α : ι →₀ ℕ) : toNatExp (intExp α) = α := by
  ext i
  rw [toNatExp_apply, intExp_apply]
  omega

lemma intExp_toNatExp_eq_iff (e : ι →₀ ℤ) : intExp (toNatExp e) = e ↔ ∀ i, 0 ≤ e i := by
  constructor
  · intro h i
    have h1 := Finsupp.ext_iff.mp h i
    rw [intExp_apply, toNatExp_apply] at h1
    omega
  · intro h
    ext i
    rw [intExp_apply, toNatExp_apply]
    have hi := h i
    omega

open Classical in
/-- 幂级数在整数指数处的系数，负指数处为零。 -/
noncomputable def psExt (F : MvPowerSeries ι R) (e : ι →₀ ℤ) : R :=
  if intExp (toNatExp e) = e then MvPowerSeries.coeff (toNatExp e) F else 0
lemma psExt_of_nonneg (F : MvPowerSeries ι R) (e : ι →₀ ℤ) (h : ∀ i, 0 ≤ e i) :
    psExt F e = MvPowerSeries.coeff (toNatExp e) F := by
  simp only [psExt]
  rw [ite_eq_left ((intExp_toNatExp_eq_iff e).mpr h)]

lemma psExt_of_neg (F : MvPowerSeries ι R) (e : ι →₀ ℤ) (hneg : ¬ ∀ i, 0 ≤ e i) :
    psExt F e = 0 := by
  simp only [psExt]
  rw [ite_eq_right (fun hc => hneg ((intExp_toNatExp_eq_iff e).mp hc))]

lemma psExt_add (F G : MvPowerSeries ι R) (e : ι →₀ ℤ) :
    psExt (F + G) e = psExt F e + psExt G e := by
  by_cases h : ∀ i, 0 ≤ e i
  · rw [psExt_of_nonneg _ _ h, psExt_of_nonneg _ _ h, psExt_of_nonneg _ _ h, map_add]
  · rw [psExt_of_neg _ _ h, psExt_of_neg _ _ h, psExt_of_neg _ _ h, add_zero]

lemma psExt_smul (c : R) (F : MvPowerSeries ι R) (e : ι →₀ ℤ) :
    psExt (c • F) e = c • psExt F e := by
  by_cases h : ∀ i, 0 ≤ e i
  · rw [psExt_of_nonneg _ _ h, psExt_of_nonneg _ _ h, MvPowerSeries.coeff_smul, smul_eq_mul]
  · rw [psExt_of_neg _ _ h, psExt_of_neg _ _ h, smul_zero]

lemma toNatExp_sub (e : ι →₀ ℤ) (α : ι →₀ ℕ) (hnn : ∀ i, 0 ≤ e i) (hle : intExp α ≤ e) :
    toNatExp (e - intExp α) = toNatExp e - α := by
  ext i
  rw [toNatExp_apply, Finsupp.sub_apply, intExp_apply, Finsupp.tsub_apply, toNatExp_apply]
  have h1 := Finsupp.le_def.mp hle i
  rw [intExp_apply] at h1
  have h2 := hnn i
  omega

lemma toNatExp_mono_of_le (e : ι →₀ ℤ) (α : ι →₀ ℕ) (hnn : ∀ i, 0 ≤ e i)
    (hle : intExp α ≤ e) : α ≤ toNatExp e := by
  rw [Finsupp.le_def]
  intro i
  rw [toNatExp_apply]
  have h1 := Finsupp.le_def.mp hle i
  rw [intExp_apply] at h1
  have h2 := hnn i
  omega

lemma le_of_le_toNatExp (e : ι →₀ ℤ) (α : ι →₀ ℕ) (hnn : ∀ i, 0 ≤ e i) (h : α ≤ toNatExp e) :
    intExp α ≤ e := by
  rw [Finsupp.le_def]
  intro i
  rw [intExp_apply]
  have h1 := Finsupp.le_def.mp h i
  rw [toNatExp_apply] at h1
  have h2 := hnn i
  omega

lemma neg_sub_of_not_le (e : ι →₀ ℤ) (α : ι →₀ ℕ) (hle : ¬ intExp α ≤ e) :
    ¬ ∀ i, 0 ≤ (e - intExp α) i := by
  rw [Finsupp.le_def] at hle
  obtain ⟨i, hi⟩ := not_forall.mp hle
  rw [intExp_apply] at hi
  intro h
  have h1 := h i
  rw [Finsupp.sub_apply, intExp_apply] at h1
  omega

/-- 乘以单项式后整数指数处的系数移位。 -/
lemma psExt_mono_mul (α : ι →₀ ℕ) (F : MvPowerSeries ι R) (e : ι →₀ ℤ) :
    psExt (mono R α * F) e = psExt F (e - intExp α) := by
  by_cases hnn : ∀ i, 0 ≤ e i
  · by_cases hle : intExp α ≤ e
    · have hsub : ∀ i, 0 ≤ (e - intExp α) i := fun i => sub_nonneg.mpr (hle i)
      rw [psExt_of_nonneg _ _ hnn, psExt_of_nonneg _ _ hsub, toNatExp_sub e α hnn hle,
        coeff_mono_mul, ite_eq_left (toNatExp_mono_of_le e α hnn hle)]
    · rw [psExt_of_nonneg _ _ hnn, coeff_mono_mul,
        ite_eq_right (fun h => hle (le_of_le_toNatExp e α hnn h)),
        psExt_of_neg _ _ (neg_sub_of_not_le e α hle)]
  · rw [psExt_of_neg _ _ hnn]
    symm
    refine psExt_of_neg _ _ (fun h => hnn fun i => ?_)
    have h1 := h i
    rw [Finsupp.sub_apply] at h1
    exact le_trans (intExp_nonneg α i) (sub_nonneg.mp h1)

/-! ### Laurent 分式的系数 -/

/-- Laurent 分式在整数指数处的系数。 -/
noncomputable def laurentCoeffFun (S : Finset ι) (β : ι →₀ ℤ) : Laurent (R := R) S → R :=
  fun x => Localization.liftOn x (fun F s => psExt F (β + intExp (expOf S s)))
    (by
      rintro F G s t hrel
      obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp hrel
      have hc' : (c : MvPowerSeries ι R) * ((t : MvPowerSeries ι R) * F) =
          (c : MvPowerSeries ι R) * ((s : MvPowerSeries ι R) * G) := hc
      have h := congrArg (fun H : MvPowerSeries ι R => psExt H
        (β + intExp (expOf S s) + intExp (expOf S t) + intExp (expOf S c))) hc'
      have e1 : β + intExp (expOf S s) + intExp (expOf S t) + intExp (expOf S c)
          - intExp (expOf S c) - intExp (expOf S t) = β + intExp (expOf S s) := by abel
      have e2 : β + intExp (expOf S s) + intExp (expOf S t) + intExp (expOf S c)
          - intExp (expOf S c) - intExp (expOf S s) = β + intExp (expOf S t) := by abel
      rw [← mono_expOf (S := S) c, ← mono_expOf (S := S) t, ← mono_expOf (S := S) s,
        psExt_mono_mul, psExt_mono_mul, psExt_mono_mul, psExt_mono_mul, e1, e2] at h
      exact h)

lemma laurentCoeffFun_mk (S : Finset ι) (β : ι →₀ ℤ) (F : MvPowerSeries ι R)
    (s : ↥(invSubmonoid (R := R) S)) :
    laurentCoeffFun S β (Localization.mk F s) = psExt F (β + intExp (expOf S s)) :=
  Localization.liftOn_mk _ _ _ _

/-- 分母给出指数下界：负指数超出分母时系数为零。 -/
lemma laurentCoeffFun_mk_of_neg (S : Finset ι) (β : ι →₀ ℤ) (F : MvPowerSeries ι R)
    (s : ↥(invSubmonoid (R := R) S)) (hneg : ¬ ∀ i, 0 ≤ (β + intExp (expOf S s)) i) :
    laurentCoeffFun S β (Localization.mk F s) = 0 := by
  rw [laurentCoeffFun_mk, psExt_of_neg _ _ hneg]

lemma laurentCoeffFun_add [DecidableEq ι] [Nontrivial R] (S : Finset ι) (β : ι →₀ ℤ)
    (x y : Laurent (R := R) S) :
    laurentCoeffFun S β (x + y) = laurentCoeffFun S β x + laurentCoeffFun S β y := by
  refine Localization.induction_on₂ x y (fun ⟨F, s⟩ ⟨G, t⟩ => ?_)
  rw [Localization.add_mk, laurentCoeffFun_mk, laurentCoeffFun_mk, laurentCoeffFun_mk,
    expOf_mul, intExp_add, psExt_add, ← mono_expOf (S := S) s, ← mono_expOf (S := S) t,
    psExt_mono_mul, psExt_mono_mul]
  have e1 : β + (intExp (expOf S s) + intExp (expOf S t)) - intExp (expOf S s)
      = β + intExp (expOf S t) := by abel
  have e2 : β + (intExp (expOf S s) + intExp (expOf S t)) - intExp (expOf S t)
      = β + intExp (expOf S s) := by abel
  rw [e1, e2, add_comm]

lemma laurentCoeffFun_smul (S : Finset ι) (β : ι →₀ ℤ) (c : R) (x : Laurent (R := R) S) :
    laurentCoeffFun S β (c • x) = c • laurentCoeffFun S β x := by
  refine Localization.induction_on x (fun ⟨F, s⟩ => ?_)
  rw [Localization.smul_mk, laurentCoeffFun_mk, laurentCoeffFun_mk, psExt_smul]

/-- Laurent 分式在整数指数处的系数，作为 `R`-线性泛函。 -/
noncomputable def laurentCoeff [DecidableEq ι] [Nontrivial R] (S : Finset ι) (β : ι →₀ ℤ) :
    Laurent (R := R) S →ₗ[R] R where
  toFun := laurentCoeffFun S β
  map_add' := laurentCoeffFun_add S β
  map_smul' c x := laurentCoeffFun_smul S β c x

lemma laurentCoeff_mk [DecidableEq ι] [Nontrivial R] (S : Finset ι) (β : ι →₀ ℤ)
    (F : MvPowerSeries ι R) (s : ↥(invSubmonoid (R := R) S)) :
    laurentCoeff S β (Localization.mk F s) = psExt F (β + intExp (expOf S s)) :=
  laurentCoeffFun_mk S β F s

/-- 分母给出指数下界：负指数超出分母时系数为零。 -/
lemma laurentCoeff_mk_of_neg [DecidableEq ι] [Nontrivial R] (S : Finset ι) (β : ι →₀ ℤ)
    (F : MvPowerSeries ι R) (s : ↥(invSubmonoid (R := R) S))
    (hneg : ¬ ∀ i, 0 ≤ (β + intExp (expOf S s)) i) :
    laurentCoeff S β (Localization.mk F s) = 0 :=
  laurentCoeffFun_mk_of_neg S β F s hneg

/-! ### 典范包含 -/

/-- 局部化在分母子幺半群扩大时的典范包含。 -/
noncomputable def laurentInclFun {S T : Finset ι} (h : S ⊆ T) :
    Laurent (R := R) S → Laurent (R := R) T :=
  fun x => Localization.liftOn x (fun F s => Localization.mk F ⟨s.1, invSubmonoid_mono h s.2⟩)
    (by
      rintro F G s t hrel
      obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp hrel
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨⟨c.1, invSubmonoid_mono h c.2⟩, ?_⟩
      exact hc)

lemma laurentInclFun_mk {S T : Finset ι} (h : S ⊆ T) (F : MvPowerSeries ι R)
    (s : ↥(invSubmonoid (R := R) S)) :
    laurentInclFun h (Localization.mk F s) =
      Localization.mk F ⟨s.1, invSubmonoid_mono h s.2⟩ :=
  Localization.liftOn_mk _ _ _ _

lemma laurentInclFun_add {S T : Finset ι} (h : S ⊆ T) (x y : Laurent (R := R) S) :
    laurentInclFun h (x + y) = laurentInclFun h x + laurentInclFun h y := by
  refine Localization.induction_on₂ x y (fun ⟨F, s⟩ ⟨G, t⟩ => ?_)
  simp only [Localization.add_mk, laurentInclFun_mk, Submonoid.mk_mul_mk, Submonoid.coe_mul]

lemma laurentInclFun_smul {S T : Finset ι} (h : S ⊆ T) (c : R) (x : Laurent (R := R) S) :
    laurentInclFun h (c • x) = c • laurentInclFun h x := by
  refine Localization.induction_on x (fun ⟨F, s⟩ => ?_)
  simp only [Localization.smul_mk, laurentInclFun_mk]

/-- 典范包含，作为 `R`-线性映射。 -/
noncomputable def laurentIncl {S T : Finset ι} (h : S ⊆ T) :
    Laurent (R := R) S →ₗ[R] Laurent (R := R) T where
  toFun := laurentInclFun h
  map_add' := laurentInclFun_add h
  map_smul' c x := laurentInclFun_smul h c x

lemma laurentIncl_mk {S T : Finset ι} (h : S ⊆ T) (F : MvPowerSeries ι R)
    (s : ↥(invSubmonoid (R := R) S)) :
    laurentIncl h (Localization.mk F s) =
      Localization.mk F ⟨s.1, invSubmonoid_mono h s.2⟩ :=
  laurentInclFun_mk h F s

lemma laurentIncl_comp {S T U : Finset ι} (h : S ⊆ T) (h' : T ⊆ U) (x : Laurent (R := R) S) :
    laurentIncl h' (laurentIncl h x) = laurentIncl (h.trans h') x := by
  refine Localization.induction_on x (fun ⟨F, s⟩ => ?_)
  simp only [laurentIncl_mk]

/-- 典范包含下的分母指数不变。 -/
lemma expOf_laurentIncl [DecidableEq ι] [Nontrivial R] {S T : Finset ι} (h : S ⊆ T)
    (s : ↥(invSubmonoid (R := R) S)) :
    expOf T ⟨s.1, invSubmonoid_mono h s.2⟩ = expOf S s :=
  mono_inj (R := R) (by simp only [mono_expOf])

lemma laurentCoeff_laurentIncl [DecidableEq ι] [Nontrivial R] {S T : Finset ι} (h : S ⊆ T)
    (β : ι →₀ ℤ) (x : Laurent (R := R) S) :
    laurentCoeff T β (laurentIncl h x) = laurentCoeff S β x := by
  refine Localization.induction_on x (fun ⟨F, s⟩ => ?_)
  rw [laurentIncl_mk, laurentCoeff_mk, laurentCoeff_mk, expOf_laurentIncl h s]

/-! ### 逐权投影 -/

section Proj

variable [Fintype ι] (w : ι → ℤ)

/-- 分母单项式的权。 -/
noncomputable def invWeight (S : Finset ι) (s : ↥(invSubmonoid (R := R) S)) : ℤ :=
  monoWeight w (expOf S s)

lemma invWeight_homogeneous [DecidableEq ι] (S : Finset ι) (s : ↥(invSubmonoid (R := R) S)) :
    IsHomogeneousWeight w (invWeight w S s) (s : MvPowerSeries ι R) := by
  rw [← mono_expOf s]
  exact mono_homogeneous w _

lemma invWeight_mul [DecidableEq ι] [Nontrivial R] (S : Finset ι)
    (s t : ↥(invSubmonoid (R := R) S)) :
    invWeight w S (s * t) = invWeight w S s + invWeight w S t := by
  simp only [invWeight, expOf_mul, monoWeight_add]

/-- Laurent 分式上的逐权投影（Z01 的 `projLocalization`）。 -/
noncomputable def projLaurent [DecidableEq ι] [Nontrivial R] (S : Finset ι) (γ : ℤ) :
    Laurent (R := R) S →ₗ[R] Laurent (R := R) S :=
  projLocalizationLinearMap w γ _ (invWeight w S) (invWeight_homogeneous w S) (invWeight_mul w S)

lemma projLaurent_mk [DecidableEq ι] [Nontrivial R] (S : Finset ι) (γ : ℤ) (F : MvPowerSeries ι R)
    (s : ↥(invSubmonoid (R := R) S)) :
    projLaurent w S γ (Localization.mk F s) =
      Localization.mk (projWeight w (γ + invWeight w S s) F) s :=
  projLocalization_mk w γ (invSubmonoid (R := R) S) (invWeight w S) (invWeight_homogeneous w S)
    (invWeight_mul w S) F s

/-- 逐权基变换：投影与典范包含交换。 -/
lemma projLaurent_laurentIncl [DecidableEq ι] [Nontrivial R] {S T : Finset ι} (h : S ⊆ T) (γ : ℤ)
    (x : Laurent (R := R) S) :
    projLaurent w T γ (laurentIncl h x) = laurentIncl h (projLaurent w S γ x) := by
  refine Localization.induction_on x (fun ⟨F, s⟩ => ?_)
  rw [laurentIncl_mk, projLaurent_mk, projLaurent_mk, laurentIncl_mk]
  have he : invWeight w T ⟨s.1, invSubmonoid_mono h s.2⟩ = invWeight w S s := by
    simp only [invWeight, expOf_laurentIncl h s]
  rw [he]

end Proj

/-! ### 坐标 Čech 复形 -/

section Cech

variable (R) [DecidableEq ι]

/-- 坐标 Čech 复形的第 `p` 项：对 `T` 的 `p+1` 元子集 `S` 取 `Laurent S`。 -/
abbrev cechTerm (T : Finset ι) (p : ℕ) : Type _ :=
  (S : {S : Finset ι // S ⊆ T ∧ S.card = p + 1}) → Laurent (R := R) S.1

noncomputable instance (T : Finset ι) (p : ℕ) : AddCommGroup (cechTerm R T p) := Pi.addCommGroup

noncomputable instance (T : Finset ι) (p : ℕ) : Module R (cechTerm R T p) :=
  Pi.module (I := {S : Finset ι // S ⊆ T ∧ S.card = p + 1}) (α := R)
    (f := fun S : {S : Finset ι // S ⊆ T ∧ S.card = p + 1} => Laurent (R := R) S.1)

/-- 由 `S' ⊆ T`、`|S'| = p+1`、`i ∈ S'` 得到的 `p` 元子集 `S' \ {i}`。 -/
abbrev eraseSub {T : Finset ι} {p : ℕ} (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1}) (i : ι)
    (hi : i ∈ S'.1) : {S : Finset ι // S ⊆ T ∧ S.card = p} :=
  ⟨S'.1.erase i, Finset.erase_subset i S'.1 |>.trans S'.2.1, by
    rw [Finset.card_erase_of_mem hi, S'.2.2]
    omega⟩

@[simp] lemma eraseSub_val {T : Finset ι} {p : ℕ} (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1})
    (i : ι) (hi : i ∈ S'.1) : (eraseSub S' i hi).1 = S'.1.erase i := rfl

variable [LinearOrder ι]

/-- 位置符号：`(-1)^{#{j ∈ S : j < i}}`，即 `i` 在 `S` 中的位置。 -/
def cechSign (S : Finset ι) (i : ι) : R :=
  (-1) ^ (S.filter (fun j => j < i)).card

/-- 坐标 Čech 微分的分量公式：对 `i ∈ S'` 求和，`i` 取位置符号。 -/
noncomputable def cechDFun (T : Finset ι) (p : ℕ) (ω : cechTerm R T p) :
    cechTerm R T (p + 1) :=
  fun S' => ∑ i : ↥S'.1,
    cechSign R S'.1 i.1 •
      laurentIncl (R := R) (Finset.erase_subset (s := S'.1) i.1) (ω (eraseSub S' i.1 i.2))

/-- 坐标 Čech 微分。 -/
noncomputable def cechD (T : Finset ι) (p : ℕ) : cechTerm R T p →ₗ[R] cechTerm R T (p + 1) where
  toFun := cechDFun R T p
  map_add' x y := by
    funext S'
    simp only [cechDFun, Pi.add_apply, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    funext S'
    simp only [cechDFun, RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, map_smul, smul_smul,
      mul_comm]

lemma cechD_apply (T : Finset ι) (p : ℕ) (ω : cechTerm R T p)
    (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1 + 1}) :
    cechD R T p ω S' = ∑ i : ↥S'.1,
      cechSign R S'.1 i.1 •
        laurentIncl (R := R) (Finset.erase_subset (s := S'.1) i.1) (ω (eraseSub S' i.1 i.2)) :=
  rfl

/-- 在 `S' \ i` 上展开微分：和取遍 `S' \ {i}` 的元素。 -/
lemma cechD_apply_eraseSub (T : Finset ι) {p : ℕ}
    (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1 + 1 + 1}) (ω : cechTerm R T p) (i : ↥S'.1) :
    cechD R T p ω (eraseSub S' i.1 i.2) =
      ∑ j : ↥(S'.1.erase i.1),
        cechSign R (S'.1.erase i.1) j.1 •
          laurentIncl (R := R) (Finset.erase_subset (s := S'.1.erase i.1) j.1)
            (ω (eraseSub (eraseSub S' i.1 i.2) j.1 j.2)) :=
  rfl

/-- 符号引理：`S` 中 `i < j` 时两项符号相反。 -/
lemma cechSign_pair {S : Finset ι} {i j : ι} (hi : i ∈ S) (hlt : i < j) :
    cechSign R S i * cechSign R (S.erase i) j =
      -(cechSign R S j * cechSign R (S.erase j) i) := by
  have hmem_i : i ∈ S.filter (fun k => k < j) := Finset.mem_filter.mpr ⟨hi, hlt⟩
  have hnot_j : j ∉ S.filter (fun k => k < i) := fun h => lt_asymm hlt (Finset.mem_filter.mp h).2
  have h1 : ((S.erase i).filter (fun k => k < j)).card = (S.filter (fun k => k < j)).card - 1 := by
    rw [Finset.filter_erase, Finset.card_erase_of_mem hmem_i]
  have h2 : ((S.erase j).filter (fun k => k < i)).card = (S.filter (fun k => k < i)).card := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hnot_j]
  simp only [cechSign, h1, h2]
  have hpos : 0 < (S.filter (fun k => k < j)).card := Finset.card_pos.mpr ⟨i, hmem_i⟩
  have hpow : (-1 : R) ^ (S.filter (fun k => k < j)).card =
      -(-1) ^ ((S.filter (fun k => k < j)).card - 1) := by
    have hc1 : (S.filter (fun k => k < j)).card - 1 + 1 = (S.filter (fun k => k < j)).card :=
      Nat.sub_add_cancel hpos
    calc (-1 : R) ^ (S.filter (fun k => k < j)).card
        = (-1) ^ ((S.filter (fun k => k < j)).card - 1 + 1) := by rw [hc1]
      _ = -(-1) ^ ((S.filter (fun k => k < j)).card - 1) := by rw [pow_succ]; ring
  rw [hpow]
  ring

omit [DecidableEq ι] [LinearOrder ι] in
/-- 同一个 `p+1` 元子集的两种表示给出相同的复合包含。 -/
lemma incl_comp_incl_eq {T : Finset ι} {p : ℕ}
    (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1 + 1 + 1})
    (ω : cechTerm R T p) {E₁ E₂ : {S : Finset ι // S ⊆ T ∧ S.card = p + 1}}
    (hE : E₁ = E₂) (h₁ : E₁.1 ⊆ S'.1) (h₂ : E₂.1 ⊆ S'.1) :
    laurentIncl (R := R) h₁ (ω E₁) = laurentIncl (R := R) h₂ (ω E₂) := by
  subst hE
  rfl

omit [LinearOrder ι] in
/-- 两次删除与两次典范包含的合成只依赖于是 `S' \ {i, j}`。 -/
lemma incl_incl_erase (T : Finset ι) {p : ℕ}
    (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1 + 1 + 1})
    (i j : ι) (hi : i ∈ S'.1) (hj : j ∈ S'.1.erase i) (ω : cechTerm R T p) :
    laurentIncl (R := R) (Finset.erase_subset (s := S'.1) i)
        (laurentIncl (R := R) (Finset.erase_subset (s := S'.1.erase i) j)
          (ω (eraseSub (eraseSub S' i hi) j hj))) =
      laurentIncl (R := R) (Finset.erase_subset (s := S'.1) j)
        (laurentIncl (R := R) (Finset.erase_subset (s := S'.1.erase j) i)
          (ω (eraseSub (eraseSub S' j (Finset.mem_of_mem_erase hj)) i
            (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩)))) := by
  have heq : eraseSub (eraseSub S' i hi) j hj =
      eraseSub (eraseSub S' j (Finset.mem_of_mem_erase hj)) i
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩) := by
    apply Subtype.ext
    show (S'.1.erase i).erase j = (S'.1.erase j).erase i
    exact Finset.erase_right_comm
  rw [laurentIncl_comp, laurentIncl_comp]
  exact incl_comp_incl_eq R S' ω heq _ _

/-- 对换 `i, j` 后两项之和为零：向量相同、符号相反。 -/
lemma cech_pair_summand (T : Finset ι) {p : ℕ}
    (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1 + 1 + 1})
    (i j : ι) (hi : i ∈ S'.1) (hj : j ∈ S'.1.erase i) (ω : cechTerm R T p) :
    (cechSign R S'.1 i * cechSign R (S'.1.erase i) j) •
        (laurentIncl (R := R) (Finset.erase_subset (s := S'.1) i)
          (laurentIncl (R := R) (Finset.erase_subset (s := S'.1.erase i) j)
            (ω (eraseSub (eraseSub S' i hi) j hj)))) +
      (cechSign R S'.1 j * cechSign R (S'.1.erase j) i) •
        (laurentIncl (R := R) (Finset.erase_subset (s := S'.1) j)
          (laurentIncl (R := R) (Finset.erase_subset (s := S'.1.erase j) i)
            (ω (eraseSub (eraseSub S' j (Finset.mem_of_mem_erase hj)) i
              (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩))))) = 0 := by
  have hj' : j ∈ S'.1 := Finset.mem_of_mem_erase hj
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [incl_incl_erase R T S' i j hi hj ω, ← add_smul]
  have hsign : cechSign R S'.1 i * cechSign R (S'.1.erase i) j +
      cechSign R S'.1 j * cechSign R (S'.1.erase j) i = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [cechSign_pair R hi hlt]
      ring
    · rw [cechSign_pair R hj' hlt]
      ring
  rw [hsign, zero_smul]

/-- `cechD² = 0`：对 `(i,j)` 与 `(j,i)` 的项符号相反。 -/
lemma cechD_cechD (T : Finset ι) (p : ℕ) (ω : cechTerm R T p) :
    cechD R T (p + 1) (cechD R T p ω) = 0 := by
  classical
  refine funext (fun S'' => ?_)
  rw [cechD_apply]
  have expand : ∀ i : ↥S''.1,
      (cechSign R S''.1 i.1 • laurentIncl (R := R) (Finset.erase_subset (s := S''.1) i.1)
        (cechD R T p ω (eraseSub S'' i.1 i.2))) =
        ∑ j : ↥(S''.1.erase i.1),
          (cechSign R S''.1 i.1 * cechSign R (S''.1.erase i.1) j.1) •
            (laurentIncl (R := R) (Finset.erase_subset (s := S''.1) i.1)
              (laurentIncl (R := R) (Finset.erase_subset (s := S''.1.erase i.1) j.1)
                (ω (eraseSub (eraseSub S'' i.1 i.2) j.1 j.2)))) := by
    intro i
    simp only [cechD_apply_eraseSub, map_sum, Finset.smul_sum, map_smul, smul_smul]
  simp only [expand]
  have hs : (∑ i : ↥S''.1, ∑ j : ↥(S''.1.erase i.1),
      (cechSign R S''.1 i.1 * cechSign R (S''.1.erase i.1) j.1) •
        (laurentIncl (R := R) (Finset.erase_subset (s := S''.1) i.1)
          (laurentIncl (R := R) (Finset.erase_subset (s := S''.1.erase i.1) j.1)
            (ω (eraseSub (eraseSub S'' i.1 i.2) j.1 j.2))))) =
      ∑ q ∈ Finset.univ.sigma (fun i : ↥S''.1 => (Finset.univ : Finset ↥(S''.1.erase i.1))),
        (cechSign R S''.1 q.1.1 * cechSign R (S''.1.erase q.1.1) q.2.1) •
          (laurentIncl (R := R) (Finset.erase_subset (s := S''.1) q.1.1)
            (laurentIncl (R := R) (Finset.erase_subset (s := S''.1.erase q.1.1) q.2.1)
              (ω (eraseSub (eraseSub S'' q.1.1 q.1.2) q.2.1 q.2.2)))) :=
    (Finset.sum_sigma Finset.univ (fun i : ↥S''.1 => (Finset.univ : Finset ↥(S''.1.erase i.1)))
      (fun q => (cechSign R S''.1 q.1.1 * cechSign R (S''.1.erase q.1.1) q.2.1) •
        (laurentIncl (R := R) (Finset.erase_subset (s := S''.1) q.1.1)
          (laurentIncl (R := R) (Finset.erase_subset (s := S''.1.erase q.1.1) q.2.1)
            (ω (eraseSub (eraseSub S'' q.1.1 q.1.2) q.2.1 q.2.2)))))).symm
  rw [hs]
  show _ = (0 : Laurent (R := R) S''.1)
  refine Finset.sum_involution
    (fun q hq => ⟨⟨q.2.1, Finset.mem_of_mem_erase q.2.2⟩,
      ⟨q.1.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp q.2.2).1.symm, q.1.2⟩⟩⟩) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨⟨i, hi⟩, j, hj⟩ := q
    exact cech_pair_summand R T S'' i j hi hj ω
  · intro q hq hf0
    obtain ⟨⟨i, hi⟩, j, hj⟩ := q
    intro hcon
    have h1 : j = i := congrArg
      (fun r : Σ (a : ↥S''.1), ↥(S''.1.erase a.1) => ((r.1 : ↥S''.1) : ι)) hcon
    exact (Finset.mem_erase.mp hj).1 h1
  · intro q hq
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro q hq
    obtain ⟨⟨i, hi⟩, j, hj⟩ := q
    rfl

/-- 逐权基变换：投影与 Čech 微分交换。 -/
lemma projLaurent_cechD [Nontrivial R] [Fintype ι] (w : ι → ℤ) (T : Finset ι) (p : ℕ) (γ : ℤ)
    (ω : cechTerm R T p) (S' : {S : Finset ι // S ⊆ T ∧ S.card = p + 1 + 1}) :
    projLaurent w S'.1 γ (cechD R T p ω S') =
      cechD R T p (fun S => projLaurent w S.1 γ (ω S)) S' := by
  simp only [cechD_apply, map_sum, map_smul, projLaurent_laurentIncl]

omit [DecidableEq ι] [LinearOrder ι] in
/-- 同基比较：自由模 `Aⁿ` 上的 Čech 项是 `n` 个 `A` 上 Čech 项的直和。 -/
def cechTermFreeEquiv (T : Finset ι) (p n : ℕ) :
    (Fin n → cechTerm R T p) ≃ₗ[R]
      ((S : {S : Finset ι // S ⊆ T ∧ S.card = p + 1}) → Fin n → Laurent (R := R) S.1) where
  toFun x S k := x k S
  invFun x k S := x S k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Cech

end Harder
