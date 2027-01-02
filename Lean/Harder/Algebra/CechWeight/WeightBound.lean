import Harder.Algebra.CechWeight.Cech

/-!
# Z03 · 指数下界与两侧权界

设 `w : ι → ℤ` 为变量权，整数指数 `β : ι →₀ ℤ` 的单项式权为 `intWeight w β = ∑ i, w i * β i`。

* Laurent 分式的系数在某个坐标的指数低于分母指数的相反数时为零（`laurentCoeff_mk_of_lt`）：
  Čech 局部化中每个反转变量的指数有下界。
* `a` 侧权界：`S`（非负权变量）上的权属于 `{1, 2}`、其余变量的权至多 `-1`，指数在 `S` 上严格负、其余非负，则
  `intWeight w β + ∑_{i ∈ S} w i ≤ 0`，且 `∑_{i ∈ S} w i = |S₁| + 2|S₂|`（`S_c = {i ∈ S : w i = c}`）。
  加上 Koszul 向量的权 `κ ≤ |S₁| + 2|S₂|` 后合计权至多 0。
* `b` 侧权界：`S`（非正权变量）上的权属于 `{-1, -2}`、其余变量的权至少 `1`，同样的指数条件给出
  `∑_{i ∈ S} (-w i) ≤ intWeight w β`；减去 Koszul 向量的权 `κ ≤ |S₋₁| + 2|S₋₂| - 2` 后合计权至少 2。
-/

open scoped BigOperators

namespace Harder

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-! ### 整数指数的权 -/

/-- 整数指数的单项式权 `∑ i, w i * β i`。 -/
def intWeight (w : ι → ℤ) (β : ι →₀ ℤ) : ℤ := ∑ i, w i * β i

omit [CommRing R] in
lemma intWeight_intExp (w : ι → ℤ) (α : ι →₀ ℕ) : intWeight w (intExp α) = monoWeight w α := by
  unfold intWeight monoWeight
  exact Finset.sum_congr rfl fun i _ => by rw [intExp_apply, nsmul_eq_mul, mul_comm]

omit [CommRing R] in
lemma intWeight_add (w : ι → ℤ) (β γ : ι →₀ ℤ) :
    intWeight w (β + γ) = intWeight w β + intWeight w γ := by
  simp only [intWeight, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

/-! ### 指数下界 -/

omit [Fintype ι] in
/-- Laurent 分式在整数指数处的系数：只要某个坐标上 `β` 低于分母指数的相反数，系数为零。 -/
lemma laurentCoeff_mk_of_lt [DecidableEq ι] [Nontrivial R] (S : Finset ι) (β : ι →₀ ℤ)
    (F : MvPowerSeries ι R) (s : ↥(invSubmonoid (R := R) S)) (i : ι)
    (h : β i + (expOf S s) i < 0) : laurentCoeff S β (Localization.mk F s) = 0 :=
  laurentCoeff_mk_of_neg S β F s (fun hnn => by
    have h1 := hnn i
    rw [Finsupp.add_apply, intExp_apply] at h1
    omega)

omit [Fintype ι] in
/-- 分母为单项式 `x^α` 时系数的显式公式：指数 `β + α` 非负处取幂级数系数。 -/
lemma laurentCoeff_mk_mono [DecidableEq ι] [Nontrivial R] {S : Finset ι} (β : ι →₀ ℤ)
    (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (hα : ∀ i ∈ α.support, i ∈ S)
    (hnn : ∀ i, 0 ≤ (β + intExp α) i) :
    laurentCoeff S β (Localization.mk F ⟨mono R α, mem_invSubmonoid.mpr ⟨α, hα, rfl⟩⟩) =
      MvPowerSeries.coeff (toNatExp (β + intExp α)) F := by
  rw [laurentCoeff_mk, expOf_mono α hα, psExt_of_nonneg _ _ hnn]

omit [Fintype ι] in
/-- 分母为单项式 `x^α` 时系数的指数下界：`β` 在某坐标低于 `-α` 则系数为零。 -/
lemma laurentCoeff_mk_mono_of_lt [DecidableEq ι] [Nontrivial R] {S : Finset ι} (β : ι →₀ ℤ)
    (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (hα : ∀ i ∈ α.support, i ∈ S) (i : ι)
    (h : β i + (α i : ℤ) < 0) :
    laurentCoeff S β (Localization.mk F ⟨mono R α, mem_invSubmonoid.mpr ⟨α, hα, rfl⟩⟩) = 0 := by
  rw [laurentCoeff_mk, expOf_mono α hα, psExt_of_neg _ _]
  intro hnn
  have h1 := hnn i
  rw [Finsupp.add_apply, intExp_apply] at h1
  omega

/-! ### 指示指数 -/

/-- 指示指数：`S` 上的变量取 1。 -/
noncomputable def indExp (S : Finset ι) : ι →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

omit [CommRing R] [Fintype ι] in
lemma indExp_insert [DecidableEq ι] (S : Finset ι) {a : ι} (h : a ∉ S) :
    indExp (insert a S) = Finsupp.single a 1 + indExp S := by
  simp only [indExp, Finset.sum_insert h]

omit [CommRing R] in
lemma monoWeight_indExp [DecidableEq ι] (w : ι → ℤ) (S : Finset ι) :
    monoWeight w (indExp S) = ∑ i ∈ S, w i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [indExp, monoWeight]
  | insert a S ha ih =>
    rw [indExp_insert S ha, monoWeight_add, monoWeight_single, one_smul, ih, Finset.sum_insert ha]

omit [CommRing R] [Fintype ι] in
/-- `S` 上的权都属于 `{1, 2}` 时，`S` 上的权之和等于权 1 的个数加 2 倍权 2 的个数。 -/
lemma sum_weight_eq_card_two [DecidableEq ι] (w : ι → ℤ) (S : Finset ι)
    (hS : ∀ i ∈ S, w i = 1 ∨ w i = 2) :
    ∑ i ∈ S, w i =
      ((S.filter (fun i => w i = 1)).card : ℤ) + 2 * ((S.filter (fun i => w i = 2)).card : ℤ) := by
  classical
  have h2 : S.filter (fun i => ¬ w i = 1) = S.filter (fun i => w i = 2) :=
    Finset.filter_congr (fun i hi => by rcases hS i hi with h | h <;> simp [h])
  rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := fun i => w i = 1), h2,
    Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
    Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

omit [CommRing R] [Fintype ι] in
/-- `S` 上的权都属于 `{-1, -2}` 时，`S` 上的权相反数之和等于权 -1 的个数加 2 倍权 -2 的个数。 -/
lemma sum_neg_weight_eq_card_two [DecidableEq ι] (w : ι → ℤ) (S : Finset ι)
    (hS : ∀ i ∈ S, w i = -1 ∨ w i = -2) :
    ∑ i ∈ S, (-w i) =
      ((S.filter (fun i => w i = -1)).card : ℤ) + 2 * ((S.filter (fun i => w i = -2)).card : ℤ) := by
  have h : ∀ i ∈ S, -w i = 1 ∨ -w i = 2 := by
    intro i hi
    rcases hS i hi with h | h
    · exact Or.inl (by rw [h]; ring)
    · exact Or.inr (by rw [h]; ring)
  have h1 := sum_weight_eq_card_two (fun i => -w i) S h
  have hf1 : S.filter (fun i => -w i = 1) = S.filter (fun i => w i = -1) :=
    Finset.filter_congr (fun i _ => by constructor <;> intro hh <;> linarith)
  have hf2 : S.filter (fun i => -w i = 2) = S.filter (fun i => w i = -2) :=
    Finset.filter_congr (fun i _ => by constructor <;> intro hh <;> linarith)
  rw [hf1, hf2] at h1
  exact h1

/-! ### 两侧权界 -/

omit [CommRing R] in
/-- `a` 侧权界：`S` 上的权属于 `{1, 2}`、其余变量的权至多 `-1`，指数在 `S` 上严格负、其余非负，
则权至多 `-∑_{i ∈ S} w i`。 -/
lemma intWeight_le_neg_support (w : ι → ℤ) (β : ι →₀ ℤ) (S : Finset ι)
    (hS : ∀ i ∈ S, w i = 1 ∨ w i = 2) (hout : ∀ i ∉ S, w i ≤ -1)
    (hβS : ∀ i ∈ S, β i ≤ -1) (hβout : ∀ i ∉ S, 0 ≤ β i) :
    intWeight w β + ∑ i ∈ S, w i ≤ 0 := by
  classical
  have hsplit : intWeight w β = ∑ i ∈ S, w i * β i + ∑ i ∈ Sᶜ, w i * β i :=
    (Finset.sum_add_sum_compl S (fun i => w i * β i)).symm
  rw [hsplit]
  have hout' : ∑ i ∈ Sᶜ, w i * β i ≤ 0 :=
    Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (by have := hout i (Finset.mem_compl.mp hi); linarith)
        (hβout i (Finset.mem_compl.mp hi))
  have hin : ∑ i ∈ S, w i * β i ≤ -(∑ i ∈ S, w i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi => by
      rcases hS i hi with h | h <;> rw [h] <;> have := hβS i hi <;> omega
  linarith

omit [CommRing R] in
/-- `b` 侧权界：`S` 上的权属于 `{-1, -2}`、其余变量的权至少 `1`，指数在 `S` 上严格负、其余非负，
则权至少 `∑_{i ∈ S} (-w i)`。 -/
lemma neg_support_le_intWeight (w : ι → ℤ) (β : ι →₀ ℤ) (S : Finset ι)
    (hS : ∀ i ∈ S, w i = -1 ∨ w i = -2) (hout : ∀ i ∉ S, 1 ≤ w i)
    (hβS : ∀ i ∈ S, β i ≤ -1) (hβout : ∀ i ∉ S, 0 ≤ β i) :
    ∑ i ∈ S, (-w i) ≤ intWeight w β := by
  classical
  unfold intWeight
  rw [← Finset.sum_add_sum_compl, Finset.sum_neg_distrib]
  have hout' : 0 ≤ ∑ i ∈ Sᶜ, w i * β i :=
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (le_trans zero_le_one (hout i (Finset.mem_compl.mp hi)))
        (hβout i (Finset.mem_compl.mp hi))
  have hin : -(∑ i ∈ S, w i) ≤ ∑ i ∈ S, w i * β i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi => by
      rcases hS i hi with h | h <;> rw [h] <;> have := hβS i hi <;> omega
  linarith

omit [CommRing R] in
/-- `a` 侧合计权：指数的权至多 `-∑_{i∈S} w i`，Koszul 向量贡献至多 `∑_{i∈S} w i`，合计至多 0。 -/
lemma intWeight_add_koszul_le_zero (w : ι → ℤ) (β : ι →₀ ℤ) (S : Finset ι) (κ : ℤ)
    (hS : ∀ i ∈ S, w i = 1 ∨ w i = 2) (hout : ∀ i ∉ S, w i ≤ -1)
    (hβS : ∀ i ∈ S, β i ≤ -1) (hβout : ∀ i ∉ S, 0 ≤ β i)
    (hκ : κ ≤ ∑ i ∈ S, w i) :
    intWeight w β + κ ≤ 0 := by
  linarith [intWeight_le_neg_support w β S hS hout hβS hβout]

omit [CommRing R] in
/-- `b` 侧合计权：指数的权至少 `∑_{i∈S} (-w i)`，减去 Koszul 向量的权 `κ`（至多 `∑_{i∈S} (-w i) - 2`）后至少 2。 -/
lemma two_le_intWeight_add_koszul (w : ι → ℤ) (β : ι →₀ ℤ) (S : Finset ι) (κ : ℤ)
    (hS : ∀ i ∈ S, w i = -1 ∨ w i = -2) (hout : ∀ i ∉ S, 1 ≤ w i)
    (hβS : ∀ i ∈ S, β i ≤ -1) (hβout : ∀ i ∉ S, 0 ≤ β i)
    (hκ : κ + 2 ≤ ∑ i ∈ S, (-w i)) :
    2 ≤ intWeight w β - κ := by
  have hneg := neg_support_le_intWeight w β S hS hout hβS hβout
  linarith

omit [CommRing R] in
/-- `a` 侧权界的计数形式：合计权至多 0，其中 Koszul 向量的权至多 `|S₁| + 2|S₂|`。 -/
lemma intWeight_add_koszul_le_zero' [DecidableEq ι] (w : ι → ℤ) (β : ι →₀ ℤ) (S : Finset ι)
    (κ : ℤ) (hS : ∀ i ∈ S, w i = 1 ∨ w i = 2) (hout : ∀ i ∉ S, w i ≤ -1)
    (hβS : ∀ i ∈ S, β i ≤ -1) (hβout : ∀ i ∉ S, 0 ≤ β i)
    (hκ : κ ≤ ((S.filter (fun i => w i = 1)).card : ℤ) + 2 * ((S.filter (fun i => w i = 2)).card : ℤ)) :
    intWeight w β + κ ≤ 0 := by
  apply intWeight_add_koszul_le_zero w β S κ hS hout hβS hβout
  rw [sum_weight_eq_card_two w S hS]
  exact hκ

omit [CommRing R] in
/-- `b` 侧权界的计数形式：合计权（减去 Koszul 向量）至少 2，其中 Koszul 向量的权至多 `|S₋₁| + 2|S₋₂| - 2`。 -/
lemma two_le_intWeight_add_koszul' [DecidableEq ι] (w : ι → ℤ) (β : ι →₀ ℤ) (S : Finset ι)
    (κ : ℤ) (hS : ∀ i ∈ S, w i = -1 ∨ w i = -2) (hout : ∀ i ∉ S, 1 ≤ w i)
    (hβS : ∀ i ∈ S, β i ≤ -1) (hβout : ∀ i ∉ S, 0 ≤ β i)
    (hκ : κ + 2 ≤ ((S.filter (fun i => w i = -1)).card : ℤ) + 2 * ((S.filter (fun i => w i = -2)).card : ℤ)) :
    2 ≤ intWeight w β - κ := by
  apply two_le_intWeight_add_koszul w β S κ hS hout hβS hβout
  rw [sum_neg_weight_eq_card_two w S hS]
  exact hκ

end Harder
