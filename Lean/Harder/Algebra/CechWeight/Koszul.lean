import Harder.Algebra.WeightProjection
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Z03 · 单项式与带权 Koszul 复形

设 `R` 为交换环，`ι` 为有限变量集，`w : ι → ℤ` 为变量权。`Harder.mono α = x^α`
是单项式（`MvPowerSeries.monomial α 1`），它齐次且权为 `monoWeight w α`。

对有限序列 `f : Fin c → MvPowerSeries ι R`，定义 Koszul 复形：第 `j` 项 `koszulDegree ι R c j`
是只在基数为 `j` 的子集 `S ⊆ Fin c` 上非零的函数 `S ↦ A`，
微分 `koszulD ι R c f j`：`d(x)(S) = ∑_{i ∉ S} (-1)^{pos_S(i)} f_i · x_{S ∪ {i}}`，`pos_S(i) = #{j ∈ S : j < i}`。
本文件证明 `d² = 0`（符号对 `(i,i')`、`(i',i)` 相消），并给出权分次：基向量 `e_S` 的权为
`∑_{i ∈ S} ω i`（方程的权，外幂基的权移），微分保权 `projK γ ∘ d = d ∘ projK γ`。
-/

open scoped BigOperators

namespace Harder

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-! ### 单项式 -/

section Mono

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]

/-- 单项式 `x^α`。 -/
noncomputable def mono (α : ι →₀ ℕ) : MvPowerSeries ι R := MvPowerSeries.monomial α 1

end Mono

omit [Fintype ι] [DecidableEq ι] in
lemma mono_def (α : ι →₀ ℕ) : mono R α = MvPowerSeries.monomial α 1 := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma mono_zero : mono R (0 : ι →₀ ℕ) = (1 : MvPowerSeries ι R) := MvPowerSeries.monomial_zero_one

omit [Fintype ι] [DecidableEq ι] in
lemma mono_add (α β : ι →₀ ℕ) : mono R (α + β) = mono R α * mono R β := by
  rw [mono_def, mono_def, mono_def, MvPowerSeries.monomial_mul_monomial, one_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma mono_single_one (i : ι) : mono R (Finsupp.single i 1) = MvPowerSeries.X i := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma mono_sum {s : Finset ι} (g : ι → ι →₀ ℕ) : mono R (∑ i ∈ s, g i) = ∏ i ∈ s, mono R (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mono_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha, ih, mono_add]

omit [Fintype ι] in
lemma coeff_mono (α β : ι →₀ ℕ) : MvPowerSeries.coeff β (mono R α) = if β = α then 1 else 0 := by
  classical
  rw [mono_def, MvPowerSeries.coeff_monomial]

omit [Fintype ι] [DecidableEq ι] in
/-- 乘以单项式 `x^α` 的系数公式。 -/
lemma coeff_mono_mul (α : ι →₀ ℕ) (F : MvPowerSeries ι R) (β : ι →₀ ℕ) :
    MvPowerSeries.coeff β (mono R α * F) = if α ≤ β then MvPowerSeries.coeff (β - α) F else 0 := by
  rw [mono_def, MvPowerSeries.coeff_monomial_mul, one_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma coeff_add_mono_mul (m n : ι →₀ ℕ) (F : MvPowerSeries ι R) :
    MvPowerSeries.coeff (m + n) (mono R m * F) = MvPowerSeries.coeff n F := by
  rw [coeff_mono_mul, ite_eq_left (le_add_right le_rfl), add_tsub_cancel_left]

omit [Fintype ι] [DecidableEq ι] in
lemma coeff_mono_mul_of_not_le (α β : ι →₀ ℕ) (F : MvPowerSeries ι R) (h : ¬ α ≤ β) :
    MvPowerSeries.coeff β (mono R α * F) = 0 := by
  rw [coeff_mono_mul, ite_eq_right h]

omit [Fintype ι] in
/-- 单项式在非平凡环上决定其指数。 -/
lemma mono_inj [Nontrivial R] {α β : ι →₀ ℕ} (h : mono R α = mono R β) : α = β :=
  monomial_one_inj h

/-- 单项式齐次。 -/
lemma mono_homogeneous (w : ι → ℤ) (α : ι →₀ ℕ) :
    IsHomogeneousWeight w (monoWeight w α) (mono R α) :=
  IsHomogeneousWeight.monomial α 1

omit [Fintype ι] [DecidableEq ι] in
/-- 单项式属于单项式分母子幺半群。 -/
lemma mono_mem_monomial [Nontrivial R] (α : ι →₀ ℕ) :
    mono R α ∈ monomialDenominators (ι := ι) (R := R) :=
  (mem_monomialDenominators (ι := ι) (R := R)).mpr ⟨α, mono_def α⟩

omit [Fintype ι] in
lemma mono_exp [Nontrivial R] (α : ι →₀ ℕ) :
    monomialExp (ι := ι) (R := R) ⟨mono R α, mono_mem_monomial α⟩ = α :=
  monomial_one_inj (monomialExp_spec _)

lemma mono_weight [Nontrivial R] (w : ι → ℤ) (α : ι →₀ ℕ) :
    monomialWeight w ⟨mono R α, mono_mem_monomial α⟩ = monoWeight w α := by
  unfold monomialWeight
  rw [mono_exp]

section Koszul

variable (ι R) (c : ℕ)

/-- Koszul 复形的第 `j` 项：只在基数为 `j` 的子集上非零的函数。 -/
def koszulDegree (j : ℕ) : Submodule R (Finset (Fin c) → MvPowerSeries ι R) where
  carrier := {x : Finset (Fin c) → MvPowerSeries ι R | ∀ S, S.card ≠ j → x S = 0}
  add_mem' {x y} hx hy S hS := by rw [Pi.add_apply, hx S hS, hy S hS, add_zero]
  zero_mem' S hS := rfl
  smul_mem' r x hx S hS := by rw [Pi.smul_apply, hx S hS, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma mem_koszulDegree_iff {j : ℕ} {x : Finset (Fin c) → MvPowerSeries ι R} :
    x ∈ koszulDegree ι R c j ↔ ∀ S, S.card ≠ j → x S = 0 :=
  ⟨fun h => h, fun h => h⟩

omit [Fintype ι] [DecidableEq ι] in
lemma koszulDegree_zero_of_card {j : ℕ} (x : ↥(koszulDegree ι R c j)) {S : Finset (Fin c)}
    (hS : S.card ≠ j) : x.val S = 0 := (mem_koszulDegree_iff ι R c).mp x.2 S hS

/-- 删除位置 `i ∈ S` 的符号 `(-1)^{#{j ∈ S : j < i}}`。 -/
def koszulSign (S : Finset (Fin c)) (i : Fin c) : R := (-1) ^ (S.filter (fun j => j < i)).card

lemma koszulSign_insert_of_lt (S : Finset (Fin c)) {i i' : Fin c} (h : i ∉ S) (hlt : i < i') :
    koszulSign R c (insert i S) i' = -koszulSign R c S i' := by
  have hmem : i ∉ S.filter (fun j => j < i') := fun hm => h (Finset.mem_filter.mp hm |>.1)
  rw [koszulSign, koszulSign, Finset.filter_insert, ite_eq_left hlt,
    Finset.card_insert_of_notMem hmem]
  simp only [pow_add, pow_one]
  ring

lemma koszulSign_insert_of_gt (S : Finset (Fin c)) {i i' : Fin c} (hgt : i' < i) :
    koszulSign R c (insert i S) i' = koszulSign R c S i' := by
  rw [koszulSign, koszulSign, Finset.filter_insert, ite_eq_right (not_lt.2 hgt.le)]

/-- 未加次数约束的 Koszul 微分：对 `S` 之外的 `i` 求和。 -/
noncomputable def koszulRaw (f : Fin c → MvPowerSeries ι R) (x : Finset (Fin c) → MvPowerSeries ι R) :
    Finset (Fin c) → MvPowerSeries ι R :=
  fun S => ∑ i ∈ (S : Finset (Fin c))ᶜ, koszulSign R c S i • (f i * x (insert i S))

omit [Fintype ι] [DecidableEq ι] in
lemma koszulRaw_apply (f : Fin c → MvPowerSeries ι R) (x : Finset (Fin c) → MvPowerSeries ι R)
    (S : Finset (Fin c)) : koszulRaw ι R c f x S =
      ∑ i ∈ (S : Finset (Fin c))ᶜ, koszulSign R c S i • (f i * x (insert i S)) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Koszul 微分把次数 `j+1` 送到次数 `j`。 -/
lemma koszulRaw_mem (f : Fin c → MvPowerSeries ι R) {j : ℕ}
    {x : Finset (Fin c) → MvPowerSeries ι R}
    (hx : x ∈ koszulDegree ι R c (j + 1)) : koszulRaw ι R c f x ∈ koszulDegree ι R c j := by
  refine (mem_koszulDegree_iff ι R c).mpr fun S hS => ?_
  rw [koszulRaw_apply]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have h : i ∉ S := Finset.mem_compl.mp hi
  have hx1 : (insert i S).card ≠ j + 1 := by
    intro hc
    rw [Finset.card_insert_of_notMem h] at hc
    exact hS (by omega)
  have hx0 : x (insert i S) = 0 := (mem_koszulDegree_iff ι R c).mp hx (insert i S) hx1
  rw [MvPowerSeries.smul_eq_C_mul, hx0, mul_zero, mul_zero]

/-- Koszul 微分 `d : K_{j+1} → K_j`。 -/
noncomputable def koszulD (f : Fin c → MvPowerSeries ι R) (j : ℕ) :
    ↥(koszulDegree ι R c (j + 1)) →ₗ[R] ↥(koszulDegree ι R c j) where
  toFun x := ⟨koszulRaw ι R c f x.val, koszulRaw_mem ι R c f x.2⟩
  map_add' x y := by
    apply Subtype.ext
    funext S
    show koszulRaw ι R c f (x.val + y.val) S = koszulRaw ι R c f x.val S + koszulRaw ι R c f y.val S
    rw [koszulRaw_apply, koszulRaw_apply, koszulRaw_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add, smul_add]
  map_smul' r x := by
    apply Subtype.ext
    funext S
    show koszulRaw ι R c f (r • x.val) S = r • koszulRaw ι R c f x.val S
    rw [koszulRaw_apply, koszulRaw_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, MvPowerSeries.smul_eq_C_mul]
    ring

omit [Fintype ι] [DecidableEq ι] in
lemma koszulD_apply (f : Fin c → MvPowerSeries ι R) (j : ℕ) (x : ↥(koszulDegree ι R c (j + 1)))
    (S : Finset (Fin c)) :
    (koszulD ι R c f j x).val S =
      ∑ i ∈ (S : Finset (Fin c))ᶜ, koszulSign R c S i • (f i * x.val (insert i S)) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `d² = 0`：符号对相消。 -/
lemma koszulRaw_koszulRaw (f : Fin c → MvPowerSeries ι R) {j : ℕ}
    {x : ↥(koszulDegree ι R c (j + 2))} (S : Finset (Fin c)) (hS : S.card = j) :
    koszulRaw ι R c f (koszulRaw ι R c f x.val) S = 0 := by
  classical
  have hmem : ∀ T : Finset (Fin c), T.card ≠ j + 2 → x.val T = 0 :=
    (mem_koszulDegree_iff ι R c).mp x.2
  have hxS : ∀ i : Fin c, i ∉ S → x.val (insert i S) = 0 := by
    intro i hi
    refine hmem _ fun hc => ?_
    rw [Finset.card_insert_of_notMem hi] at hc
    omega
  -- 展开内层微分；不属于 `S ∪ {i}` 的 `i'` 贡献为零，故只需对 `i' ∈ Sᶜ` 求和。
  have expand : ∀ i : Fin c, i ∈ (S : Finset (Fin c))ᶜ →
      koszulSign R c S i • (f i * koszulRaw ι R c f x.val (insert i S)) =
        ∑ i' ∈ (S : Finset (Fin c))ᶜ, koszulSign R c S i •
          (f i * (koszulSign R c (insert i S) i' • (f i' * x.val (insert i' (insert i S))))) := by
    intro i hi
    have hnot : i ∉ S := Finset.mem_compl.mp hi
    rw [koszulRaw_apply, Finset.mul_sum, Finset.smul_sum]
    have hsub : (insert i S : Finset (Fin c))ᶜ ⊆ (S : Finset (Fin c))ᶜ := fun a ha =>
      Finset.mem_compl.mpr fun hmem' => Finset.mem_compl.mp ha (Finset.mem_insert_of_mem hmem')
    refine Finset.sum_subset hsub ?_
    intro i' _ hi'
    have hmem' : i' ∈ insert i S := of_not_not fun h => hi' (Finset.mem_compl.mpr h)
    rw [Finset.insert_eq_of_mem hmem', hxS i hnot]
    simp
  rw [koszulRaw_apply, Finset.sum_congr rfl expand]
  have hprod : (∑ i ∈ (S : Finset (Fin c))ᶜ, ∑ i' ∈ (S : Finset (Fin c))ᶜ, koszulSign R c S i •
        (f i * (koszulSign R c (insert i S) i' • (f i' * x.val (insert i' (insert i S)))))) =
      ∑ p ∈ (S : Finset (Fin c))ᶜ ×ˢ (S : Finset (Fin c))ᶜ, koszulSign R c S p.1 •
        (f p.1 * (koszulSign R c (insert p.1 S) p.2 •
          (f p.2 * x.val (insert p.2 (insert p.1 S))))) :=
    (Finset.sum_product (S : Finset (Fin c))ᶜ (S : Finset (Fin c))ᶜ (fun p => koszulSign R c S p.1 •
      (f p.1 * (koszulSign R c (insert p.1 S) p.2 • (f p.2 * x.val (insert p.2 (insert p.1 S))))))).symm
  rw [hprod]
  apply Finset.sum_involution (fun p _ => (p.2, p.1))
  · intro a ha
    rcases a with ⟨i, i'⟩
    rcases Finset.mem_product.mp ha with ⟨h1, h2⟩
    have hi : i ∉ S := Finset.mem_compl.mp h1
    have hi' : i' ∉ S := Finset.mem_compl.mp h2
    simp only [MvPowerSeries.smul_eq_C_mul]
    by_cases hne : i' = i
    · rw [hne, Finset.insert_eq_of_mem (Finset.mem_insert_self i S), hxS i hi]
      simp
    · rw [Finset.insert_comm]
      have hsign : koszulSign R c S i * koszulSign R c (insert i S) i' =
          - (koszulSign R c S i' * koszulSign R c (insert i' S) i) := by
        rcases lt_trichotomy i i' with hlt | heq | hgt
        · rw [koszulSign_insert_of_lt R c S hi hlt, koszulSign_insert_of_gt R c S hlt]
          ring
        · exact absurd heq.symm hne
        · rw [koszulSign_insert_of_gt R c S hgt, koszulSign_insert_of_lt R c S hi' hgt]
          ring
      have e1 : MvPowerSeries.C (koszulSign R c S i) *
          (f i * (MvPowerSeries.C (koszulSign R c (insert i S) i') *
            (f i' * x.val (insert i (insert i' S))))) =
          MvPowerSeries.C (koszulSign R c S i * koszulSign R c (insert i S) i') *
          (f i * (f i' * x.val (insert i (insert i' S)))) := by rw [map_mul]; ring
      have e2 : MvPowerSeries.C (koszulSign R c S i') *
          (f i' * (MvPowerSeries.C (koszulSign R c (insert i' S) i) *
            (f i * x.val (insert i (insert i' S))))) =
          MvPowerSeries.C (koszulSign R c S i' * koszulSign R c (insert i' S) i) *
          (f i' * (f i * x.val (insert i (insert i' S)))) := by rw [map_mul]; ring
      rw [e1, e2, hsign, map_neg]
      ring
  · intro a ha hcon
    rcases a with ⟨i, i'⟩
    rcases Finset.mem_product.mp ha with ⟨h1, h2⟩
    have hi : i ∉ S := Finset.mem_compl.mp h1
    intro heq
    have hne : i' = i := congrArg Prod.fst heq
    apply hcon
    rw [hne]
    simp only [MvPowerSeries.smul_eq_C_mul]
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self i S), hxS i hi]
    simp
  · intro a ha
    rcases Finset.mem_product.mp ha with ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨h2, h1⟩
  · intro a ha
    rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `d² = 0`：Koszul 微分组成链复形。 -/
lemma koszulD_koszulD (f : Fin c → MvPowerSeries ι R) (j : ℕ)
    (x : ↥(koszulDegree ι R c (j + 2))) : koszulD ι R c f j (koszulD ι R c f (j + 1) x) = 0 := by
  apply Subtype.ext
  funext S
  by_cases hS : S.card = j
  · exact koszulRaw_koszulRaw ι R c f S hS
  · exact koszulDegree_zero_of_card ι R c _ hS

/-! ### 权分次 -/

/-- 基向量 `e_S` 的权：其方程的权之和。 -/
def basisWeight (ω : Fin c → ℤ) (S : Finset (Fin c)) : ℤ := ∑ i ∈ S, ω i

lemma basisWeight_insert (ω : Fin c → ℤ) {i : Fin c} (S : Finset (Fin c)) (h : i ∉ S) :
    basisWeight c ω (insert i S) = basisWeight c ω S + ω i := by
  rw [basisWeight, basisWeight, Finset.sum_insert h, add_comm]

/-- Koszul 复形上的逐权投影：分量 `S` 取权 `γ - wt(e_S)`。 -/
noncomputable def projK (w : ι → ℤ) (ω : Fin c → ℤ) (j : ℕ) (γ : ℤ) :
    ↥(koszulDegree ι R c j) →ₗ[R] ↥(koszulDegree ι R c j) where
  toFun x := ⟨fun S => projWeight w (γ - basisWeight c ω S) (x.val S),
    (mem_koszulDegree_iff ι R c).mpr fun S hS => by
      rw [koszulDegree_zero_of_card ι R c x hS]
      exact projWeight_zero w _⟩
  map_add' x y := by
    apply Subtype.ext
    funext S
    show projWeight w _ ((x.val + y.val) S) = projWeight w _ (x.val S) + projWeight w _ (y.val S)
    rw [Pi.add_apply, projWeight_add]
  map_smul' r x := by
    apply Subtype.ext
    funext S
    show projWeight w _ ((r • x.val) S) = r • projWeight w _ (x.val S)
    rw [Pi.smul_apply, projWeight_smul]

omit [DecidableEq ι] in
@[simp] lemma projK_idem (w : ι → ℤ) (ω : Fin c → ℤ) (j : ℕ) (γ : ℤ)
    (x : ↥(koszulDegree ι R c j)) :
    projK ι R c w ω j γ (projK ι R c w ω j γ x) = projK ι R c w ω j γ x := by
  apply Subtype.ext
  funext S
  exact projWeight_idem w _ _

omit [DecidableEq ι] in
/-- 微分保权：`projK γ ∘ d = d ∘ projK γ`，要求每个方程 `f i` 齐次且权为 `ω i`。 -/
lemma projK_koszulD (w : ι → ℤ) (f : Fin c → MvPowerSeries ι R) (ω : Fin c → ℤ)
    (hω : ∀ i, IsHomogeneousWeight w (ω i) (f i)) (j : ℕ) (γ : ℤ)
    (x : ↥(koszulDegree ι R c (j + 1))) :
    projK ι R c w ω j γ (koszulD ι R c f j x) =
      koszulD ι R c f j (projK ι R c w ω (j + 1) γ x) := by
  apply Subtype.ext
  funext S
  show projWeight w (γ - basisWeight c ω S) ((koszulD ι R c f j x).val S) =
    ∑ i ∈ (S : Finset (Fin c))ᶜ, koszulSign R c S i •
      (f i * projWeight w (γ - basisWeight c ω (insert i S)) (x.val (insert i S)))
  rw [koszulD_apply, projWeight_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ∉ S := Finset.mem_compl.mp hi
  rw [projWeight_smul, projWeight_mul_left w (f i) _ _ (hω i), basisWeight_insert c ω S h]
  have e : γ - basisWeight c ω S - ω i = γ - (basisWeight c ω S + ω i) := by omega
  rw [e]

end Koszul
end Harder
