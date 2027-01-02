import Harder.Algebra.CechWeight.WeightBound

/-!
# Z03 · 顶次局部上同调：单项式描述、权分次与权 1 消失（支集计算）

设 `R` 为非平凡交换环，`ι` 为有限线性序变量集，`S ⊆ ι`，`A = MvPowerSeries ι R`。

* `topBoundaries R S`：`Laurent S = A[1/x_S]` 中所有极大真子集 `S'`（`|S'| + 1 = |S|`）的局部化
  `A[1/x_{S'}]` 的像之和；当 `|S| ≥ 2` 时它恰是 Čech 微分在顶次前的像（`range_cechTopD`）。
  `topLocalCohomology R S := Laurent S ⧸ topBoundaries R S` 是 `S` 处的顶次局部上同调。
* 单项式描述（`mem_topBoundaries_iff`）：`x ∈ topBoundaries` 当且仅当 `x` 在所有 `S`-指数严格负的整数指数处
  系数为零。于是这些系数在商上良定义（`topCoeff`），且探测非零类（`exists_topCoeff_ne_zero`）。
* 权分次（`projTop`、`topCoeff_projTop`）与权 1 消失（`projTop_eq_zero_of_gt`、`projTop_eq_zero_of_lt`）：
  结合两侧权界，`a` 侧在权 `> -∑_{i∈S} w i` 处为零，`b` 侧在权 `< ∑_{i∈S} (-w i)` 处为零；
  计入 Koszul 向量后两侧的权 1 分量都为零（`projTop_weightOne_eq_zero`、`projTop_weightOne_eq_zero'`）。
* 有界总次数：`|S| ≤ p` 时 `p` 次 Čech 项是平凡模。
-/

open scoped BigOperators

namespace Harder

variable {ι R : Type*} [CommRing R]

/-! ### 系数探测 -/

section Detect

variable [DecidableEq ι] [Nontrivial R]

/-- `S` 之外的变量指数为负处系数为零：`Laurent S` 只反转变量 `S`。 -/
lemma laurentCoeff_of_neg_of_notMem (S : Finset ι) (β : ι →₀ ℤ) (i : ι) (hi : i ∉ S) (h : β i < 0)
    (x : Laurent (R := R) S) : laurentCoeff S β x = 0 := by
  refine Localization.induction_on x ?_
  rintro ⟨F, s⟩
  rw [laurentCoeff_mk, psExt_of_neg _ _]
  intro hnn
  have h1 := hnn i
  have h0 : (expOf S s) i = 0 :=
    not_not.mp ((Finsupp.mem_support_iff (f := expOf S s) (a := i)).not.mp fun hs => hi (support_expOf s hs))
  rw [Finsupp.add_apply, intExp_apply, h0] at h1
  omega

/-- 非零的 Laurent 分式被某个整数指数处的系数探测。 -/
lemma laurentCoeff_exists_ne_zero (S : Finset ι) {x : Laurent (R := R) S} (hx : x ≠ 0) :
    ∃ β : ι →₀ ℤ, laurentCoeff S β x ≠ 0 := by
  induction x using Localization.induction_on with
  | H y =>
    obtain ⟨F, s⟩ := y
    have hF : F ≠ 0 := by
      intro h0
      apply hx
      rw [h0]
      exact Localization.mk_zero s
    have hex : ∃ γ : ι →₀ ℕ, MvPowerSeries.coeff γ F ≠ 0 := by
      refine Classical.byContradiction (fun hcon => hF ?_)
      refine MvPowerSeries.ext (fun d => ?_)
      simp only [MvPowerSeries.coeff_zero]
      by_contra hne
      exact hcon ⟨d, hne⟩
    obtain ⟨γ, hγ⟩ := hex
    refine ⟨intExp γ - intExp (expOf S s), ?_⟩
    rw [laurentCoeff_mk, sub_add_cancel, psExt_of_nonneg _ _ (fun i => intExp_nonneg γ i),
      toNatExp_intExp]
    exact hγ

/-- `Laurent S` 中元素的系数在 `S` 之外指数非负。 -/
lemma nonneg_of_laurentCoeff_ne_zero (S : Finset ι) {β : ι →₀ ℤ} {x : Laurent (R := R) S} (i : ι)
    (hi : i ∉ S) (h : laurentCoeff S β x ≠ 0) : 0 ≤ β i := by
  induction x using Localization.induction_on with
  | H y =>
    obtain ⟨F, s⟩ := y
    rw [laurentCoeff_mk] at h
    have h0 : (expOf S s) i = 0 :=
      not_not.mp ((Finsupp.mem_support_iff (f := expOf S s) (a := i)).not.mp fun hs => hi (support_expOf s hs))
    by_contra hneg
    have hlt : β i < 0 := lt_of_not_ge hneg
    refine h (psExt_of_neg _ _ (fun hnn => ?_))
    have h1 := hnn i
    rw [Finsupp.add_apply, intExp_apply, h0] at h1
    omega

/-- 非零元素有系数探测，且探测指数在 `S` 之外非负。 -/
lemma exists_laurentCoeff_ne_zero (S : Finset ι) {x : Laurent (R := R) S} (hx : x ≠ 0) :
    ∃ β : ι →₀ ℤ, laurentCoeff S β x ≠ 0 ∧ ∀ i ∉ S, 0 ≤ β i := by
  obtain ⟨β, hβ⟩ := laurentCoeff_exists_ne_zero S hx
  exact ⟨β, hβ, fun i hi => nonneg_of_laurentCoeff_ne_zero S i hi hβ⟩

/-- `projLaurent` 在整数指数处的系数只在权 `intWeight w β` 处非零。 -/
lemma laurentCoeff_projLaurent [Fintype ι] (w : ι → ℤ) (S : Finset ι) (γ : ℤ) (β : ι →₀ ℤ)
    (x : Laurent (R := R) S) :
    laurentCoeff S β (projLaurent w S γ x) =
      if intWeight w β = γ then laurentCoeff S β x else 0 := by
  refine Localization.induction_on x ?_
  rintro ⟨F, s⟩
  show laurentCoeff S β (projLaurent w S γ (Localization.mk F s)) =
    if intWeight w β = γ then laurentCoeff S β (Localization.mk F s) else 0
  rw [projLaurent_mk, laurentCoeff_mk, laurentCoeff_mk]
  by_cases hnn : ∀ i, 0 ≤ (β + intExp (expOf S s)) i
  · rw [psExt_of_nonneg _ _ hnn, psExt_of_nonneg _ _ hnn, coeff_projWeight]
    have hmono : monoWeight w (toNatExp (β + intExp (expOf S s))) = intWeight w β + invWeight w S s := by
      unfold invWeight
      rw [← intWeight_intExp, intExp_toNatExp_eq_iff _ |>.mpr hnn, intWeight_add, intWeight_intExp]
    rw [hmono]
    by_cases hγ : intWeight w β = γ
    · rw [ite_eq_left (by omega), ite_eq_left hγ]
    · rw [ite_eq_right (by omega), ite_eq_right hγ]
  · rw [psExt_of_neg _ _ hnn]
    by_cases hγ : intWeight w β = γ
    · rw [ite_eq_left hγ, psExt_of_neg _ _ hnn]
    · rw [ite_eq_right hγ]

end Detect

/-! ### 顶次局部上同调 -/

section Top

variable [DecidableEq ι] [Nontrivial R]

omit [DecidableEq ι] [Nontrivial R] in
lemma range_le_iff_forall {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} {p : Submodule R N} : LinearMap.range f ≤ p ↔ ∀ x, f x ∈ p := by
  constructor
  · intro h x
    exact h (LinearMap.mem_range.mpr ⟨x, rfl⟩)
  · intro h x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact h y

/-- |T| + 1 = |S|、T ⊆ S 时 T 是 S 去掉一点。 -/
lemma exists_erase_eq_of_card_add_one {S T : Finset ι} (hsub : T ⊆ S)
    (hcard : T.card + 1 = S.card) : ∃ i ∈ S, S.erase i = T := by
  obtain ⟨i, hi, hiT⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := S) (by omega)
  refine ⟨i, hi, ?_⟩
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hsub, hiT⟩) ?_).symm
  rw [Finset.card_erase_of_mem hi]
  omega

/-- 顶次边界：所有极大真子集局部化的像之和。 -/
noncomputable def topBoundaries (S : Finset ι) : Submodule R (Laurent (R := R) S) :=
  ⨆ S' : {S' : Finset ι // S' ⊆ S ∧ S'.card + 1 = S.card},
    LinearMap.range (laurentIncl (R := R) S'.2.1)

/-- `S` 处的顶次局部上同调。 -/
abbrev topLocalCohomology (S : Finset ι) := Laurent (R := R) S ⧸ topBoundaries (R := R) S

omit [DecidableEq ι] [Nontrivial R] in
lemma mem_topBoundaries_iff_iSup {S : Finset ι} {x : Laurent (R := R) S} :
    x ∈ topBoundaries (R := R) S ↔ ∀ N : Submodule R (Laurent (R := R) S),
      (∀ S' : {S' : Finset ι // S' ⊆ S ∧ S'.card + 1 = S.card},
        LinearMap.range (laurentIncl (R := R) S'.2.1) ≤ N) → x ∈ N :=
  Submodule.mem_iSup _

/-- 顶次 Čech 项上的线性映射：在唯一的 `|S|` 元子集 `S` 处取值。 -/
noncomputable def cechTopMap (S : Finset ι) (p : ℕ) (hp : S.card = p + 1) :
    cechTerm R S p →ₗ[R] Laurent (R := R) S where
  toFun x := x ⟨S, subset_rfl, hp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 顶次 Čech 项与 `Laurent S` 的等同：`p + 1 = |S|` 时 `p+1` 元子集只有 `S`。 -/
noncomputable def cechTopEquiv (S : Finset ι) (p : ℕ) (hp : S.card = p + 1) :
    cechTerm R S p ≃ₗ[R] Laurent (R := R) S :=
  LinearEquiv.ofBijective (cechTopMap (R := R) S p hp)
    (And.intro
      (fun x y hxy => by
        funext a
        have ha : a = ⟨S, subset_rfl, hp⟩ :=
          Subtype.ext (Finset.eq_of_subset_of_card_le a.2.1 (by show S.card ≤ ↑a.1.card; omega))
        rw [ha]
        exact hxy)
      (fun x => Exists.intro
        (fun a : {S' : Finset ι // S' ⊆ S ∧ S'.card = p + 1} =>
          if h : a = (⟨S, subset_rfl, hp⟩ : {S' : Finset ι // S' ⊆ S ∧ S'.card = p + 1}) then
            cast (congrArg (fun a : {S' : Finset ι // S' ⊆ S ∧ S'.card = p + 1} => Laurent (R := R) ↑a.1) h).symm x else 0)
        (by
          show dite ((⟨S, subset_rfl, hp⟩ : {S' : Finset ι // S' ⊆ S ∧ S'.card = p + 1}) = ⟨S, subset_rfl, hp⟩)
            (fun h => cast (congrArg (fun a : {S' : Finset ι // S' ⊆ S ∧ S'.card = p + 1} => Laurent (R := R) ↑a.1) h).symm x)
            (fun _ => 0) = x
          rw [dite_eq_left rfl]
          rfl)))

variable [LinearOrder ι]

/-- 顶次微分：Čech 微分在顶次前的项上的取值，等同于到 `Laurent S` 的映射。 -/
noncomputable def cechTopD (S : Finset ι) (hS : 2 ≤ S.card) : cechTerm R S (S.card - 2) →ₗ[R] Laurent (R := R) S :=
  (cechTopEquiv (R := R) S (S.card - 2 + 1) (by omega)).toLinearMap ∘ₗ cechD R S (S.card - 2)

/-- 顶次指标：`|S|` 元子集 `S` 本身，作为 `(p + 1) + 1` 元子集。 -/
abbrev topIndex (S : Finset ι) (p : ℕ) (hp : S.card = p + 1 + 1) :
    {T : Finset ι // T ⊆ S ∧ T.card = p + 1 + 1} := ⟨S, subset_rfl, hp⟩

omit [Nontrivial R] in
lemma cechTopD_apply (S : Finset ι) (hS : 2 ≤ S.card) (y : cechTerm R S (S.card - 2))
    (htop : S.card = S.card - 2 + 1 + 1) :
    cechTopD S hS y = ∑ i : ↥S, cechSign R S i.1 •
      laurentIncl (R := R) (Finset.erase_subset i.1 S)
        (y (eraseSub (topIndex S (S.card - 2) htop) i.1 i.2)) := by
  show cechD R S (S.card - 2) y (topIndex S (S.card - 2) htop) = _
  rw [cechD_apply]

omit [DecidableEq ι] [Nontrivial R] [LinearOrder ι] in
lemma laurentIncl_cast {S T : Finset ι} (e : S = T) {U : Finset ι} (h : T ⊆ U)
    (z : Laurent (R := R) S) :
    laurentIncl (R := R) h (cast (congrArg (fun U : Finset ι => Laurent (R := R) U) e) z) =
      laurentIncl (R := R) (e ▸ h) z := by
  subst e
  rfl

omit [DecidableEq ι] [Nontrivial R] in
/-- 位置符号自乘为一。 -/
lemma cechSign_mul_self (S : Finset ι) (i : ι) : cechSign R S i * cechSign R S i = 1 := by
  unfold cechSign
  rw [← pow_add, ← Nat.two_mul, pow_mul, pow_two, neg_mul_neg, one_mul, one_pow]

omit [Nontrivial R] in
/-- 当 `|S| ≥ 2` 时，顶次边界恰是 Čech 微分在顶次前的像。 -/
lemma range_cechTopD (S : Finset ι) (hS : 2 ≤ S.card) :
    LinearMap.range (cechTopD S hS) = topBoundaries (R := R) S := by
  have htop : S.card = S.card - 2 + 1 + 1 := by omega
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    rw [cechTopD_apply S hS y htop]
    refine (mem_topBoundaries_iff_iSup).mpr (fun N hN => ?_)
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact hN ⟨S.erase i.1, Finset.erase_subset i.1 S, by rw [Finset.card_erase_of_mem i.2]; omega⟩
      (LinearMap.mem_range.mpr ⟨_, rfl⟩)
  · refine iSup_le_iff.mpr (fun S' => ?_)
    intro z hz
    obtain ⟨z₀, rfl⟩ := LinearMap.mem_range.mp hz
    obtain ⟨i₀, hi₀, hi₀T⟩ := exists_erase_eq_of_card_add_one S'.2.1 S'.2.2
    have hi₀S : i₀ ∈ S := hi₀
    refine ⟨fun E' => dite (E'.1 = S'.1) (fun hE =>
        cechSign R S i₀ • cast (congrArg (fun U : Finset ι => Laurent (R := R) U) hE.symm) z₀)
      (fun _ => 0), ?_⟩
    rw [cechTopD_apply S hS _ htop]
    rw [Finset.sum_eq_single ⟨i₀, hi₀S⟩ (fun b _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · show cechSign R S i₀ • laurentIncl (R := R) (Finset.erase_subset i₀ S)
        (dite ((eraseSub (topIndex S (S.card - 2) htop) i₀ hi₀S).1 = S'.1)
          (fun hE => cechSign R S i₀ •
            cast (congrArg (fun U : Finset ι => Laurent (R := R) U) hE.symm) z₀)
          (fun _ => 0)) = laurentIncl (R := R) S'.2.1 z₀
      rw [dite_eq_left (c := (eraseSub (topIndex S (S.card - 2) htop) i₀ hi₀S).1 = S'.1)
        (by rw [eraseSub_val]; exact hi₀T)]
      rw [map_smul, smul_smul, cechSign_mul_self, one_smul]
      exact laurentIncl_cast hi₀T.symm (Finset.erase_subset i₀ S) z₀
    · show cechSign R S b.1 • laurentIncl (R := R) (Finset.erase_subset b.1 S)
        (dite ((eraseSub (topIndex S (S.card - 2) htop) b.1 b.2).1 = S'.1)
          (fun hE => cechSign R S i₀ •
            cast (congrArg (fun U : Finset ι => Laurent (R := R) U) hE.symm) z₀)
          (fun _ => 0)) = 0
      have hne' : b.1 ≠ i₀ := fun h => hne (Subtype.ext h)
      rw [dite_eq_right (c := (eraseSub (topIndex S (S.card - 2) htop) b.1 b.2).1 = S'.1)
        (by
          rw [eraseSub_val]
          intro heq
          exact hne' ((Finset.erase_inj S b.2).mp (heq.trans hi₀T.symm))), map_zero, smul_zero]

omit [LinearOrder ι] in
/-- 顶次边界在所有 `S`-指数严格负处的系数为零。 -/
lemma laurentCoeff_mem_topBoundaries (S : Finset ι) (β : ι →₀ ℤ) (hβ : ∀ i ∈ S, β i < 0)
    {x : Laurent (R := R) S} (hx : x ∈ topBoundaries (R := R) S) : laurentCoeff S β x = 0 := by
  have h := (mem_topBoundaries_iff_iSup.mp hx) (LinearMap.ker (laurentCoeff (R := R) S β))
    (fun S' => ?_)
  · exact LinearMap.mem_ker.mp h
  · rw [range_le_iff_forall]
    intro z₀
    rw [LinearMap.mem_ker, laurentCoeff_laurentIncl]
    obtain ⟨i, hi, hiS'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S'.1) (t := S) (by omega)
    exact laurentCoeff_of_neg_of_notMem S'.1 β i hiS' (hβ i hi) z₀

end Top

/-! ### 单项式描述 -/

section Mono

variable [DecidableEq ι]

/-- 指数 `d` 中已达到分母指数 `α` 的 `S`-变量集。 -/
noncomputable def reachedSet (α : ι →₀ ℕ) (S : Finset ι) (d : ι →₀ ℕ) : Finset ι :=
  S.filter (fun i => α i ≤ d i)

omit [DecidableEq ι] in
lemma reachedSet_subset (α : ι →₀ ℕ) (S : Finset ι) (d : ι →₀ ℕ) : reachedSet α S d ⊆ S :=
  Finset.filter_subset _ _

omit [DecidableEq ι] in
lemma reachedSet_mem (α : ι →₀ ℕ) (S : Finset ι) (d : ι →₀ ℕ) (i : ι) :
    i ∈ reachedSet α S d ↔ (i ∈ S ∧ α i ≤ d i) := by
  simp [reachedSet, Finset.mem_filter]

/-- `F` 中达到集为 `I` 的单项式之和。 -/
noncomputable def piece (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (S : Finset ι) (I : Finset ι) : MvPowerSeries ι R :=
  fun d => if reachedSet α S d = I then F d else 0

lemma piece_apply (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (S : Finset ι) (I : Finset ι)
    (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (piece F α S I) = if reachedSet α S d = I then MvPowerSeries.coeff d F else 0 :=
  rfl

/-- 分块之和还原 `F`。 -/
lemma sum_piece (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (S : Finset ι) :
    ∑ I ∈ S.powerset, piece F α S I = F := by
  ext d
  rw [map_sum]
  rw [Finset.sum_eq_single (reachedSet α S d)
    (fun I _ hne => by rw [piece_apply, ite_eq_right (fun h => hne h.symm)])
    (fun h => absurd (Finset.mem_powerset.mpr (reachedSet_subset α S d)) h)]
  rw [piece_apply, ite_eq_left rfl]

/-- `I = ∅` 的分块：若 `F` 在所有 `S`-变量上都未达到分母指数的单项式处为零，则该分块为零。 -/
lemma piece_empty_eq_zero (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (S : Finset ι)
    (h : ∀ d : ι →₀ ℕ, (∀ i ∈ S, d i < α i) → F d = 0) : piece F α S ∅ = 0 := by
  ext d
  show (if reachedSet α S d = ∅ then F d else 0) = (0 : R)
  by_cases he : reachedSet α S d = ∅
  · rw [ite_eq_left he]
    refine h d (fun i hi => ?_)
    have hni := (Finset.filter_eq_empty_iff.mp he) hi
    exact lt_of_not_ge hni
  · rw [ite_eq_right he]

omit [DecidableEq ι] in
/-- 系数探测：若所有 `S`-指数全负处的 Laurent 系数为零，则未达到分母指数的单项式系数为零。 -/
lemma coeff_eq_zero_of_laurentCoeff (F : MvPowerSeries ι R) (α : ι →₀ ℕ) {S : Finset ι}
    (h : ∀ β : ι →₀ ℤ, (∀ i ∈ S, β i < 0) → psExt F (β + intExp α) = 0)
    (d : ι →₀ ℕ) (hd : ∀ i ∈ S, d i < α i) : F d = 0 := by
  have h1 := h (intExp d - intExp α) (fun i hi => by
    rw [Finsupp.sub_apply, intExp_apply, intExp_apply]
    have := hd i hi
    omega)
  rw [sub_add_cancel] at h1
  rw [psExt_of_nonneg _ _ (fun i => intExp_nonneg d i), toNatExp_intExp] at h1
  exact h1

/-- 分块 `F_I` 除以单项式 `x^{α_I}`。 -/
noncomputable def quotientPiece (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (S : Finset ι) (I : Finset ι) :
    MvPowerSeries ι R :=
  fun e => piece F α S I (e + α.filter (fun i => i ∈ I))

lemma mono_mul_quotientPiece (F : MvPowerSeries ι R) (α : ι →₀ ℕ) (S : Finset ι) (I : Finset ι) :
    mono R (α.filter (fun i => i ∈ I)) * quotientPiece F α S I = piece F α S I := by
  ext d
  rw [coeff_mono_mul]
  by_cases hle : α.filter (fun i => i ∈ I) ≤ d
  · rw [ite_eq_left hle]
    have hadd : d - α.filter (fun i => i ∈ I) + α.filter (fun i => i ∈ I) = d := by
      rw [add_comm]
      exact add_tsub_cancel_of_le hle
    show piece F α S I (d - α.filter (fun i => i ∈ I) + α.filter (fun i => i ∈ I)) = _
    rw [hadd]
    rfl
  · rw [ite_eq_right hle]
    have hne : reachedSet α S d ≠ I := by
      intro heq
      apply hle
      rw [Finsupp.le_def]
      intro a
      rw [Finsupp.filter_apply]
      by_cases ha : a ∈ I
      · rw [ite_eq_left ha]
        exact (reachedSet_mem α S d a).mp (heq ▸ ha) |>.2
      · rw [ite_eq_right ha]
        exact Nat.zero_le _
    show (0 : R) = (if reachedSet α S d = I then F d else 0)
    rw [ite_eq_right hne]

/-- 分母指数的互补分解。 -/
lemma filter_compl_add (α : ι →₀ ℕ) {S I : Finset ι} (hαS : ∀ j ∈ α.support, j ∈ S) :
    α.filter (fun j => j ∈ S \ I) + α.filter (fun j => j ∈ I) = α := by
  ext j
  rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h1 : j ∈ S \ I
  · rw [ite_eq_left h1, ite_eq_right (fun h => (Finset.mem_sdiff.mp h1).2 h), add_zero]
  · by_cases h2 : j ∈ I
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right h1, ite_eq_right h2]
      have hjS : j ∉ S := fun hs => h1 (Finset.mem_sdiff.mpr ⟨hs, h2⟩)
      have h0 : α j = 0 :=
        not_not.mp (Finsupp.mem_support_iff.not.mp (fun hs => hjS (hαS j hs)))
      rw [add_zero]
      exact h0.symm

omit [DecidableEq ι] in
lemma mk_eq_smul_mk_one {S : Finset ι} (a : MvPowerSeries ι R) (s : ↥(invSubmonoid (R := R) S)) :
    Localization.mk a s = a • (Localization.mk (1 : MvPowerSeries ι R) s) := by
  rw [Localization.smul_mk, smul_eq_mul, mul_one]

/-- 单项式描述：`x` 是顶次边界当且仅当它在所有 `S`-指数严格负的整数指数处系数为零。 -/
lemma mem_topBoundaries_iff [Nontrivial R] (S : Finset ι) {x : Laurent (R := R) S} :
    x ∈ topBoundaries (R := R) S ↔ ∀ β : ι →₀ ℤ, (∀ i ∈ S, β i < 0) → laurentCoeff S β x = 0 := by
  constructor
  · intro hx β hβ
    exact laurentCoeff_mem_topBoundaries S β hβ hx
  · intro h
    revert h
    refine Localization.induction_on x (fun ⟨F, s⟩ => ?_)
    intro h
    have h' : ∀ β : ι →₀ ℤ, (∀ i ∈ S, β i < 0) → psExt F (β + intExp (expOf S s)) = 0 :=
      fun β hβ => (laurentCoeff_mk S β F s).trans (h β hβ)
    show Localization.mk F s ∈ topBoundaries (R := R) S
    have hcoef : ∀ d : ι →₀ ℕ, (∀ i ∈ S, d i < expOf S s i) → F d = 0 :=
        coeff_eq_zero_of_laurentCoeff F (expOf S s) h'
    have hzero : piece F (expOf S s) S ∅ = 0 := piece_empty_eq_zero F (expOf S s) S hcoef
    have h1 : ∀ I ∈ S.powerset,
        mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I =
          piece F (expOf S s) S I :=
      fun I _ => mono_mul_quotientPiece F (expOf S s) S I
    have hsum : F = ∑ I ∈ S.powerset.erase ∅,
        mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I := by
      calc F = ∑ I ∈ S.powerset, piece F (expOf S s) S I := (sum_piece F (expOf S s) S).symm
        _ = ∑ I ∈ S.powerset,
            mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I :=
          Finset.sum_congr rfl (fun I hI => (h1 I hI).symm)
        _ = ∑ I ∈ S.powerset.erase ∅,
            mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I :=
          (Finset.sum_erase _ (by rw [h1 ∅ (Finset.mem_powerset.mpr (Finset.empty_subset S)), hzero])).symm
    have hz : ∀ I ∈ S.powerset.erase ∅,
        Localization.mk (mono R ((expOf S s).filter (fun i => i ∈ I)) *
          quotientPiece F (expOf S s) S I) s ∈ topBoundaries (R := R) S := by
      intro I hI
      have hIS : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hI).2
      have hIne : I ≠ ∅ := (Finset.mem_erase.mp hI).1
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, i₀ ∈ I :=
        (Finset.nonempty_iff_ne_empty.mpr hIne).exists_mem
      have hi₀S : i₀ ∈ S := hIS hi₀
      have hmem : mono R ((expOf S s).filter (fun i => i ∈ S \ I)) ∈
          invSubmonoid (R := R) (S.erase i₀) := by
        refine mem_invSubmonoid.mpr ⟨(expOf S s).filter (fun i => i ∈ S \ I), ?_, rfl⟩
        intro j hj
        have hj' : ((expOf S s).filter (fun i => i ∈ S \ I)) j ≠ 0 := Finsupp.mem_support_iff.mp hj
        rw [Finsupp.filter_apply] at hj'
        by_cases hc : j ∈ S \ I
        · exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hc).2 (heq ▸ hi₀),
            (Finset.mem_sdiff.mp hc).1⟩
        · exact absurd (ite_eq_right hc) hj'
      have key : Localization.mk (mono R ((expOf S s).filter (fun i => i ∈ I)) *
            quotientPiece F (expOf S s) S I) s =
          laurentIncl (R := R) (Finset.erase_subset i₀ S)
            (Localization.mk (quotientPiece F (expOf S s) S I)
              ⟨mono R ((expOf S s).filter (fun i => i ∈ S \ I)), hmem⟩) := by
        rw [laurentIncl_mk]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_one, one_mul]
        show (mono R ((expOf S s).filter (fun i => i ∈ S \ I)) *
            (mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I)) =
          ((s : MvPowerSeries ι R) * quotientPiece F (expOf S s) S I)
        rw [← mono_expOf s, ← mul_assoc, ← mono_add, filter_compl_add (expOf S s) (fun i hi => support_expOf s hi)]
      have hcard : (S.erase i₀).card + 1 = S.card := by
        rw [Finset.card_erase_of_mem hi₀S]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i₀, hi₀S⟩)
      refine (mem_topBoundaries_iff_iSup).mpr (fun N hN => ?_)
      rw [key]
      exact hN ⟨S.erase i₀, Finset.erase_subset i₀ S, hcard⟩ (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    rw [hsum]
    have hmk : Localization.mk (∑ I ∈ S.powerset.erase ∅,
          mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I) s =
        ∑ I ∈ S.powerset.erase ∅,
          Localization.mk (mono R ((expOf S s).filter (fun i => i ∈ I)) *
            quotientPiece F (expOf S s) S I) s := by
      calc Localization.mk (∑ I ∈ S.powerset.erase ∅,
            mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I) s
          = (∑ I ∈ S.powerset.erase ∅,
              mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I) •
              (Localization.mk (1 : MvPowerSeries ι R) s) :=
            mk_eq_smul_mk_one _ _
        _ = ∑ I ∈ S.powerset.erase ∅,
              (mono R ((expOf S s).filter (fun i => i ∈ I)) * quotientPiece F (expOf S s) S I) •
                (Localization.mk (1 : MvPowerSeries ι R) s) :=
            Finset.sum_smul
        _ = ∑ I ∈ S.powerset.erase ∅,
              Localization.mk (mono R ((expOf S s).filter (fun i => i ∈ I)) *
                quotientPiece F (expOf S s) S I) s :=
          Finset.sum_congr rfl (fun I _ => (mk_eq_smul_mk_one _ _).symm)
    rw [hmk]
    exact Submodule.sum_mem _ hz

end Mono

/-! ### 权分次与权 1 消失 -/

section Weight

variable [DecidableEq ι] [Nontrivial R] [Fintype ι]

/-- 顶次局部上同调在整数指数 `β`（`S`-指数全负）处的系数，良定义。 -/
noncomputable def topCoeff (S : Finset ι) (β : ι →₀ ℤ) (hβ : ∀ i ∈ S, β i < 0) :
    topLocalCohomology (R := R) S →ₗ[R] R :=
  (topBoundaries (R := R) S).liftQ (laurentCoeff (R := R) S β)
    (fun _ hx => LinearMap.mem_ker.mpr (laurentCoeff_mem_topBoundaries S β hβ hx))

omit [Fintype ι] in
lemma topCoeff_mk (S : Finset ι) (β : ι →₀ ℤ) (hβ : ∀ i ∈ S, β i < 0) (x : Laurent (R := R) S) :
    topCoeff (R := R) S β hβ (Submodule.Quotient.mk x) = laurentCoeff S β x :=
  rfl

omit [Fintype ι] in
/-- 非零类被某个系数探测。 -/
lemma exists_topCoeff_ne_zero (S : Finset ι) {c : topLocalCohomology (R := R) S} (hc : c ≠ 0) :
    ∃ (β : ι →₀ ℤ) (hβ : ∀ i ∈ S, β i < 0), topCoeff (R := R) S β hβ c ≠ 0 := by
  revert hc
  refine Submodule.Quotient.induction_on _ c ?_
  rintro x hc
  have hx : x ∉ topBoundaries (R := R) S :=
    (Submodule.Quotient.mk_eq_zero (topBoundaries (R := R) S)).not.mp hc
  rw [mem_topBoundaries_iff, not_forall] at hx
  obtain ⟨β, hβ⟩ := hx
  rw [not_imp] at hβ
  obtain ⟨hβneg, hβne⟩ := hβ
  exact ⟨β, hβneg, by rw [topCoeff_mk]; exact hβne⟩

/-- 逐权投影保持顶次边界。 -/
lemma projLaurent_mem_topBoundaries (w : ι → ℤ) (S : Finset ι) (γ : ℤ) {x : Laurent (R := R) S}
    (hx : x ∈ topBoundaries (R := R) S) : projLaurent w S γ x ∈ topBoundaries (R := R) S := by
  refine (mem_topBoundaries_iff_iSup).mpr (fun N hN => ?_)
  refine (mem_topBoundaries_iff_iSup.mp hx) (Submodule.comap (projLaurent w S γ) N) (fun S' => ?_)
  rw [range_le_iff_forall]
  intro z₀
  show projLaurent w S γ (laurentIncl (R := R) S'.2.1 z₀) ∈ N
  rw [projLaurent_laurentIncl]
  exact hN S' (LinearMap.mem_range.mpr ⟨projLaurent w S'.1 γ z₀, rfl⟩)

/-- 顶次局部上同调上的逐权投影。 -/
noncomputable def projTop (w : ι → ℤ) (S : Finset ι) (γ : ℤ) :
    topLocalCohomology (R := R) S →ₗ[R] topLocalCohomology (R := R) S :=
  (topBoundaries (R := R) S).mapQ (topBoundaries (R := R) S) (projLaurent w S γ)
    (fun _ hx => projLaurent_mem_topBoundaries w S γ hx)

lemma projTop_mk (w : ι → ℤ) (S : Finset ι) (γ : ℤ) (x : Laurent (R := R) S) :
    projTop (R := R) w S γ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (projLaurent w S γ x) :=
  rfl

/-- 顶次局部上同调的系数按权分次：`topCoeff β` 在权 `intWeight w β` 之外为零。 -/
lemma topCoeff_projTop (w : ι → ℤ) (S : Finset ι) (γ : ℤ) (β : ι →₀ ℤ) (hβ : ∀ i ∈ S, β i < 0)
    (hγ : intWeight w β ≠ γ) (c : topLocalCohomology (R := R) S) :
    topCoeff (R := R) S β hβ (projTop (R := R) w S γ c) = 0 := by
  refine Submodule.Quotient.induction_on _ c (fun x => ?_)
  rw [projTop_mk, topCoeff_mk, laurentCoeff_projLaurent, ite_eq_right hγ]

/-- `a` 侧权界：顶次局部上同调在权 `γ > -∑_{i∈S} w i` 处为零。 -/
lemma projTop_eq_zero_of_gt (w : ι → ℤ) (S : Finset ι) (γ : ℤ)
    (hS : ∀ i ∈ S, w i = 1 ∨ w i = 2) (hout : ∀ i ∉ S, w i ≤ -1)
    (hγ : -(∑ i ∈ S, w i) < γ) : projTop (R := R) w S γ = 0 := by
  refine LinearMap.ext (fun c => ?_)
  show projTop (R := R) w S γ c = 0
  refine Submodule.Quotient.induction_on _ c (fun x => ?_)
  rw [projTop_mk, Submodule.Quotient.mk_eq_zero, mem_topBoundaries_iff]
  intro β hβ
  rw [laurentCoeff_projLaurent]
  by_cases hwi : intWeight w β = γ
  · by_cases hβout : ∀ i ∉ S, 0 ≤ β i
    · exfalso
      have hb := intWeight_le_neg_support w β S hS hout (fun i hi => by have := hβ i hi; omega) hβout
      omega
    · obtain ⟨i, hi⟩ := not_forall.mp hβout
      rw [not_imp] at hi
      rw [ite_eq_left hwi]
      exact laurentCoeff_of_neg_of_notMem S β i hi.1 (lt_of_not_ge hi.2) x
  · rw [ite_eq_right hwi]

/-- `b` 侧权界：顶次局部上同调在权 `γ < ∑_{i∈S} (-w i)` 处为零。 -/
lemma projTop_eq_zero_of_lt (w : ι → ℤ) (S : Finset ι) (γ : ℤ)
    (hS : ∀ i ∈ S, w i = -1 ∨ w i = -2) (hout : ∀ i ∉ S, 1 ≤ w i)
    (hγ : γ < ∑ i ∈ S, (-w i)) : projTop (R := R) w S γ = 0 := by
  refine LinearMap.ext (fun c => ?_)
  show projTop (R := R) w S γ c = 0
  refine Submodule.Quotient.induction_on _ c (fun x => ?_)
  rw [projTop_mk, Submodule.Quotient.mk_eq_zero, mem_topBoundaries_iff]
  intro β hβ
  rw [laurentCoeff_projLaurent]
  by_cases hwi : intWeight w β = γ
  · by_cases hβout : ∀ i ∉ S, 0 ≤ β i
    · exfalso
      have hb := neg_support_le_intWeight w β S hS hout (fun i hi => by have := hβ i hi; omega) hβout
      omega
    · obtain ⟨i, hi⟩ := not_forall.mp hβout
      rw [not_imp] at hi
      rw [ite_eq_left hwi]
      exact laurentCoeff_of_neg_of_notMem S β i hi.1 (lt_of_not_ge hi.2) x
  · rw [ite_eq_right hwi]

/-- `a` 侧权 1 消失：加上 Koszul 向量的权 `κ ≤ ∑_{i∈S} w i` 后，顶次局部上同调的权 1 分量为零。 -/
lemma projTop_weightOne_eq_zero (w : ι → ℤ) (S : Finset ι) (κ : ℤ)
    (hS : ∀ i ∈ S, w i = 1 ∨ w i = 2) (hout : ∀ i ∉ S, w i ≤ -1) (hκ : κ ≤ ∑ i ∈ S, w i) :
    projTop (R := R) w S (1 - κ) = 0 :=
  projTop_eq_zero_of_gt w S (1 - κ) hS hout (by omega)

/-- `b` 侧权 1 消失：减去 Koszul 向量的权 `κ`（`κ + 2 ≤ ∑_{i∈S} (-w i)`）后，顶次局部上同调的权 1 分量为零。 -/
lemma projTop_weightOne_eq_zero' (w : ι → ℤ) (S : Finset ι) (κ : ℤ)
    (hS : ∀ i ∈ S, w i = -1 ∨ w i = -2) (hout : ∀ i ∉ S, 1 ≤ w i)
    (hκ : κ + 2 ≤ ∑ i ∈ S, (-w i)) :
    projTop (R := R) w S (1 + κ) = 0 :=
  projTop_eq_zero_of_lt w S (1 + κ) hS hout (by omega)

/-- `a` 侧权 1 消失的计数形式：`κ ≤ |S₁| + 2|S₂|`。 -/
lemma projTop_weightOne_eq_zero'' (w : ι → ℤ) (S : Finset ι) (κ : ℤ)
    (hS : ∀ i ∈ S, w i = 1 ∨ w i = 2) (hout : ∀ i ∉ S, w i ≤ -1)
    (hκ : κ ≤ ((S.filter (fun i => w i = 1)).card : ℤ) + 2 * ((S.filter (fun i => w i = 2)).card : ℤ)) :
    projTop (R := R) w S (1 - κ) = 0 := by
  refine projTop_weightOne_eq_zero w S κ hS hout ?_
  rw [sum_weight_eq_card_two w S hS]
  exact hκ

/-- `b` 侧权 1 消失的计数形式：`κ + 2 ≤ |S₋₁| + 2|S₋₂|`。 -/
lemma projTop_weightOne_eq_zero''' (w : ι → ℤ) (S : Finset ι) (κ : ℤ)
    (hS : ∀ i ∈ S, w i = -1 ∨ w i = -2) (hout : ∀ i ∉ S, 1 ≤ w i)
    (hκ : κ + 2 ≤ ((S.filter (fun i => w i = -1)).card : ℤ) + 2 * ((S.filter (fun i => w i = -2)).card : ℤ)) :
    projTop (R := R) w S (1 + κ) = 0 := by
  refine projTop_weightOne_eq_zero' w S κ hS hout ?_
  rw [sum_neg_weight_eq_card_two w S hS]
  exact hκ

omit [DecidableEq ι] [Nontrivial R] [Fintype ι] in
/-- 有界总次数：`|S| ≤ p` 时 `p` 次 Čech 项是平凡模。 -/
lemma cechTerm_subsingleton (S : Finset ι) (p : ℕ) (h : S.card ≤ p) :
    Subsingleton (cechTerm R S p) := by
  have he : IsEmpty {S' : Finset ι // S' ⊆ S ∧ S'.card = p + 1} := by
    constructor
    intro S'
    exact absurd S'.2.2
      (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans (Finset.card_le_card S'.2.1) h)))
  exact ⟨fun a b => funext fun i => (he.false i).elim⟩

end Weight

end Harder
