import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Z09 · 权锥判据 I：Gordan–Stiemke 二择一（实系数）

设 `ι` 为坐标（权）的有限指标集，`κ` 为环面的秩（坐标个数）。
权向量 `v i : κ → ℝ` 与单参数子群方向 `dir : κ → ℝ` 的配对为
`pairing v dir = ∑ k, v k * dir k`。

* `strict_alternative`（Stiemke）：要么存在非负平衡系数（归一化），要么存在使所有配对严格正的方向。
* `gordan_real`（Gordan）：恰一成立——存在严格正的平衡系数 `c`（`∑ c i • v i = 0`），
  或存在退化方向 `dir`（所有配对非负且某个严格正）。证明用紧凸集与闭子空间的 Hahn–Banach 分离，
  并取支撑极大的非负平衡系数。
-/

open scoped BigOperators

namespace Harder

section Weights

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- 配对 `⟨v, dir⟩ = ∑ k, v k * dir k`。 -/
def pairing (v : κ → ℝ) (dir : κ → ℝ) : ℝ := ∑ k, v k * dir k

lemma pairing_zero (dir : κ → ℝ) : pairing 0 dir = 0 := by simp [pairing]

lemma pairing_add (v v' : κ → ℝ) (dir : κ → ℝ) :
    pairing (v + v') dir = pairing v dir + pairing v' dir := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

lemma pairing_smul (a : ℝ) (v : κ → ℝ) (dir : κ → ℝ) : pairing (a • v) dir = a * pairing v dir := by
  simp [pairing, Finset.mul_sum, mul_assoc]

lemma pairing_sum_smul (c : ι → ℝ) (v : ι → (κ → ℝ)) (dir : κ → ℝ) :
    pairing (∑ i, c i • v i) dir = ∑ i, c i * pairing (v i) dir := by
  simp only [pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
    Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]

lemma pairing_add' (v : κ → ℝ) (dir dir' : κ → ℝ) :
    pairing v (dir + dir') = pairing v dir + pairing v dir' := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

lemma pairing_smul' (v : κ → ℝ) (a : ℝ) (dir : κ → ℝ) : pairing v (a • dir) = a * pairing v dir := by
  simp [pairing, Finset.mul_sum, mul_left_comm]

/-- 标准单纯形（非负且坐标和为 `1`）。 -/
def stdSimplexSet : Set (ι → ℝ) := {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1}

lemma mem_stdSimplexSet {c : ι → ℝ} :
    c ∈ stdSimplexSet (ι := ι) ↔ (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 := Iff.rfl

lemma convex_stdSimplexSet : Convex ℝ (stdSimplexSet (ι := ι)) := by
  rintro c hc d hd a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hc.1 i)) (mul_nonneg hb (hd.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hc.2, hd.2]
  linarith

lemma isCompact_stdSimplexSet : IsCompact (stdSimplexSet (ι := ι)) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) ?closed ?subset
  · have h1 : IsClosed {c : ι → ℝ | ∀ i, c i ∈ Set.Ici 0} := by
      have hset : {c : ι → ℝ | ∀ i, c i ∈ Set.Ici 0} =
          ⋂ i, (fun p : ι → ℝ => p i) ⁻¹' Set.Ici (0 : ℝ) :=
        Set.ext fun c => by
          rw [Set.mem_iInter]
          exact ⟨fun h i => h i, fun h i => h i⟩
      rw [hset]
      exact isClosed_iInter fun i => (isClosed_Ici.preimage (continuous_apply i))
    have h2 : IsClosed {c : ι → ℝ | ∑ i, c i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hset : stdSimplexSet (ι := ι) =
        {c : ι → ℝ | ∀ i, c i ∈ Set.Ici 0} ∩ {c : ι → ℝ | ∑ i, c i = 1} := by
      ext c; simp [stdSimplexSet]
    rw [hset]; exact h1.inter h2
  · intro c hc
    refine ⟨fun i => hc.1 i, fun i => ?_⟩
    exact le_trans (Finset.single_le_sum (fun j _ => hc.1 j) (Finset.mem_univ i)) (le_of_eq hc.2)

/-- 单点 `Pi.single i 1` 属于单纯形。 -/
lemma piSingle_mem_stdSimplexSet (i : ι) [DecidableEq ι] :
    Pi.single i 1 ∈ stdSimplexSet (ι := ι) := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp

/-- 线性映射 `c ↦ ∑ i, c i • v i`。 -/
def weightComb (v : ι → (κ → ℝ)) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun c := ∑ i, c i • v i
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

omit [Fintype κ] in
@[simp] lemma weightComb_apply (v : ι → (κ → ℝ)) (c : ι → ℝ) :
    weightComb v c = ∑ i, c i • v i := rfl

omit [Fintype κ] in
lemma weightComb_apply' (v : ι → (κ → ℝ)) (c : ι → ℝ) (k : κ) :
    weightComb v c k = ∑ i, c i * v i k := by
  simp [weightComb_apply, Finset.sum_apply]

/-- 单纯形在权向量下的像（紧凸集）。 -/
def weightImage (v : ι → (κ → ℝ)) : Set (κ → ℝ) := weightComb v '' stdSimplexSet

omit [Fintype κ] in
lemma convex_weightImage (v : ι → (κ → ℝ)) : Convex ℝ (weightImage v) :=
  convex_stdSimplexSet.linear_image (weightComb v)

omit [Fintype κ] in
lemma isCompact_weightImage (v : ι → (κ → ℝ)) : IsCompact (weightImage v) :=
  isCompact_stdSimplexSet.image (LinearMap.continuous_of_finiteDimensional _)

omit [Fintype κ] in
lemma mem_weightImage {v : ι → (κ → ℝ)} {x : κ → ℝ} :
    x ∈ weightImage v ↔ ∃ c ∈ stdSimplexSet (ι := ι), ∑ i, c i • v i = x := by
  simp [weightImage, Set.mem_image, weightComb_apply]

/-- 把连续线性泛函转化为方向向量：`f x = pairing x (dualVec f)`。 -/
def dualVec [DecidableEq κ] (f : (κ → ℝ) →L[ℝ] ℝ) : κ → ℝ :=
  fun k => f (Pi.single k 1)

lemma dualVec_apply [DecidableEq κ] (f : (κ → ℝ) →L[ℝ] ℝ) (x : κ → ℝ) :
    pairing x (dualVec f) = f x := by
  have h : f x = ∑ k, x k * f (Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    have hs : (fun j : κ => if k = j then (1 : ℝ) else 0) = Pi.single k 1 := by
      funext j
      by_cases hj : j = k
      · simp [hj]
      · simp [hj, Ne.symm hj]
    rw [hs]
  rw [h]
  simp [pairing, dualVec]

/-- 齐次函数若在子空间上有上界则在子空间上为零。 -/
lemma eq_zero_of_forall_le_of_submodule {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E → ℝ}
    (hsmul : ∀ (a : ℝ) (x : E), g (a • x) = a * g x)
    {S : Submodule ℝ E} {b : ℝ} (h : ∀ x ∈ S, g x ≤ b) : ∀ x ∈ S, g x = 0 := by
  have hneg : ∀ x : E, g (-x) = -g x := by
    intro x
    rw [← neg_one_smul ℝ x, hsmul]
    simp
  intro x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨n, hn⟩ := exists_nat_gt (b / (-g x))
    have hpos : 0 < -g x := neg_pos.mpr hlt
    have h1 : g ((n : ℝ) • (-x)) ≤ b := h _ (S.smul_mem _ (S.neg_mem hx))
    rw [hsmul, hneg] at h1
    have h2 : b < (n : ℝ) * (-g x) := (div_lt_iff₀ hpos).mp hn
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt (b / g x)
    have hpos : 0 < g x := hgt
    have h1 : g ((n : ℝ) • x) ≤ b := h _ (S.smul_mem _ hx)
    rw [hsmul] at h1
    have h2 : b < (n : ℝ) * g x := (div_lt_iff₀ hpos).mp hn
    linarith

/-! ### Stiemke 二择一 -/

/-- Stiemke 二择一：要么存在非负平衡系数（归一化），要么存在使所有配对严格正的方向。 -/
lemma strict_alternative (v : ι → (κ → ℝ)) [Nonempty ι] [DecidableEq κ] [DecidableEq ι] :
    (∃ c ∈ stdSimplexSet (ι := ι), ∑ i, c i • v i = 0) ∨
      (∃ dir : κ → ℝ, ∀ i, 0 < pairing (v i) dir) := by
  by_cases h : ∃ c ∈ stdSimplexSet (ι := ι), ∑ i, c i • v i = 0
  · exact Or.inl h
  · refine Or.inr ?_
    have hne : ∀ c ∈ stdSimplexSet (ι := ι), ∑ i, c i • v i ≠ 0 := fun c hc hz => h ⟨c, hc, hz⟩
    have h0 : (0 : κ → ℝ) ∉ weightImage v := by
      intro hmem
      obtain ⟨c, hc, hz⟩ := hmem
      rw [weightComb_apply] at hz
      exact hne c hc hz
    obtain ⟨f, u, w, hfu, huw, hw⟩ :=
      geometric_hahn_banach_compact_closed (convex_weightImage v) (isCompact_weightImage v)
        (convex_singleton (0 : κ → ℝ)) (isClosed_singleton (x := (0 : κ → ℝ)))
        (Set.disjoint_singleton_right.mpr h0)
    have hv : ∀ i, v i ∈ weightImage v := by
      intro i
      refine mem_weightImage.mpr ⟨Pi.single i 1, piSingle_mem_stdSimplexSet i, ?_⟩
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    refine ⟨dualVec (-f), fun i => ?_⟩
    rw [dualVec_apply, neg_apply]
    have h1 := hfu (v i) (hv i)
    have h2 : w < f 0 := hw 0 rfl
    simp only [map_zero] at h2
    have hlt : f (v i) < 0 := lt_trans (lt_trans h1 huw) h2
    exact neg_pos.mpr hlt

/-- Stiemke 二择一的否定形式。 -/
lemma stiemke_iff (v : ι → (κ → ℝ)) [Nonempty ι] [DecidableEq κ] [DecidableEq ι] :
    (∃ c ∈ stdSimplexSet (ι := ι), ∑ i, c i • v i = 0) ↔
      ¬ ∃ dir : κ → ℝ, ∀ i, 0 < pairing (v i) dir := by
  constructor
  · rintro ⟨c, hc, hz⟩ ⟨dir, hd⟩
    have hsum : pairing (∑ i, c i • v i) dir = ∑ i, c i * pairing (v i) dir :=
      pairing_sum_smul c v dir
    rw [hz] at hsum
    rw [pairing_zero] at hsum
    have hex : ∃ i, 0 < c i := by
      by_contra hcon
      have hnl : ∀ i, ¬ 0 < c i := fun i hi => hcon ⟨i, hi⟩
      have hz0 : ∀ i, c i = 0 := fun i => le_antisymm (le_of_not_gt (hnl i)) (hc.1 i)
      have : (∑ i, c i) = 0 := Finset.sum_eq_zero fun i _ => hz0 i
      have h1 := hc.2
      linarith
    obtain ⟨i, hi⟩ := hex
    have hpos : 0 < ∑ i, c i * pairing (v i) dir :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hc.1 i) (le_of_lt (hd i)))
        ⟨i, Finset.mem_univ i, mul_pos hi (hd i)⟩
    rw [← hsum] at hpos
    exact lt_irrefl _ hpos
  · intro h
    rcases strict_alternative v with hpos | hdir
    · exact hpos
    · exact absurd hdir h

/-! ### Gordan 定理 -/

/-- 非负平衡系数向量。 -/
def nonnegBalanced (v : ι → (κ → ℝ)) (c : ι → ℝ) : Prop := (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = 0

/-- 向量的支撑（非零坐标集）。 -/
noncomputable def support (c : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => c i ≠ 0)

lemma mem_support {c : ι → ℝ} {i : ι} : i ∈ support c ↔ c i ≠ 0 :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [Fintype ι] in
lemma support_add_of_nonneg {c d : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) (i : ι)
    (hi : c i ≠ 0 ∨ d i ≠ 0) : (c + d) i ≠ 0 := by
  intro hz
  simp only [Pi.add_apply] at hz
  rcases hi with h | h
  · have h1 : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm h)
    linarith [hd i]
  · have h1 : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm h)
    linarith [hc i]

lemma support_add_of_nonneg_left {c d : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    support c ⊆ support (c + d) := fun i hi =>
  mem_support.mpr (support_add_of_nonneg hc hd i (Or.inl (mem_support.mp hi)))

lemma support_add_of_nonneg_right {c d : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    support d ⊆ support (c + d) := fun i hi =>
  mem_support.mpr (support_add_of_nonneg hc hd i (Or.inr (mem_support.mp hi)))

omit [Fintype κ] in
lemma nonnegBalanced_zero (v : ι → (κ → ℝ)) : nonnegBalanced v 0 :=
  ⟨fun i => le_refl _, by simp⟩

omit [Fintype κ] in
lemma nonnegBalanced_add {v : ι → (κ → ℝ)} {c d : ι → ℝ} (hc : nonnegBalanced v c)
    (hd : nonnegBalanced v d) : nonnegBalanced v (c + d) :=
  ⟨fun i => add_nonneg (hc.1 i) (hd.1 i), by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc.2, hd.2, add_zero]⟩

omit [Fintype κ] in
/-- 存在支撑极大的非负平衡系数向量。 -/
lemma exists_maximal_support (v : ι → (κ → ℝ)) :
    ∃ c, nonnegBalanced v c ∧ ∀ d, nonnegBalanced v d → support d ⊆ support c := by
  classical
  have hne : (Finset.univ.filter (fun B => ∃ c, nonnegBalanced v c ∧ support c = B)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, nonnegBalanced_zero v, by simp [support]⟩⟩⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image _ (fun B => B.card) hne
  obtain ⟨c, hcb, rfl⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨c, hcb, fun d hd => ?_⟩
  have hsub : support c ⊆ support (c + d) := support_add_of_nonneg_left hcb.1 hd.1
  have hsub' : support d ⊆ support (c + d) := support_add_of_nonneg_right hcb.1 hd.1
  have hmem : support (c + d) ∈
      Finset.univ.filter (fun B => ∃ c, nonnegBalanced v c ∧ support c = B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c + d, nonnegBalanced_add hcb hd, rfl⟩⟩
  have hle := hmax _ hmem
  have heq : support c = support (c + d) := Finset.eq_of_subset_of_card_le hsub hle
  exact hsub'.trans_eq heq.symm

/-- 把有限集 `A` 上的系数函数延拓为 `ι` 上的函数（`A` 外取零）。 -/
def extFinset {M : Type*} [Zero M] [DecidableEq ι] (A : Finset ι) (c : ↥A → M) : ι → M :=
  fun i => if h : i ∈ A then c ⟨i, h⟩ else 0

omit [Fintype ι] in
lemma extFinset_of_mem {M : Type*} [Zero M] [DecidableEq ι] {A : Finset ι} {c : ↥A → M} {i : ι}
    (hi : i ∈ A) :
    extFinset A c i = c ⟨i, hi⟩ := dite_eq_left hi

omit [Fintype ι] in
lemma extFinset_of_not_mem {M : Type*} [Zero M] [DecidableEq ι] {A : Finset ι} {c : ↥A → M} {i : ι}
    (hi : i ∉ A) :
    extFinset A c i = 0 := dite_eq_right hi

omit [Fintype ι] in
lemma extFinset_nonneg [DecidableEq ι] {A : Finset ι} {c : ↥A → ℝ} (hc : ∀ i, 0 ≤ c i) (i : ι) :
    0 ≤ extFinset A c i := by
  by_cases hi : i ∈ A
  · rw [extFinset_of_mem hi]; exact hc _
  · rw [extFinset_of_not_mem hi]

omit [Fintype κ] in
lemma sum_extFinset {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [SMulWithZero M N]
    [DecidableEq ι] (A : Finset ι) (c : ↥A → M) (w : ι → N) :
    ∑ i, extFinset A c i • w i = ∑ i : ↥A, c i • w i := by
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by
    rw [extFinset_of_not_mem hi]
    exact zero_smul M (w i)),
    Finset.sum_subtype A (fun _ => Iff.rfl) (fun i => extFinset A c i • w i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  show extFinset A c ↑a • w ↑a = c a • w ↑a
  rw [extFinset_of_mem a.2]

/-- Gordan 定理（实系数）：恰一成立——存在严格正的平衡系数，或存在退化方向。 -/
lemma gordan_real (v : ι → (κ → ℝ)) [Nonempty ι] [DecidableEq κ] [DecidableEq ι] :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • v i = 0) ↔
      ¬ ∃ dir : κ → ℝ, (∀ i, 0 ≤ pairing (v i) dir) ∧ ∃ i, 0 < pairing (v i) dir := by
  constructor
  · rintro ⟨c, hc, hz⟩ ⟨dir, hnn, i, hpos⟩
    have hsum : (0 : ℝ) = ∑ j, c j * pairing (v j) dir := by
      rw [← pairing_sum_smul c v dir, hz, pairing_zero]
    have hlt : 0 < ∑ j, c j * pairing (v j) dir :=
      Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hc j)) (hnn j))
        ⟨i, Finset.mem_univ i, mul_pos (hc i) hpos⟩
    linarith
  · intro h
    by_contra hcon
    obtain ⟨c₀, hc₀, hmax⟩ := exists_maximal_support v
    -- 支撑外的坐标在所有非负平衡向量中为零
    have hclaim : ∀ d, nonnegBalanced v d → ∀ i, i ∉ support c₀ → d i = 0 :=
      fun d hd i hi => by
        by_contra hne
        exact hi (hmax d hd (mem_support.mpr hne))
    by_cases hB : support c₀ = Finset.univ
    · refine hcon ⟨c₀, fun i => ?_, hc₀.2⟩
      exact lt_of_le_of_ne (hc₀.1 i) (Ne.symm (mem_support.mp (hB ▸ Finset.mem_univ i)))
    · -- 补集 `A` 非空
      obtain ⟨i₀, hi₀univ, hi₀⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hB)
      set B := support c₀ with hBdef
      set A := Finset.univ \ B with hAdef
      have hi₀A : i₀ ∈ A := Finset.mem_sdiff.mpr ⟨hi₀univ, hi₀⟩
      -- 子空间 `L := span {v j : j ∈ B}`
      set L : Submodule ℝ (κ → ℝ) := Submodule.span ℝ (Set.range (fun j : ↥B => v ↑j)) with hLdef
      have hmemL : ∀ i ∈ B, v i ∈ L := by
        intro i hi
        have : v ↑(⟨i, hi⟩ : ↥B) ∈ L := Submodule.subset_span (Set.mem_range_self _)
        simpa using this
      -- 单纯形像与子空间不交
      have hS : (0 : κ → ℝ) ∉ weightImage (fun i : ↥A => v ↑i) := by
        intro hmem0
        obtain ⟨c, hc, hz⟩ : ∃ c ∈ stdSimplexSet (ι := ↥A), ∑ i, c i • v ↑i = 0 :=
          mem_weightImage.mp hmem0
        have hd : nonnegBalanced v (extFinset A c) :=
          ⟨extFinset_nonneg hc.1, (sum_extFinset A c v).trans hz⟩
        have hzero : ∀ i : ↥A, c i = 0 := by
          intro i
          have h1 := hclaim _ hd ↑i (Finset.mem_sdiff.mp i.2).2
          rwa [extFinset_of_mem i.2] at h1
        have h2 := hc.2
        rw [Finset.sum_eq_zero (fun i _ => hzero i)] at h2
        exact zero_ne_one h2
      have hdisj : Disjoint (weightImage (fun i : ↥A => v ↑i)) (L : Set (κ → ℝ)) := by
        rw [Set.disjoint_left]
        intro x hxS hxE
        obtain ⟨c, hc, hz⟩ : ∃ c ∈ stdSimplexSet (ι := ↥A), ∑ i, c i • v ↑i = x :=
          mem_weightImage.mp hxS
        obtain ⟨a, ha⟩ : ∃ a : ↥B → ℝ, ∑ j, a j • v ↑j = x :=
          Submodule.mem_span_range_iff_exists_fun (R := ℝ).mp hxE
        -- 放大系数 `S + 1`
        set S : ℝ := ∑ j : ↥B, |a j| / c₀ ↑j with hSdef
        have hcB : ∀ j : ↥B, 0 < c₀ ↑j := fun j =>
          lt_of_le_of_ne (hc₀.1 _) (Ne.symm (mem_support.mp j.2))
        have hd : nonnegBalanced v (fun i => (S + 1) * c₀ i - extFinset B a i + extFinset A c i) := by
          refine ⟨fun i => ?_, ?_⟩
          · show 0 ≤ (S + 1) * c₀ i - extFinset B a i + extFinset A c i
            by_cases hi : i ∈ B
            · have hiA : i ∉ A := fun hia => (Finset.mem_sdiff.mp hia).2 hi
              rw [extFinset_of_mem hi, extFinset_of_not_mem hiA, add_zero]
              have hle : |a ⟨i, hi⟩| / c₀ ↑(⟨i, hi⟩ : ↥B) ≤ S :=
                Finset.single_le_sum (s := Finset.univ) (f := fun j : ↥B => |a j| / c₀ ↑j)
                  (fun j _ => by have := hcB j; positivity) (Finset.mem_univ _)
              have h1 : a ⟨i, hi⟩ / c₀ i * c₀ i ≤ S * c₀ i := by
                have h1a : |a ⟨i, hi⟩| ≤ S * c₀ ↑(⟨i, hi⟩ : ↥B) := (div_le_iff₀ (hcB ⟨i, hi⟩)).mp hle
                have h1b : a ⟨i, hi⟩ ≤ S * c₀ i := le_trans (le_abs_self _) (by simpa using h1a)
                exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hcB ⟨i, hi⟩)).mpr h1b)
                  (hcB ⟨i, hi⟩).le
              rw [div_mul_cancel₀ _ (hcB ⟨i, hi⟩).ne'] at h1
              have h2 : (S + 1) * c₀ i = S * c₀ i + c₀ i := by ring
              linarith [hcB ⟨i, hi⟩]
            · have hcz : c₀ i = 0 := hclaim c₀ hc₀ i hi
              have hA : i ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
              rw [extFinset_of_not_mem hi, hcz, mul_zero, zero_sub, neg_zero, zero_add,
                extFinset_of_mem hA]
              exact hc.1 _
          · simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            rw [show ∑ x, ((S + 1) * c₀ x) • v x = (S + 1) • ∑ x, c₀ x • v x from by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun x _ => mul_smul _ _ _]
            rw [hc₀.2, smul_zero, zero_sub, sum_extFinset B a v, sum_extFinset A c v, ha, hz]
            ring
        have hzero : ∀ i : ↥A, c i = 0 := by
          intro i
          have h1 := hclaim _ hd ↑i (Finset.mem_sdiff.mp i.2).2
          have hcz : c₀ ↑i = 0 := hclaim c₀ hc₀ ↑i (Finset.mem_sdiff.mp i.2).2
          rw [hcz, mul_zero, zero_sub, extFinset_of_not_mem (Finset.mem_sdiff.mp i.2).2,
            neg_zero, zero_add, extFinset_of_mem i.2] at h1
          exact h1
        have h2 := hc.2
        rw [Finset.sum_eq_zero (fun i _ => hzero i)] at h2
        exact zero_ne_one h2
      -- Hahn–Banach 分离
      obtain ⟨f, u, w, hfu, huw, hw⟩ :=
        geometric_hahn_banach_compact_closed
          (convex_weightImage (fun i : ↥A => v ↑i)) (isCompact_weightImage (fun i : ↥A => v ↑i))
          L.convex L.closed_of_finiteDimensional hdisj
      -- 泛函在子空间上为零
      have hf0 : ∀ x ∈ L, f x = 0 := by
        have hgz := eq_zero_of_forall_le_of_submodule (g := fun x => -f x)
          (fun a x => by rw [map_smul]; ring)
          (S := L) (b := -w) (fun x hx => by have := hw x hx; linarith)
        intro x hx
        have := hgz x hx
        linarith
      have hw0 : w < (0 : ℝ) := by
        have h0 := hw 0 (Submodule.zero_mem L)
        rw [map_zero] at h0
        exact h0
      have hvA : ∀ i ∈ A, v i ∈ weightImage (fun i : ↥A => v ↑i) := by
        intro i hi
        refine mem_weightImage.mpr ⟨Pi.single ⟨i, hi⟩ 1, piSingle_mem_stdSimplexSet _, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
          (fun hmem => absurd (Finset.mem_univ _) hmem)]
        simp
      -- 取反方向
      refine h ⟨dualVec (-f), fun i => ?_, i₀, ?_⟩
      · rw [dualVec_apply, neg_apply]
        by_cases hi : i ∈ B
        · have h0 := hf0 (v i) (hmemL i hi)
          exact neg_nonneg.mpr (le_of_eq h0)
        · have hA : i ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          have hlt : f (v i) < 0 := lt_trans (lt_trans (hfu _ (hvA i hA)) huw) hw0
          exact le_of_lt (neg_pos.mpr hlt)
      · rw [dualVec_apply, neg_apply]
        have hlt : f (v i₀) < 0 :=
          lt_trans (lt_trans (hfu _ (hvA i₀ hi₀A)) huw) hw0
        exact neg_pos.mpr hlt

end Weights

end Harder
