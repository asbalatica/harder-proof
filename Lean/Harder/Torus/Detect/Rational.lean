import Harder.Torus.Detect.Alternative
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Z09 · 权锥判据 II：有理/整系数的 Gordan–Stiemke 二择一与权锥判据

一参数子群 `ℾ_m → T` 对应特征格 `κ → ℤ` 中的整方向，而平衡单项式对应整系数关系。
本文件把 `Harder.Torus.Detect.Alternative` 中的实系数结论精确化到 ℚ 与 ℤ：

* `exists_rat_mem_open_of_mem_ker`：有理线性方程组核中实点的任何开邻域都含核中有理点（的实化），
  这是"有理锥分离"的核心。
* `gordan_rat`、`stiemke_rat`：ℚ 系数的二择一。
* `gordan_int`、`stiemke_int`、`weightCone_criterion`：ℤ 系数的二择一——
  要么存在非零非负的整系数权关系（平衡单项式），要么存在一参数子群使所有权同时为正。
-/

open scoped BigOperators
open Module

namespace Harder

section Rational

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma finrank_real_pi {ν : Type*} [Fintype ν] : finrank ℝ (ν → ℝ) = Fintype.card ν := by
  rw [Module.finrank_pi]

lemma finrank_rat_pi {ν : Type*} [Fintype ν] : finrank ℚ (ν → ℚ) = Fintype.card ν := by
  rw [Module.finrank_pi]

/-- 有理配对。 -/
def pairingQ (v : κ → ℚ) (dir : κ → ℚ) : ℚ := ∑ k, v k * dir k

lemma pairingQ_zero (dir : κ → ℚ) : pairingQ 0 dir = 0 := by simp [pairingQ]

lemma pairingQ_sum_smul (c : ι → ℚ) (v : ι → (κ → ℚ)) (dir : κ → ℚ) :
    pairingQ (∑ i, c i • v i) dir = ∑ i, c i * pairingQ (v i) dir := by
  simp only [pairingQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
    Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]

lemma cast_pairingQ (v dir : κ → ℚ) :
    pairing (fun k => ((v k : ℚ) : ℝ)) (fun k => ((dir k : ℚ) : ℝ)) = ((pairingQ v dir : ℚ) : ℝ) := by
  simp [pairing, pairingQ, Rat.cast_sum, Rat.cast_mul]

/-- 实化：有理向量逐坐标取实数值。 -/
def castVecR {ν : Type*} (y : ν → ℚ) : ν → ℝ := fun k => (y k : ℝ)

lemma castVecR_add {ν : Type*} (x y : ν → ℚ) : castVecR (x + y) = castVecR x + castVecR y := by
  funext k; simp [castVecR, Rat.cast_add]

lemma castVecR_smul {ν : Type*} (a : ℚ) (x : ν → ℚ) :
    castVecR (a • x) = (a : ℝ) • castVecR x := by
  funext k; simp [castVecR, Rat.cast_mul, smul_eq_mul]

lemma castVecR_sum {ν μ : Type*} [Fintype μ] (g : μ → ν → ℚ) (a : μ → ℚ) :
    castVecR (∑ j, a j • g j) = ∑ j, (a j : ℝ) • castVecR (g j) := by
  classical
  have h : ∀ s : Finset μ, castVecR (∑ j ∈ s, a j • g j) = ∑ j ∈ s, (a j : ℝ) • castVecR (g j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => funext k; simp [castVecR]
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, castVecR_add, ih, castVecR_smul]
  exact h Finset.univ

lemma finsupp_sum_smul {R : Type*} [Semiring R] {ν : Type*} [Fintype ν] [DecidableEq ν] {M : Type*}
    [AddCommMonoid M] [Module R M] (c : ν →₀ R) (g : ν → M) :
    c.sum (fun i a => a • g i) = ∑ i, c i • g i :=
  c.sum_fintype (fun i a => a • g i) (fun i => by simp)

/-- 有理线性映射（矩阵 `u : μ → ν → ℚ` 作用于列向量）。 -/
def linMapQ {μ ν : Type*} [Fintype ν] (u : μ → ν → ℚ) : (ν → ℚ) →ₗ[ℚ] (μ → ℚ) where
  toFun y := fun i => ∑ k, u i k * y k
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

/-- 同一矩阵作用于实向量。 -/
def linMapR {μ ν : Type*} [Fintype ν] (u : μ → ν → ℚ) : (ν → ℝ) →ₗ[ℝ] (μ → ℝ) where
  toFun y := fun i => ∑ k, (u i k : ℝ) * y k
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

lemma linMapQ_apply {μ ν : Type*} [Fintype ν] (u : μ → ν → ℚ) (y : ν → ℚ) (i : μ) :
    linMapQ u y i = ∑ k, u i k * y k := rfl

lemma linMapR_apply {μ ν : Type*} [Fintype ν] (u : μ → ν → ℚ) (y : ν → ℝ) (i : μ) :
    linMapR u y i = ∑ k, (u i k : ℝ) * y k := rfl

lemma linMapR_castVecR {μ ν : Type*} [Fintype ν] (u : μ → ν → ℚ) (y : ν → ℚ) (i : μ) :
    linMapR u (castVecR y) i = ((linMapQ u y i : ℚ) : ℝ) := by
  simp only [linMapR_apply, linMapQ_apply, castVecR, Rat.cast_sum, Rat.cast_mul]

/-- 列向量组的 ℚ-张成与其实化的 ℝ-张成有相同的维数。 -/
lemma finrank_span_castVecR {μ ν : Type*} [Fintype ν] [DecidableEq ν] [Fintype μ]
    (col : ν → (μ → ℚ)) :
    finrank ℝ (Submodule.span ℝ (Set.range (fun k => castVecR (col k)))) =
      finrank ℚ (Submodule.span ℚ (Set.range col)) := by
  classical
  set S : Submodule ℚ (μ → ℚ) := Submodule.span ℚ (Set.range col) with hSdef
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (finrank ℚ S)) ℚ S) := ⟨Module.finBasis ℚ S⟩
  have hdisj : Disjoint (Submodule.span ℚ (Set.range (fun j => (b j : ↥S))))
      (LinearMap.ker S.subtype) := by
    rw [Submodule.ker_subtype]; exact disjoint_bot_right
  have hindS : LinearIndependent ℚ (fun j => (b j : μ → ℚ)) :=
    b.linearIndependent.map (f := S.subtype) hdisj
  have hfun : (fun j => algebraMap ℚ ℝ ∘ (b j : μ → ℚ)) = fun j => castVecR (b j : μ → ℚ) := by
    funext j k; rfl
  have hindR : LinearIndependent ℝ (fun j => castVecR (b j : μ → ℚ)) := by
    rw [← hfun]
    exact linearIndependent_algebraMap_comp_iff.mpr hindS
  have hle : Submodule.span ℝ (Set.range (fun j => castVecR (b j : μ → ℚ))) ≤
      Submodule.span ℝ (Set.range (fun k => castVecR (col k))) := by
    refine Submodule.span_le.mpr fun z hz => ?_
    obtain ⟨j, rfl⟩ := Set.mem_range.mp hz
    have hbj : (b j : μ → ℚ) ∈ Submodule.span ℚ (Set.range col) := (b j).2
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hbj
    have hc' : ∑ k, c k • col k = (b j : μ → ℚ) := by rw [← finsupp_sum_smul]; exact hc
    have hz : castVecR ((b j : μ → ℚ)) = ∑ k, (c k : ℝ) • castVecR (col k) := by
      rw [← castVecR_sum, ← hc']
    rw [hz]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  have hge : Submodule.span ℝ (Set.range (fun k => castVecR (col k))) ≤
      Submodule.span ℝ (Set.range (fun j => castVecR (b j : μ → ℚ))) := by
    refine Submodule.span_le.mpr fun z hz => ?_
    obtain ⟨k, rfl⟩ := Set.mem_range.mp hz
    have hmk : col k ∈ Submodule.span ℚ (Set.range col) :=
      Submodule.subset_span (Set.mem_range_self k)
    set m : S := ⟨col k, hmk⟩ with hmdef
    have hc : ∑ j, (b.repr m) j • (b j : μ → ℚ) = col k := by
      have h1 : S.subtype (∑ j, (b.repr m) j • b j)
          = ∑ j, S.subtype ((b.repr m) j • b j) :=
        map_sum _ _ _
      rw [b.sum_repr m] at h1
      simpa using h1.symm
    have hz : castVecR (col k) = ∑ j, ((b.repr m) j : ℝ) • castVecR (b j : μ → ℚ) := by
      rw [← castVecR_sum, ← hc]
    rw [hz]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  rw [hge.antisymm hle, finrank_span_eq_card hindR]
  simp

/-- 有理核的实化中有理点稠密：核中实点的任何开邻域都含核中有理点的实化。 -/
theorem exists_rat_mem_open_of_mem_ker {μ ν : Type*} [Fintype ν] [Fintype μ] [DecidableEq ν]
    (u : μ → ν → ℚ) (x : ν → ℝ) (hx : ∀ i, ∑ k, (u i k : ℝ) * x k = 0)
    {U : Set (ν → ℝ)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : ν → ℚ, castVecR y ∈ U ∧ ∀ i, ∑ k, u i k * y k = 0 := by
  classical
  set K := LinearMap.ker (linMapQ u) with hKdef
  set d := finrank ℚ K with hddef
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin d) ℚ K) := ⟨Module.finBasis ℚ K⟩
  have hdisj : Disjoint (Submodule.span ℚ (Set.range (fun j => (b j : ↥K))))
      (LinearMap.ker K.subtype) := by
    rw [Submodule.ker_subtype]; exact disjoint_bot_right
  have hindS : LinearIndependent ℚ (fun j : Fin d => (b j : ν → ℚ)) :=
    b.linearIndependent.map (f := K.subtype) hdisj
  have hfun : (fun j : Fin d => algebraMap ℚ ℝ ∘ (b j : ν → ℚ)) =
      fun j => castVecR (b j : ν → ℚ) := by
    funext j k; rfl
  have hindR : LinearIndependent ℝ (fun j => castVecR (b j : ν → ℚ)) := by
    rw [← hfun]
    exact linearIndependent_algebraMap_comp_iff.mpr hindS
  -- 像空间维数相同
  have hrange : finrank ℝ (LinearMap.range (linMapR u)) = finrank ℚ (LinearMap.range (linMapQ u)) := by
    have h1 : LinearMap.range (linMapQ u) = Submodule.span ℚ (Set.range (fun k i => u i k)) := by
      apply le_antisymm
      · intro y hy
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
        have hz : linMapQ u z = ∑ k, z k • (fun i => u i k) := by
          funext i
          simp only [linMapQ_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hz]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
      · intro y hy
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
        have hc' : ∑ k, c k • (fun i => u i k) = y := by rw [← finsupp_sum_smul]; exact hc
        have hcol : ∀ k, (fun i => u i k) = linMapQ u (Pi.single k 1) := by
          intro k; funext i; simp [linMapQ_apply, Pi.single_apply]
        rw [← hc']
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [hcol k]
        exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
    have h2 : LinearMap.range (linMapR u) =
        Submodule.span ℝ (Set.range (fun k => castVecR (fun i => u i k))) := by
      apply le_antisymm
      · intro y hy
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
        have hz : linMapR u z = ∑ k, z k • castVecR (fun i => u i k) := by
          funext i
          simp only [linMapR_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castVecR]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hz]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
      · intro y hy
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
        have hc' : ∑ k, c k • castVecR (fun i => u i k) = y := by rw [← finsupp_sum_smul]; exact hc
        have hcol : ∀ k, castVecR (fun i => u i k) = linMapR u (Pi.single k 1) := by
          intro k; funext i; simp [linMapR_apply, castVecR, Pi.single_apply]
        rw [← hc']
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [hcol k]
        exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
    rw [h1, h2, finrank_span_castVecR]
  -- 核的维数
  have hker : finrank ℝ (LinearMap.ker (linMapR u)) = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (linMapR u)
    have h2 := LinearMap.finrank_range_add_finrank_ker (linMapQ u)
    rw [finrank_real_pi, hrange] at h1
    rw [finrank_rat_pi, ← hddef] at h2
    omega
  -- 张成等于核
  have hsub : ∀ j, castVecR (b j : ν → ℚ) ∈ LinearMap.ker (linMapR u) := by
    intro j
    have h : linMapQ u (b j : ν → ℚ) = 0 := LinearMap.mem_ker.mp (b j).2
    simp only [LinearMap.mem_ker]
    funext i
    rw [linMapR_castVecR, h, Pi.zero_apply, Rat.cast_zero, Pi.zero_apply]
  have hle : Submodule.span ℝ (Set.range (fun j => castVecR (b j : ν → ℚ))) ≤
      LinearMap.ker (linMapR u) :=
    Submodule.span_le.mpr fun z hz => by
      obtain ⟨j, rfl⟩ := Set.mem_range.mp hz
      exact hsub j
  have heq : Submodule.span ℝ (Set.range (fun j => castVecR (b j : ν → ℚ))) =
      LinearMap.ker (linMapR u) :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hker, finrank_span_eq_card hindR]; simp)
  -- `x` 落在核中，从而是基的实线性组合
  have hxker : x ∈ LinearMap.ker (linMapR u) := by
    simp only [LinearMap.mem_ker]
    funext i
    exact hx i
  rw [← heq] at hxker
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxker
  have ha' : ∑ j, a j • castVecR (b j : ν → ℚ) = x := by rw [← finsupp_sum_smul]; exact ha
  -- 线性映射 `T` 与连续性
  set T : (Fin d → ℝ) →ₗ[ℝ] (ν → ℝ) :=
    ∑ j, LinearMap.smulRight (LinearMap.proj j) (castVecR (b j : ν → ℚ)) with hTdef
  have hTa : T (fun j => a j) = x := by
    simp only [hTdef, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact ha'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hTcont : Continuous T := LinearMap.continuous_of_finiteDimensional T
  obtain ⟨δ, hδ, hδT⟩ := Metric.continuousAt_iff.mp (hTcont.continuousAt) ε hε
  have hq : ∀ j, ∃ q : ℚ, dist (q : ℝ) (a j) < δ := by
    intro j
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (a j) δ hδ
    exact ⟨q, by simpa [dist_comm] using hq⟩
  choose q hq' using hq
  have hdist : dist (fun j => (q j : ℝ)) (fun j => a j) < δ := (dist_pi_lt_iff hδ).mpr fun j => hq' j
  have hU' : T (fun j => (q j : ℝ)) ∈ U := by
    apply hball
    rw [Metric.mem_ball, ← hTa]
    exact hδT hdist
  refine ⟨fun k => ∑ j, q j * ((b j : ν → ℚ) k), ?_, ?_⟩
  · have hTq : T (fun j => (q j : ℝ)) = castVecR (fun k => ∑ j, q j * ((b j : ν → ℚ) k)) := by
      funext k
      simp only [hTdef, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, castVecR, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    rw [← hTq]; exact hU'
  · intro i
    have hzero : ∀ j, ∑ k, u i k * (b j : ν → ℚ) k = 0 := fun j =>
      congrFun (LinearMap.mem_ker.mp (b j).2) i
    calc ∑ k, u i k * (∑ j, q j * (b j : ν → ℚ) k)
        = ∑ j, ∑ k, u i k * (q j * (b j : ν → ℚ) k) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ j, q j * ∑ k, u i k * (b j : ν → ℚ) k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by simp [hzero]

/-- 有理点在实向量空间中稠密（开集版本）。 -/
theorem exists_rat_mem_open {ν : Type*} [Fintype ν] {U : Set (ν → ℝ)}
    (hU : IsOpen U) (hUne : U.Nonempty) : ∃ y : ν → ℚ, castVecR y ∈ U := by
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hq : ∀ k, ∃ q : ℚ, dist (q : ℝ) (x k) < ε := by
    intro k
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (x k) ε hε
    exact ⟨q, by simpa [dist_comm] using hq⟩
  choose q hq' using hq
  refine ⟨q, hball ?_⟩
  rw [Metric.mem_ball]
  exact (dist_pi_lt_iff hε).mpr fun k => by simpa [castVecR] using hq' k

/-! ### 开集与配对的连续性 -/

omit [Fintype ι] in
lemma continuous_pairing_right (v : κ → ℝ) : Continuous (fun y : κ → ℝ => pairing v y) := by
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.mul (continuous_apply k)

omit [Fintype ι] in
lemma isOpen_setOf_pairing_pos (v : ι → (κ → ℝ)) (i : ι) :
    IsOpen {y : κ → ℝ | 0 < pairing (v i) y} :=
  isOpen_lt (f := fun _ : κ → ℝ => (0 : ℝ)) (g := fun y => pairing (v i) y)
    continuous_const (continuous_pairing_right _)

lemma isOpen_pairing_pos_all (v : ι → (κ → ℝ)) :
    IsOpen {y : κ → ℝ | ∀ i, 0 < pairing (v i) y} := by
  have h : {y : κ → ℝ | ∀ i, 0 < pairing (v i) y} = ⋂ i, {y : κ → ℝ | 0 < pairing (v i) y} := by
    ext y; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_setOf_pairing_pos v i

lemma isOpen_coord_pos {ν : Type*} [Fintype ν] (s : Finset ν) :
    IsOpen {z : ν → ℝ | ∀ i ∈ s, 0 < z i} := by
  have h : {z : ν → ℝ | ∀ i ∈ s, 0 < z i} = ⋂ i ∈ s, {z : ν → ℝ | 0 < z i} := by ext z; simp
  rw [h]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_lt (f := fun _ : ν → ℝ => (0 : ℝ)) (g := fun z => z i) continuous_const
      (continuous_apply i)

lemma isOpen_coord_pos_all {ν : Type*} [Fintype ν] : IsOpen {z : ν → ℝ | ∀ i, 0 < z i} := by
  have h : {z : ν → ℝ | ∀ i, 0 < z i} = ⋂ i, {z : ν → ℝ | 0 < z i} := by ext z; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (f := fun _ : ν → ℝ => (0 : ℝ)) (g := fun z => z i) continuous_const
      (continuous_apply i)

/-! ### Gordan 与 Stiemke：有理系数 -/

/-- Gordan 定理（有理系数）。 -/
theorem gordan_rat [Nonempty ι] (v : ι → (κ → ℚ)) :
    (∃ c : ι → ℚ, (∀ i, 0 < c i) ∧ ∑ i, c i • v i = 0) ↔
      ¬ ∃ dir : κ → ℚ, (∀ i, 0 ≤ pairingQ (v i) dir) ∧ ∃ i, 0 < pairingQ (v i) dir := by
  constructor
  · rintro ⟨c, hc, hz⟩ ⟨dir, hnn, i, hpos⟩
    have hsum : (0 : ℚ) = ∑ j, c j * pairingQ (v j) dir := by
      rw [← pairingQ_sum_smul c v dir, hz, pairingQ_zero]
    have hlt : 0 < ∑ j, c j * pairingQ (v j) dir :=
      Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hc j)) (hnn j))
        ⟨i, Finset.mem_univ i, mul_pos (hc i) hpos⟩
    linarith
  · intro h
    by_contra hcon
    classical
    -- 没有实系数的严格正关系
    have hreal : ¬ ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • (fun k => (v i k : ℝ)) = 0 := by
      rintro ⟨c, hc, hz⟩
      obtain ⟨y, hyU, hyker⟩ := exists_rat_mem_open_of_mem_ker (u := fun k i => v i k) c
        (fun k => by
          have h0 := congrFun hz k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
          rw [← h0]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
        isOpen_coord_pos_all (fun i => hc i)
      refine hcon ⟨y, fun i => by
        have hy : (0 : ℝ) < ((y i : ℚ) : ℝ) := hyU i
        exact_mod_cast hy, ?_⟩
      funext k
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hyker k]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    -- 实系数的退化方向
    obtain ⟨dir, hnn, i₀, hpos⟩ : ∃ dir : κ → ℝ, (∀ i, 0 ≤ pairing (fun k => (v i k : ℝ)) dir) ∧
        ∃ i, 0 < pairing (fun k => (v i k : ℝ)) dir := by
      by_contra hdir
      exact hreal ((gordan_real (fun i k => (v i k : ℝ))).mpr hdir)
    -- 有理化
    set Z : Finset ι := Finset.univ.filter
      (fun i => pairing (fun k => (v i k : ℝ)) dir = 0) with hZdef
    obtain ⟨y, hyU, hyker⟩ := exists_rat_mem_open_of_mem_ker
      (u := fun i : ↥Z => fun k => v (i : ι) k) dir
      (fun i => by have hi := (Finset.mem_filter.mp i.2).2; exact hi)
      (U := {z : κ → ℝ | ∀ i ∉ Z, 0 < pairing (fun k => (v i k : ℝ)) z})
      (by
        have hset : {z : κ → ℝ | ∀ i ∉ Z, 0 < pairing (fun k => (v i k : ℝ)) z}
            = ⋂ i ∈ Zᶜ, {z : κ → ℝ | 0 < pairing (fun k => (v i k : ℝ)) z} := by
          ext z; simp
        rw [hset]
        exact isOpen_biInter_finset fun i _ => isOpen_setOf_pairing_pos (fun i k => (v i k : ℝ)) i)
      (fun i hi => lt_of_le_of_ne (hnn i)
        (fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm⟩)))
    have hypos : ∀ i ∉ Z, 0 < pairingQ (v i) y := fun i hi => by
      have hy : (0 : ℝ) < ((pairingQ (v i) y : ℚ) : ℝ) := by
        rw [← cast_pairingQ (v i) y]
        exact hyU i hi
      exact_mod_cast hy
    refine h ⟨y, fun i => ?_, i₀, ?_⟩
    · by_cases hi : i ∈ Z
      · have h0 := hyker ⟨i, hi⟩
        have h1 : pairingQ (v i) y = 0 := h0
        rw [h1]
      · exact le_of_lt (hypos i hi)
    · have hi₀ : i₀ ∉ Z := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        linarith [hpos]
      exact hypos i₀ hi₀

/-- Stiemke 定理（有理系数）。 -/
theorem stiemke_rat [Nonempty ι] (v : ι → (κ → ℚ)) :
    (∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∑ i, c i • v i = 0) ↔
      ¬ ∃ dir : κ → ℚ, ∀ i, 0 < pairingQ (v i) dir := by
  constructor
  · intro h
    obtain ⟨c, hnne, hpos, hz⟩ := h
    obtain ⟨i₀, hpos⟩ := hpos
    intro ⟨dir, hd⟩
    have hsum : (0 : ℚ) = ∑ j, c j * pairingQ (v j) dir := by
      rw [← pairingQ_sum_smul c v dir, hz, pairingQ_zero]
    have hlt : 0 < ∑ j, c j * pairingQ (v j) dir :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hnne j) (le_of_lt (hd j)))
        ⟨i₀, Finset.mem_univ i₀, mul_pos hpos (hd i₀)⟩
    linarith
  · intro h
    by_contra hcon
    classical
    -- 没有实系数的严格正方向
    have hdir : ¬ ∃ dir : κ → ℝ, ∀ i, 0 < pairing (fun k => (v i k : ℝ)) dir := by
      rintro ⟨dir, hd⟩
      obtain ⟨y, hyU⟩ := exists_rat_mem_open
        (U := {z : κ → ℝ | ∀ i, 0 < pairing (fun k => (v i k : ℝ)) z})
        (isOpen_pairing_pos_all _) ⟨dir, hd⟩
      refine h ⟨y, fun i => by
        have hy : (0 : ℝ) < ((pairingQ (v i) y : ℚ) : ℝ) := by
          rw [← cast_pairingQ (v i) y]
          exact hyU i
        exact_mod_cast hy⟩
    -- 实系数 Stiemke
    rcases strict_alternative (fun i k => (v i k : ℝ)) with hc | hd
    · obtain ⟨c, hc, hz⟩ := hc
      -- 支撑非空
      have hSne : (support c).Nonempty := by
        rcases Finset.eq_empty_or_nonempty (support c) with hS | hS
        · exfalso
          have h0 : ∀ i, c i = 0 := fun i => by
            by_contra hne
            have hmem : i ∈ support c := mem_support.mpr hne
            rw [hS] at hmem
            exact Finset.notMem_empty i hmem
          have h2 := hc.2
          simp only [Finset.sum_eq_zero fun i _ => h0 i] at h2
          exact zero_ne_one h2
        · exact hS
      -- 在支撑上作有理化
      obtain ⟨y, hyU, hyker⟩ := exists_rat_mem_open_of_mem_ker
        (u := fun k : κ => fun i : ↥(support c) => v (i : ι) k)
        (fun i : ↥(support c) => c i)
        (fun k => by
          have h0 := congrFun hz k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
          rw [← h0,
            ← Finset.sum_subtype (support c) (fun _ => Iff.rfl) (fun i : ι => (v i k : ℝ) * c i),
            Finset.sum_subset (Finset.subset_univ _)
              (fun i _ hi => by rw [not_not.mp (mem_support.not.mp hi), mul_zero])]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
        (U := {z : ↥(support c) → ℝ | ∀ i, 0 < z i})
        (isOpen_coord_pos_all)
        (fun i => lt_of_le_of_ne (hc.1 i) (Ne.symm (mem_support.mp i.2)))
      -- 延拓为零并收尾
      obtain ⟨i₀, hi₀⟩ := hSne
      have hy0 : (0 : ℝ) < ((y ⟨i₀, hi₀⟩ : ℚ) : ℝ) := hyU ⟨i₀, hi₀⟩
      refine hcon ⟨extFinset (support c) y, ?_, ⟨i₀, ?_⟩, ?_⟩
      · intro i
        by_cases hi : i ∈ support c
        · rw [extFinset_of_mem hi]
          have hy : (0 : ℝ) < ((y ⟨i, hi⟩ : ℚ) : ℝ) := hyU ⟨i, hi⟩
          exact le_of_lt (by exact_mod_cast hy)
        · rw [extFinset_of_not_mem hi]
      · rw [extFinset_of_mem hi₀]
        exact by exact_mod_cast hy0
      · rw [sum_extFinset]
        funext k
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hyker k]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · exact hdir ⟨hd.choose, hd.choose_spec⟩

/-! ### 整系数：清除分母 -/

/-- 整配对。 -/
def pairingZ (v : κ → ℤ) (dir : κ → ℤ) : ℤ := ∑ k, v k * dir k

lemma pairingZ_sum_smul (c : ι → ℤ) (v : ι → (κ → ℤ)) (dir : κ → ℤ) :
    pairingZ (∑ i, c i • v i) dir = ∑ i, c i * pairingZ (v i) dir := by
  simp only [pairingZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
    Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]

lemma pairingZ_zero (dir : κ → ℤ) : pairingZ 0 dir = 0 := by simp [pairingZ]

/-- 有理向量有正的整倍。 -/
lemma exists_int_multiple {ν : Type*} [Fintype ν] (q : ν → ℚ) :
    ∃ (d : ℤ) (n : ν → ℤ), 0 < d ∧ ∀ k, (n k : ℚ) = d * q k := by
  refine ⟨((∏ k, (q k).den : ℕ) : ℤ),
    fun k => (q k).num * (((∏ k', (q k').den) / (q k).den : ℕ) : ℤ), ?_, ?_⟩
  · exact_mod_cast Finset.prod_pos (s := Finset.univ) (f := fun k => (q k).den) fun k _ =>
      (q k).den_pos
  · intro k
    have hdvd : (q k).den ∣ ∏ k', (q k').den :=
      Finset.dvd_prod_of_mem (fun k' => (q k').den) (Finset.mem_univ k)
    have hnum : (((q k).num : ℚ) / ((q k).den : ℚ)) = (q k : ℚ) := Rat.num_div_den (q k)
    simp only [Int.cast_mul, Int.cast_natCast]
    simp only [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (q k).den_ne_zero), Nat.cast_prod]
    conv_rhs => rw [← hnum]
    ring


lemma pos_of_int_multiple {ν : Type*} {d : ℤ} {n : ν → ℤ} {q : ν → ℚ} (hd : 0 < d)
    (h : ∀ k, (n k : ℚ) = d * q k) {k : ν} (hk : 0 < n k) : 0 < q k := by
  have : 0 < (n k : ℚ) := Int.cast_pos.mpr hk
  rw [h k] at this
  exact (mul_pos_iff_of_pos_left (Int.cast_pos.mpr hd)).mp this

lemma nonneg_of_int_multiple {ν : Type*} {d : ℤ} {n : ν → ℤ} {q : ν → ℚ} (hd : 0 < d)
    (h : ∀ k, (n k : ℚ) = d * q k) {k : ν} (hk : 0 ≤ n k) : 0 ≤ q k := by
  have : 0 ≤ (n k : ℚ) := Int.cast_nonneg_iff.mpr hk
  rw [h k] at this
  exact (mul_nonneg_iff_of_pos_left (Int.cast_pos.mpr hd)).mp this

/-- Gordan 定理（整系数）。 -/
theorem gordan_int [Nonempty ι] (v : ι → (κ → ℤ)) :
    (∃ c : ι → ℤ, (∀ i, 0 < c i) ∧ ∑ i, c i • v i = 0) ↔
      ¬ ∃ dir : κ → ℤ, (∀ i, 0 ≤ pairingZ (v i) dir) ∧ ∃ i, 0 < pairingZ (v i) dir := by
  constructor
  · rintro ⟨c, hc, hz⟩ ⟨dir, hnn, i, hpos⟩
    have hsum : (0 : ℤ) = ∑ j, c j * pairingZ (v j) dir := by
      rw [← pairingZ_sum_smul c v dir, hz, pairingZ_zero]
    have hlt : 0 < ∑ j, c j * pairingZ (v j) dir :=
      Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hc j)) (hnn j))
        ⟨i, Finset.mem_univ i, mul_pos (hc i) hpos⟩
    linarith
  · intro h
    -- 没有有理退化方向
    have hQ : ¬ ∃ dir : κ → ℚ, (∀ i, 0 ≤ pairingQ (fun k => (v i k : ℚ)) dir) ∧
        ∃ i, 0 < pairingQ (fun k => (v i k : ℚ)) dir := by
      rintro ⟨dir, hnn, i, hpos⟩
      obtain ⟨d, n, hdpos, hn⟩ := exists_int_multiple dir
      have hint : ∀ k, pairingQ (fun k' => (v k k' : ℚ)) (fun k' => (n k' : ℚ))
          = ((pairingZ (v k) n : ℤ) : ℚ) := by
        intro k
        simp only [pairingQ, pairingZ, Int.cast_sum, Int.cast_mul]
      have hscale : ∀ k, ((pairingZ (v k) n : ℤ) : ℚ)
          = (d : ℚ) * pairingQ (fun k' => (v k k' : ℚ)) dir := by
        intro k
        rw [← hint k]
        simp only [pairingQ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by rw [hn k']; ring
      refine h ⟨n, fun k => ?_, i, ?_⟩
      · exact Int.cast_nonneg_iff.mp
          (by rw [hscale k]; exact mul_nonneg (Int.cast_pos.mpr hdpos).le (hnn k))
      · exact Int.cast_pos.mp (by rw [hscale i]; exact mul_pos (Int.cast_pos.mpr hdpos) hpos)
    obtain ⟨c, hc, hz⟩ := gordan_rat (fun i k => (v i k : ℚ)) |>.mpr hQ
    -- 清除分母
    obtain ⟨d, n, hd, hn⟩ := exists_int_multiple c
    refine ⟨n, fun i => Int.cast_pos.mp
      (by rw [hn i]; exact mul_pos (Int.cast_pos.mpr hd) (hc i)), ?_⟩
    funext k
    have hL : (((∑ i, n i • v i) k : ℤ) : ℚ) = ∑ i, (n i : ℚ) * ((v i k : ℤ) : ℚ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    refine Rat.intCast_injective ?_
    rw [hL]
    have h0 := congrFun hz k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [show ∑ i, (n i : ℚ) * ((v i k : ℤ) : ℚ) = (d : ℚ) * ∑ i, c i * ((v i k : ℤ) : ℚ) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hn i]; ring]
    rw [h0, mul_zero]
    simp

/-- Stiemke 定理（整系数）。 -/
theorem stiemke_int [Nonempty ι] (v : ι → (κ → ℤ)) :
    (∃ c : ι → ℤ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∑ i, c i • v i = 0) ↔
      ¬ ∃ dir : κ → ℤ, ∀ i, 0 < pairingZ (v i) dir := by
  constructor
  · intro h
    obtain ⟨c, hnne, hpos, hz⟩ := h
    obtain ⟨i₀, hpos⟩ := hpos
    intro ⟨dir, hd⟩
    have hsum : (0 : ℤ) = ∑ j, c j * pairingZ (v j) dir := by
      rw [← pairingZ_sum_smul c v dir, hz, pairingZ_zero]
    have hlt : 0 < ∑ j, c j * pairingZ (v j) dir :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hnne j) (le_of_lt (hd j)))
        ⟨i₀, Finset.mem_univ i₀, mul_pos hpos (hd i₀)⟩
    linarith
  · intro h
    -- 没有有理严格正方向
    have hQ : ¬ ∃ dir : κ → ℚ, ∀ i, 0 < pairingQ (fun k => (v i k : ℚ)) dir := by
      rintro ⟨dir, hd⟩
      obtain ⟨d, n, hdpos, hn⟩ := exists_int_multiple dir
      have hint : ∀ k, pairingQ (fun k' => (v k k' : ℚ)) (fun k' => (n k' : ℚ))
          = ((pairingZ (v k) n : ℤ) : ℚ) := by
        intro k
        simp only [pairingQ, pairingZ, Int.cast_sum, Int.cast_mul]
      have hscale : ∀ k, ((pairingZ (v k) n : ℤ) : ℚ)
          = (d : ℚ) * pairingQ (fun k' => (v k k' : ℚ)) dir := by
        intro k
        rw [← hint k]
        simp only [pairingQ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by rw [hn k']; ring
      exact h ⟨n, fun i =>
        Int.cast_pos.mp (by rw [hscale i]; exact mul_pos (Int.cast_pos.mpr hdpos) (hd i))⟩
    obtain ⟨c, hnne, hpos, hz⟩ := stiemke_rat (fun i k => (v i k : ℚ)) |>.mpr hQ
    obtain ⟨i₀, hpos⟩ := hpos
    -- 清除分母
    obtain ⟨d, n, hd, hn⟩ := exists_int_multiple c
    have hn0 : ∀ i, 0 ≤ n i := fun i => Int.cast_nonneg_iff.mp
      (by rw [hn i]; exact mul_nonneg (Int.cast_pos.mpr hd).le (hnne i))
    have hn1 : 0 < n i₀ := Int.cast_pos.mp (by rw [hn i₀]; exact mul_pos (Int.cast_pos.mpr hd) hpos)
    refine ⟨n, hn0, ⟨i₀, hn1⟩, ?_⟩
    funext k
    have hL : (((∑ i, n i • v i) k : ℤ) : ℚ) = ∑ i, (n i : ℚ) * ((v i k : ℤ) : ℚ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    refine Rat.intCast_injective ?_
    rw [hL]
    have h0 := congrFun hz k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [show ∑ i, (n i : ℚ) * ((v i k : ℤ) : ℚ) = (d : ℚ) * ∑ i, c i * ((v i k : ℤ) : ℚ) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hn i]; ring]
    rw [h0, mul_zero]
    simp

/-- 权锥判据（整系数）：恰一成立——存在非零非负的整系数权关系（平衡单项式），
或存在一参数子群 `λ : κ → ℤ` 使所有权同时为正（此时原点是唯一闭轨道）。 -/
theorem weightCone_criterion [Nonempty ι] (v : ι → (κ → ℤ)) :
    (∃ c : ι → ℤ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∑ i, c i • v i = 0) ∨
      (∃ dir : κ → ℤ, ∀ i, 0 < pairingZ (v i) dir) := by
  rcases em (∃ dir : κ → ℤ, ∀ i, 0 < pairingZ (v i) dir) with h | h
  · exact Or.inr h
  · exact Or.inl ((stiemke_int v).mpr h)

end Rational

end Harder


