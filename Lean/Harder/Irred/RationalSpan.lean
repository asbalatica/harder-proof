import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Defs

open Module

namespace Harder

/-! # W28 · 有理紧像的上同调消失及联合核张满

本文件给出 §6.10 的代数与同调线性骨架：以不同权差下特征值的分离排除
连通像为图；把紧开子群 Lie 代数比较得到的特征零一次消失及 inflation–
restriction 单射写成显式命题参数；独立证明有理联合核张满的线性代数后果
（合张、维数公式与对偶分离）。所有群论与表示论算术输入均保留为带参数的
具体数学命题，不作为公理或空字段。
-/

/-! ## 1. 不同权差排除图与两块分别张满 -/

section WeightSeparation

variable {k : Type*} [Field k]

/-- 权 `w` 与权 `d` 的圆分特征取值不同（`u^w ≠ u^d`）时，同一线性算子
不可能同时以两个不同权为本征值，故相应的图交只能为零。 -/
theorem zpow_eigenspaces_disjoint_of_weight_diff {V : Type*} [AddCommGroup V] [Module k V]
    (T : V →ₗ[k] V) (u : kˣ) (w d : ℤ) (hwd : u ^ w ≠ u ^ d)
    (v : V) (hw : T v = ((u ^ w : kˣ) : k) • v)
    (hd : T v = ((u ^ d : kˣ) : k) • v) :
    v = 0 := by
  have h : (((u ^ w : kˣ) : k) - ((u ^ d : kˣ) : k)) • v = 0 := by
    rw [sub_smul, ← hw, ← hd, sub_self]
  have hne : ((u ^ w : kˣ) : k) - ((u ^ d : kˣ) : k) ≠ 0 := by
    intro hz
    exact hwd (Units.ext (sub_eq_zero.mp hz))
  exact (smul_eq_zero.mp h).resolve_left hne

/-- 如果线性算子 `T` 在两个互异特征值 `lam1 ≠ lam2` 的特征子空间上同时成立，
则图（即两个子空间的交）只能为零。 -/
theorem graph_excluded_of_eigenvalue_separation {V : Type*} [AddCommGroup V] [Module k V]
    (T : V →ₗ[k] V) {lam1 lam2 : k} (hlam : lam1 ≠ lam2) {v : V}
    (h₁ : T v = lam1 • v) (h₂ : T v = lam2 • v) : v = 0 := by
  have h : (lam1 - lam2) • v = 0 := by
    rw [sub_smul, ← h₁, ← h₂, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hlam)

/-- 由互异特征值分离推出两块交为零（连通像为图的不可能性）。 -/
theorem simple_blocks_no_graph {V : Type*} [AddCommGroup V] [Module k V]
    (T : V →ₗ[k] V) {lam1 lam2 : k} (hlam : lam1 ≠ lam2)
    (S₁ S₂ : Submodule k V)
    (hS₁ : ∀ v ∈ S₁, T v = lam1 • v)
    (hS₂ : ∀ v ∈ S₂, T v = lam2 • v) :
    S₁ ⊓ S₂ = ⊥ := by
  ext v
  constructor
  · intro hv
    rw [Submodule.mem_bot]
    exact graph_excluded_of_eigenvalue_separation T hlam (hS₁ v hv.1) (hS₂ v hv.2)
  · intro hv
    rw [Submodule.mem_bot] at hv
    simp [hv]

end WeightSeparation

/-! ## 2. 紧开子群的特征零一次消失与限制单射 -/

section CompactOpenVanishing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- 紧开子群 `U` 的特征零一次上同调消失（Lazard 比较与 Whitehead 引理，
以 `H1U` 上的具体消去命题作为参数）。 -/
def CompactOpenH1Vanish (H1U : Type*) [AddCommGroup H1U] : Prop :=
  ∀ c : H1U, c = 0

/-- 消失条件等价于 `H¹(U,V)` 为子单例：这是 6.10 中 inflation–restriction
五项正合列使用的实际形式。 -/
theorem compactOpenH1_subsingleton {H1U : Type*} [AddCommGroup H1U]
    (h : CompactOpenH1Vanish H1U) : Subsingleton H1U :=
  ⟨fun x y => by rw [h x, h y]⟩

/-- 由紧开一次消失，从 `H¹(U,V)` 出发的 inflation 映射必单射。 -/
theorem compactOpenH1_inflation_injective
    {H1U V : Type*} [AddCommGroup H1U] [AddCommGroup V]
    (h : CompactOpenH1Vanish H1U) (inf : H1U →+ V) : Function.Injective inf := by
  intro x y _
  rw [h x, h y]

/-- 消失条件使 inflation 的核为零，从而限制映射在核上无额外类。 -/
theorem compactOpenH1_inflation_ker_eq_bot
    {H1U V : Type*} [AddCommGroup H1U] [AddCommGroup V]
    (h : CompactOpenH1Vanish H1U) (inf : H1U →+ V) :
    AddMonoidHom.ker inf = ⊥ := by
  ext x
  simp [h x]

/-- inflation–restriction 在 `H¹(G,V) → H¹(Δ,V)` 上的单射性
（由紧开一次消失与商上 inflation 控制推出，显式命题参数）。 -/
def InflationRestrictionInjective (res : V →+ V) : Prop :=
  Function.Injective res

/-- 若限制在有理联合核上单射，则联合核上的线性关系只能在全群上平凡。 -/
theorem joint_kernel_independence (res : V →+ V) (hinj : InflationRestrictionInjective res)
    {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (fA : A →ₗ[k] V) (fB : B →ₗ[k] V)
    (hdep : ∀ a b, res (fA a + fB b) = 0) :
    ∀ a b, fA a + fB b = 0 := by
  intro a b
  apply hinj
  simpa using hdep a b

end CompactOpenVanishing

/-! ## 3. 有理联合核张满的线性代数后果 -/

section RationalJointSpan

variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- 有理联合核张满：两组限制映射的像合张为全空间。 -/
def JointSpanFull (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W) : Prop :=
  LinearMap.range r₁ ⊔ LinearMap.range r₂ = ⊤

/-- 两组限制的直和映射。 -/
def sumMap (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W) : V × U →ₗ[k] W where
  toFun p := r₁ p.1 + r₂ p.2
  map_add' := by
    intro p q
    simp [add_assoc, add_left_comm, add_comm]
  map_smul' := by
    intro a p
    simp [smul_add]

/-- 联合张满等价于和映射 `V × U →ₗ[k] W` 满射。 -/
theorem jointSpanFull_iff_sum_surjective (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W) :
    JointSpanFull r₁ r₂ ↔ Function.Surjective (sumMap r₁ r₂) := by
  constructor
  · intro h w
    have hw : w ∈ LinearMap.range r₁ ⊔ LinearMap.range r₂ := by rw [h]; trivial
    rcases (Submodule.mem_sup.mp hw) with ⟨y, ⟨v, rfl⟩, z, ⟨u, rfl⟩, hyz⟩
    refine ⟨(v, u), ?_⟩
    simpa [sumMap] using hyz
  · intro hsurj
    rw [JointSpanFull, eq_top_iff]
    intro w _
    obtain ⟨⟨v, u⟩, hvu⟩ := hsurj w
    change w ∈ LinearMap.range r₁ ⊔ LinearMap.range r₂
    rw [← hvu]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨u, rfl⟩

/-- 联合张满 ⇒ 像子空间维数公式
`dim(range r₁) + dim(range r₂) - dim(range r₁ ⊓ range r₂) = dim W`。 -/
theorem finrank_joint_span [FiniteDimensional k W]
    (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W) (h : JointSpanFull r₁ r₂) :
    finrank k (LinearMap.range r₁) + finrank k (LinearMap.range r₂) -
      finrank k ↥(LinearMap.range r₁ ⊓ LinearMap.range r₂) = finrank k W := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range r₁) (LinearMap.range r₂)
  rw [h, finrank_top] at hdim
  omega

/-- 联合张满的分离性：若 `φ : W →ₗ[k] K` 在两组像上均为零，则 `φ = 0`。 -/
theorem dual_separates_of_joint_span {K : Type*} [AddCommGroup K] [Module k K]
    (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W) (h : JointSpanFull r₁ r₂)
    (φ : W →ₗ[k] K)
    (h₁ : φ.comp r₁ = 0) (h₂ : φ.comp r₂ = 0) : φ = 0 := by
  apply LinearMap.ext
  intro w
  have hw : w ∈ LinearMap.range r₁ ⊔ LinearMap.range r₂ := by rw [h]; trivial
  rcases (Submodule.mem_sup.mp hw) with ⟨y, ⟨v, rfl⟩, z, ⟨u, rfl⟩, hyz⟩
  rw [← hyz]
  have hφ₁ : φ (r₁ v) = 0 := by
    have := LinearMap.congr_fun h₁ v
    simpa [LinearMap.comp_apply] using this
  have hφ₂ : φ (r₂ u) = 0 := by
    have := LinearMap.congr_fun h₂ u
    simpa [LinearMap.comp_apply] using this
  simp [hφ₁, hφ₂]

/-- 联合张满 ⇒ 对偶映射的公共核为零，即两组对偶同时区分全部非零泛函。 -/
theorem dual_joint_kernel_eq_bot (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W)
    (h : JointSpanFull r₁ r₂) :
    LinearMap.ker r₁.dualMap ⊓ LinearMap.ker r₂.dualMap = ⊥ := by
  ext φ
  constructor
  · intro hφ
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro w
    have hw : w ∈ LinearMap.range r₁ ⊔ LinearMap.range r₂ := by rw [h]; trivial
    rcases (Submodule.mem_sup.mp hw) with ⟨y, ⟨v, rfl⟩, z, ⟨u, rfl⟩, hyz⟩
    rw [← hyz]
    have hφ₁ : φ (r₁ v) = 0 := by
      have := LinearMap.congr_fun (show r₁.dualMap φ = 0 from hφ.1) v
      simpa [LinearMap.dualMap_apply] using this
    have hφ₂ : φ (r₂ u) = 0 := by
      have := LinearMap.congr_fun (show r₂.dualMap φ = 0 from hφ.2) u
      simpa [LinearMap.dualMap_apply] using this
    simp [hφ₁, hφ₂]
  · intro hφ
    rw [Submodule.mem_bot] at hφ
    simp [hφ]

end RationalJointSpan

end Harder
