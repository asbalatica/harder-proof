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

/-! ## 2. 紧像商群的特征零一次消失与限制单射

§6.10（`lem:rationaltest`）对正合列 `1 → H → G → Q → 1`（`H` 为联合核，
`Q` 为紧 `p`-进 Lie 像商群），由 Lazard 比较（紧像一次群 ↔ Lie 代数一次群）与
Whitehead 第一引理给出的**上边界算子右逆**，推出**商群**的 `H¹(Q, V) = 0`。
再代入 inflation–restriction 五项正合列
`0 → H¹(Q, V) --inf--> H¹(G, V) --res--> H¹(H, V)^Q`，
得出**限制映射 `res` 单射**（而不是反过来由 `H¹(H, V) = 0` 推 `inf` 双射）。
只剩两个结构性显式输入（右逆、五项正合性），按计划 §5.3 登记为外部前提。
-/

section CompactImageVanishing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- 紧 `p`-进 Lie 像商群 `Q` 的特征零一次上同调消失 `H¹(Q, V) = 0`。 -/
def CompactImageH1Vanish (H1Q : Type*) [AddCommGroup H1Q] : Prop :=
  ∀ c : H1Q, c = 0

/-- 紧像一次上同调的线性模型（§6.10、Lazard 3.3.3 与 Whitehead 第一引理）：
    `Z` 是 1-上圈空间，`B` 是 1-上边界，`H¹(Q, V) = Z ⧸ B`。
    Whitehead 平均给出 `boundary` 的右逆 `splitting`。 -/
structure CompactImageCohomologyModel (k : Type*) [Field k]
    (Z V : Type*) [AddCommGroup Z] [Module k Z]
    [AddCommGroup V] [Module k V] where
  B : Submodule k Z
  boundary : V →ₗ[k] Z
  boundary_range : LinearMap.range boundary = B
  splitting : Z →ₗ[k] V
  splitting_spec : boundary.comp splitting = LinearMap.id

namespace CompactImageCohomologyModel

variable {k Z V : Type*} [Field k] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] (M : CompactImageCohomologyModel k Z V)

/-- Whitehead 平均：每个 1-上圈都是上边界。 -/
theorem every_cocycle_is_coboundary (z : Z) : z ∈ M.B := by
  rw [← M.boundary_range]
  refine ⟨M.splitting z, ?_⟩
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun M.splitting_spec z

/-- `H¹(Q, V) = Z ⧸ B`。 -/
abbrev H1Q := Z ⧸ M.B

/-- 紧像特征零一次消失：由右逆实际推出，不是显式假设。 -/
theorem compactImageH1_vanish : CompactImageH1Vanish M.H1Q := by
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective M.B c
  exact (Submodule.Quotient.mk_eq_zero M.B).2 (M.every_cocycle_is_coboundary z)

end CompactImageCohomologyModel

/-- inflation–restriction 五项正合列在 `H¹` 上的线性模型：
    `0 → H¹(Q, V) --inf--> H¹(G, V) --res--> H¹(H, V)^Q`，
    其中 `Q = G/H` 为紧像商群，`H` 为联合核；正合性由 `ker inf = ⊥` 与
    `ker res = range inf` 给出。 -/
structure FiveTermExact (k : Type*) [Field k]
    (H1Q H1G H1H : Type*) [AddCommGroup H1Q] [Module k H1Q]
    [AddCommGroup H1G] [Module k H1G] [AddCommGroup H1H] [Module k H1H] where
  inf : H1Q →ₗ[k] H1G
  res : H1G →ₗ[k] H1H
  inf_injective : LinearMap.ker inf = ⊥
  exact_inf_res : LinearMap.ker res = LinearMap.range inf

namespace FiveTermExact

variable {k H1Q H1G H1H : Type*} [Field k]
  [AddCommGroup H1Q] [Module k H1Q] [AddCommGroup H1G] [Module k H1G]
  [AddCommGroup H1H] [Module k H1H] (E : FiveTermExact k H1Q H1G H1H)

/-- 正确方向的 inflation–restriction：紧像商群 `H¹(Q, V) = 0` 使 `inf = 0`，
    从而 `ker res = range inf = ⊥`，即**限制映射 `res : H¹(G, V) → H¹(H, V)^Q` 单射**。 -/
theorem restriction_injective_of_compactImage_vanish
    (hQ : CompactImageH1Vanish H1Q) :
    Function.Injective E.res := by
  rw [← LinearMap.ker_eq_bot, E.exact_inf_res, Submodule.eq_bot_iff]
  rintro x ⟨q, rfl⟩
  rw [hQ q, map_zero]

end FiveTermExact

/-- 消失条件等价于 `H¹(Q, V)` 为子单例。 -/
theorem compactImageH1_subsingleton {H1Q : Type*} [AddCommGroup H1Q]
    (h : CompactImageH1Vanish H1Q) : Subsingleton H1Q :=
  ⟨fun x y => by rw [h x, h y]⟩

/-- inflation–restriction 给出的限制映射单射性。 -/
def InflationRestrictionInjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (res : A →+ B) : Prop :=
  Function.Injective res

/-- 五项正合列 + 紧像消失 `H¹(Q, V) = 0` 推出限制映射 `E.res` 单射。 -/
theorem restrictionInjective_of_five_term
    {H1Q H1G H1H : Type*}
    [AddCommGroup H1Q] [Module k H1Q] [AddCommGroup H1G] [Module k H1G]
    [AddCommGroup H1H] [Module k H1H]
    (E : FiveTermExact k H1Q H1G H1H)
    (hQ : CompactImageH1Vanish H1Q) :
    InflationRestrictionInjective (E.res : H1G →+ H1H) :=
  E.restriction_injective_of_compactImage_vanish hQ

/-- 由 Lazard/Whitehead 模型与五项正合列直接推出限制映射单射。 -/
theorem restrictionInjective_of_model {Z H1G H1H : Type*}
    [AddCommGroup Z] [Module k Z]
    [AddCommGroup H1G] [Module k H1G] [AddCommGroup H1H] [Module k H1H]
    (M : CompactImageCohomologyModel k Z V)
    (E : FiveTermExact k M.H1Q H1G H1H) :
    InflationRestrictionInjective (E.res : H1G →+ H1H) :=
  restrictionInjective_of_five_term E M.compactImageH1_vanish

/-- 若限制在有理联合核上单射，则联合核上的线性关系只能在全群上平凡。 -/
theorem joint_kernel_independence {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    (res : V →+ V) (hinj : InflationRestrictionInjective res)
    (fA : A →ₗ[k] V) (fB : B →ₗ[k] V)
    (hdep : ∀ a b, res (fA a + fB b) = 0) :
    ∀ a b, fA a + fB b = 0 := by
  intro a b
  apply hinj
  simpa using hdep a b

end CompactImageVanishing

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

/-! ### 由限制单射、特征值分离与维数公式实际证明联合核张满

§6.10 的第 3 项采用论文的正确方向：紧像商群的 `H¹(Qᵢ, Vᵢ) = 0` 代入五项正合列
给出两块限制映射 `resᵢ : H¹(G, Vᵢ) → H¹(H, Vᵢ)^Qᵢ` 单射；再由单射嵌入环境空间 `W`
（如第 1 节的特征值分离保证两块交为零），配合维数等式实推 `JointSpanFull`。 -/

/-- 由两块限制单射、互异特征值分离与维数公式实证联合核张满（`lem:rationaltest`）。 -/
theorem jointSpanFull_of_five_term [FiniteDimensional k W]
    {H1Q₁ H1Q₂ H1H₁ H1H₂ : Type*}
    [AddCommGroup H1Q₁] [Module k H1Q₁] [AddCommGroup H1Q₂] [Module k H1Q₂]
    [AddCommGroup H1H₁] [Module k H1H₁] [AddCommGroup H1H₂] [Module k H1H₂]
    [FiniteDimensional k V] [FiniteDimensional k U]
    (E₁ : FiveTermExact k H1Q₁ V H1H₁) (hQ₁ : CompactImageH1Vanish H1Q₁)
    (E₂ : FiveTermExact k H1Q₂ U H1H₂) (hQ₂ : CompactImageH1Vanish H1Q₂)
    (ι₁ : H1H₁ →ₗ[k] W) (hι₁ : Function.Injective ι₁)
    (ι₂ : H1H₂ →ₗ[k] W) (hι₂ : Function.Injective ι₂)
    (T : W →ₗ[k] W) {lam1 lam2 : k} (hlam : lam1 ≠ lam2)
    (hS₁ : ∀ v : V, T (ι₁ (E₁.res v)) = lam1 • ι₁ (E₁.res v))
    (hS₂ : ∀ u : U, T (ι₂ (E₂.res u)) = lam2 • ι₂ (E₂.res u))
    (hdim : finrank k V + finrank k U = finrank k W) :
    JointSpanFull (ι₁.comp E₁.res) (ι₂.comp E₂.res) := by
  have hr₁ : Function.Injective (ι₁.comp E₁.res) :=
    hι₁.comp (E₁.restriction_injective_of_compactImage_vanish hQ₁)
  have hr₂ : Function.Injective (ι₂.comp E₂.res) :=
    hι₂.comp (E₂.restriction_injective_of_compactImage_vanish hQ₂)
  have hrange :
      finrank k ↥(LinearMap.range (ι₁.comp E₁.res)) +
        finrank k ↥(LinearMap.range (ι₂.comp E₂.res)) = finrank k W := by
    rw [LinearMap.finrank_range_of_inj hr₁, LinearMap.finrank_range_of_inj hr₂]
    exact hdim
  have hdis : LinearMap.range (ι₁.comp E₁.res) ⊓ LinearMap.range (ι₂.comp E₂.res) = ⊥ := by
    apply simple_blocks_no_graph T hlam
    · rintro _ ⟨v, rfl⟩
      exact hS₁ v
    · rintro _ ⟨u, rfl⟩
      exact hS₂ u
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (ι₁.comp E₁.res)) (LinearMap.range (ι₂.comp E₂.res))
  rw [hdis] at hsup
  exact Submodule.eq_top_of_finrank_eq (by simpa using hsup |>.trans hrange)

/-- 两块交为零且维数相加等于全维数 ⇒ 合张为全空间（有限维维数公式）。 -/
theorem sup_eq_top_of_disjoint_of_finrank [FiniteDimensional k W]
    (S₁ S₂ : Submodule k W) (hdis : S₁ ⊓ S₂ = ⊥)
    (hdim : finrank k ↥S₁ + finrank k ↥S₂ = finrank k W) :
    S₁ ⊔ S₂ = ⊤ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have h' : finrank k ↥(S₁ ⊔ S₂) = finrank k ↥S₁ + finrank k ↥S₂ := by
    rw [hdis] at h
    simpa using h
  exact Submodule.eq_top_of_finrank_eq (h'.trans hdim)

/-- 第 1 项的特征值分离（交为零）+ 两块分别张满的维数条件 ⇒ 合张。 -/
theorem sup_eq_top_of_eigenvalue_separation [FiniteDimensional k W]
    (T : W →ₗ[k] W) {lam1 lam2 : k} (hlam : lam1 ≠ lam2)
    (S₁ S₂ : Submodule k W)
    (hS₁ : ∀ v ∈ S₁, T v = lam1 • v) (hS₂ : ∀ v ∈ S₂, T v = lam2 • v)
    (hdim : finrank k ↥S₁ + finrank k ↥S₂ = finrank k W) :
    S₁ ⊔ S₂ = ⊤ :=
  sup_eq_top_of_disjoint_of_finrank S₁ S₂
    (simple_blocks_no_graph T hlam S₁ S₂ hS₁ hS₂) hdim

/-- 实例化到两组限制映射：第 1 项与第 3 项在此接通，`JointSpanFull` 被证明。 -/
theorem jointSpanFull_of_eigenvalue_separation [FiniteDimensional k W]
    (T : W →ₗ[k] W) {lam1 lam2 : k} (hlam : lam1 ≠ lam2)
    (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W)
    (hS₁ : ∀ v, T (r₁ v) = lam1 • r₁ v)
    (hS₂ : ∀ u, T (r₂ u) = lam2 • r₂ u)
    (hdim : finrank k ↥(LinearMap.range r₁) + finrank k ↥(LinearMap.range r₂) =
      finrank k W) :
    JointSpanFull r₁ r₂ := by
  apply sup_eq_top_of_eigenvalue_separation T hlam
    (LinearMap.range r₁) (LinearMap.range r₂)
  · intro v hv
    rcases hv with ⟨x, rfl⟩
    exact hS₁ x
  · intro u hu
    rcases hu with ⟨x, rfl⟩
    exact hS₂ x
  · exact hdim

end RationalJointSpan

end Harder
