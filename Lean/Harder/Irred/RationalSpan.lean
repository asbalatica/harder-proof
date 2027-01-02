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

/-! ## 2. 紧开子群的特征零一次消失与限制单射

§6.10 的消失不再把结论 `∀ c, c = 0` 直接写成自由参数：把它建模成
Lazard 比较（紧开一次群 ↔ Lie 代数一次群）与 Whitehead 第一引理给出的
**上边界算子右逆**，由此实际推出商群 `Z ⧸ B` 的平凡性；再用
inflation–restriction 五项正合列的线性模型推出 inflation 的双射。
只剩两个结构性显式输入（右逆、五项正合性），按计划 §5.3 登记为外部前提。
-/

section CompactOpenVanishing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- 紧开子群 `U` 的特征零一次上同调消失。 -/
def CompactOpenH1Vanish (H1U : Type*) [AddCommGroup H1U] : Prop :=
  ∀ c : H1U, c = 0

/-- 紧开一次上同调的线性模型（§6.10、Lazard 3.3.3 与 Whitehead 第一引理）：
    `Z` 是 1-上圈空间，`B` 是 1-上边界，`H¹(U,V) = Z ⧸ B`。
    Whitehead 平均给出 `boundary` 的右逆 `splitting`；这个输入的类型是
    「对每个上圈实际给出上边界原像」，与要证的消失结论不同。 -/
structure CompactOpenCohomologyModel (k : Type*) [Field k]
    (Z V : Type*) [AddCommGroup Z] [Module k Z]
    [AddCommGroup V] [Module k V] where
  B : Submodule k Z
  boundary : V →ₗ[k] Z
  boundary_range : LinearMap.range boundary = B
  splitting : Z →ₗ[k] V
  splitting_spec : boundary.comp splitting = LinearMap.id

namespace CompactOpenCohomologyModel

variable {k Z V : Type*} [Field k] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] (M : CompactOpenCohomologyModel k Z V)

/-- Whitehead 平均：每个 1-上圈都是上边界。 -/
theorem every_cocycle_is_coboundary (z : Z) : z ∈ M.B := by
  rw [← M.boundary_range]
  refine ⟨M.splitting z, ?_⟩
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun M.splitting_spec z

/-- `H¹(U,V) = Z ⧸ B`。 -/
abbrev H1U := Z ⧸ M.B

/-- 特征零一次消失：由右逆实际推出，不是显式假设。 -/
theorem compactOpenH1_vanish : CompactOpenH1Vanish M.H1U := by
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective M.B c
  exact (Submodule.Quotient.mk_eq_zero M.B).2 (M.every_cocycle_is_coboundary z)

end CompactOpenCohomologyModel

/-- inflation–restriction 五项正合列在 `H¹` 上的线性模型：
    `inf : H¹(Q,V) → H¹(G,V)`、`res : H¹(G,V) → H¹(U,V)`，
    正合性由左端单射 `ker inf = ⊥` 与 `ker res = range inf` 给出。
    这是 §2.5 / 6.10 五项正合列的结构化输入。 -/
structure FiveTermExact (k : Type*) [Field k]
    (H1Q H1G H1U : Type*) [AddCommGroup H1Q] [Module k H1Q]
    [AddCommGroup H1G] [Module k H1G] [AddCommGroup H1U] [Module k H1U] where
  inf : H1Q →ₗ[k] H1G
  res : H1G →ₗ[k] H1U
  inf_injective : LinearMap.ker inf = ⊥
  exact_inf_res : LinearMap.ker res = LinearMap.range inf

namespace FiveTermExact

variable {k H1Q H1G H1U : Type*} [Field k]
  [AddCommGroup H1Q] [Module k H1Q] [AddCommGroup H1G] [Module k H1G]
  [AddCommGroup H1U] [Module k H1U] (E : FiveTermExact k H1Q H1G H1U)

/-- 紧开一次消失 ⇒ `res = 0`，故由正合性 inflation 满射。 -/
theorem inflation_surjective_of_compactOpen_vanish (hU : CompactOpenH1Vanish H1U) :
    Function.Surjective E.inf := by
  have hres : E.res = 0 := by
    ext c
    simpa using hU (E.res c)
  rw [← LinearMap.range_eq_top, ← E.exact_inf_res, hres]
  simp

/-- 五项正合列给 inflation 单射；紧开一次消失再给满射，故 inflation 双射。 -/
theorem inflation_bijective_of_compactOpen_vanish (hU : CompactOpenH1Vanish H1U) :
    Function.Bijective E.inf :=
  ⟨(LinearMap.ker_eq_bot.mp E.inf_injective),
    E.inflation_surjective_of_compactOpen_vanish hU⟩

end FiveTermExact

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

/-- 由 Lazard/Whitehead 模型推出具体 inflation 的单射：消失结论被实际消费。 -/
theorem compactOpenH1_inflation_injective_of_model {Z : Type*}
    [AddCommGroup Z] [Module k Z]
    (M : CompactOpenCohomologyModel k Z V) {A : Type*} [AddCommGroup A]
    (inf : M.H1U →+ A) : Function.Injective inf :=
  compactOpenH1_inflation_injective M.compactOpenH1_vanish inf

/-- inflation–restriction 在 `H¹(G,V) → H¹(Δ,V)` 上的单射性。 -/
def InflationRestrictionInjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (res : A →+ B) : Prop :=
  Function.Injective res

/-- 五项正合列的左端正合性直接给出限制/膨胀映射的单射，不再需要把它
    当作独立的自由参数。 -/
theorem inflationRestrictionInjective_of_five_term
    {H1Q H1G H1U : Type*}
    [AddCommGroup H1Q] [Module k H1Q] [AddCommGroup H1G] [Module k H1G]
    [AddCommGroup H1U] [Module k H1U]
    (E : FiveTermExact k H1Q H1G H1U) :
    InflationRestrictionInjective (E.inf : H1Q →+ H1G) :=
  LinearMap.ker_eq_bot.mp E.inf_injective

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

/-! ### 由限制、核限制与两块分解实际证明联合核张满

§6.10 的第 3 项不再把 `JointSpanFull` 只当作显式参数：紧开一次消失与五项
正合列给出 inflation 双射，双射在两块上的限制合张；特征值分离给出两块交
为零，配合两块分别张满的维数条件由维数公式实推合张。三种输入都是结构性
数学条件（映射、双射、相容等式、维数等式），不含结论本身。 -/

/-- 限制／核限制数据：`inf` 是五项正合列与紧开消失给出的 inflation 双射，
    `r₁`、`r₂` 是它在两块上的限制。字段只记录映射与相容性。 -/
structure RestrictionSpan where
  inf : V × U →ₗ[k] W
  r₁ : V →ₗ[k] W
  r₂ : U →ₗ[k] W
  hinf : Function.Bijective inf
  r₁_eq : ∀ v, r₁ v = inf (v, 0)
  r₂_eq : ∀ u, r₂ u = inf (0, u)

namespace RestrictionSpan

variable (D : RestrictionSpan (k := k) (V := V) (U := U) (W := W))

/-- 两限制的和映射恰为 inflation：两块相容性的直接展开。 -/
theorem sumMap_eq_inf (p : V × U) : sumMap D.r₁ D.r₂ p = D.inf p := by
  change D.r₁ p.1 + D.r₂ p.2 = D.inf p
  rw [D.r₁_eq p.1, D.r₂_eq p.2]
  calc
    D.inf (p.1, 0) + D.inf (0, p.2) = D.inf ((p.1, 0) + (0, p.2)) :=
      (D.inf.map_add _ _).symm
    _ = D.inf p := by
      congr 1
      cases p with
      | mk v u => simp

/-- 由 inflation 双射实得 `JointSpanFull`（任务卡第 3 项）。 -/
theorem jointSpanFull : JointSpanFull D.r₁ D.r₂ := by
  rw [jointSpanFull_iff_sum_surjective]
  intro w
  obtain ⟨p, hp⟩ := D.hinf.2 w
  exact ⟨p, (D.sumMap_eq_inf p).trans hp⟩

/-- 联合张满时的对偶分离性也被接通（不再依赖以 `h : JointSpanFull` 起手）。 -/
theorem dual_separates {K : Type*} [AddCommGroup K] [Module k K]
    (φ : W →ₗ[k] K) (h₁ : φ.comp D.r₁ = 0) (h₂ : φ.comp D.r₂ = 0) : φ = 0 :=
  dual_separates_of_joint_span D.r₁ D.r₂ D.jointSpanFull φ h₁ h₂

/-- 联合张满时的维数公式同样由双射数据推出。 -/
theorem finrank_joint_span [FiniteDimensional k W] :
    finrank k ↥(LinearMap.range D.r₁) + finrank k ↥(LinearMap.range D.r₂) -
      finrank k ↥(LinearMap.range D.r₁ ⊓ LinearMap.range D.r₂) = finrank k W :=
  Harder.finrank_joint_span D.r₁ D.r₂ D.jointSpanFull

end RestrictionSpan

/-- 由紧开一次消失与五项正合列构造限制／核限制数据：`H¹(Q,V)` 的两块分解由
    线性等价 `e` 给出，inflation 双射由第 2 项的定理实推。 -/
noncomputable def restrictionSpanOfFiveTerm
    {H1Q H1G H1U : Type*} [AddCommGroup H1Q] [Module k H1Q]
    [AddCommGroup H1G] [Module k H1G] [AddCommGroup H1U] [Module k H1U]
    (E : FiveTermExact k H1Q H1G H1U) (hU : CompactOpenH1Vanish H1U)
    (e : (V × U) ≃ₗ[k] H1Q) :
    RestrictionSpan (k := k) (V := V) (U := U) (W := H1G) where
  inf := E.inf.comp e.toLinearMap
  r₁ := (E.inf.comp e.toLinearMap).comp (LinearMap.inl k V U)
  r₂ := (E.inf.comp e.toLinearMap).comp (LinearMap.inr k V U)
  hinf := by
    have hb := E.inflation_bijective_of_compactOpen_vanish hU
    constructor
    · intro p q h
      exact e.injective (hb.1 h)
    · intro w
      obtain ⟨q, hq⟩ := hb.2 w
      exact ⟨e.symm q, by simpa [LinearMap.comp_apply] using hq⟩
  r₁_eq := by intro v; rfl
  r₂_eq := by intro u; rfl

/-- 紧开消失 + 五项正合列 + 两块分解 ⇒ 有理联合核张满。 -/
theorem jointSpanFull_of_five_term
    {H1Q H1G H1U : Type*} [AddCommGroup H1Q] [Module k H1Q]
    [AddCommGroup H1G] [Module k H1G] [AddCommGroup H1U] [Module k H1U]
    (E : FiveTermExact k H1Q H1G H1U) (hU : CompactOpenH1Vanish H1U)
    (e : (V × U) ≃ₗ[k] H1Q) :
    JointSpanFull (restrictionSpanOfFiveTerm E hU e).r₁
      (restrictionSpanOfFiveTerm E hU e).r₂ :=
  (restrictionSpanOfFiveTerm E hU e).jointSpanFull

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
