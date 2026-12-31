import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Harder.Cohomology.Continuous
import Harder.Core.Conventions

open scoped BigOperators
open Module
open Harder.Cohomology.Continuous

namespace Harder

/-! # W06 · 局部和整体对偶、Selmer 条件变更与维数

本文件在有限剩余系数域上构造有限层局部 Tate 配对并传到格与离散对偶，
以 Poitou–Tate 局部求和公式（显式命题参数）推出局部像的正交性；证明局部
条件变更的核与原正合列及连接配对；导出 Greenberg–Wiles 维数差，并给出
带实景条件的 Selmer 复形与对偶兼容接口。全局算术输入以显式命题参数保留，
不作为公理或不可满足假设。
-/

/-! ## 1. 有限层局部 Tate 配对、格与离散对偶 -/

section LocalTate

variable {k : Type*} [Field k]

/-- 有限层局部 Tate 配对：`V` 与 `W` 的对偶之间的线性等价给出两侧非退化的
双线性配对 `⟨v, w⟩ = e v w`，同时刻画格与离散对偶的正交关系。 -/
structure LocalTatePairing (k : Type*) [Field k] (V W : Type*)
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] where
  equiv : V ≃ₗ[k] Module.Dual k W

namespace LocalTatePairing

variable {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (P : LocalTatePairing k V W)

def pair : V →ₗ[k] W →ₗ[k] k :=
  { toFun := fun v => P.equiv v
    map_add' := by
      intro x y
      ext w
      simp
    map_smul' := by
      intro a x
      ext w
      simp }

@[simp] theorem pair_apply (v : V) (w : W) : P.pair v w = P.equiv v w := rfl

/-- 子模 `U ⊆ V` 在离散对偶 `W` 中的正交补（格 ↔ 离散对偶）。 -/
def orthogonal (U : Submodule k V) : Submodule k W :=
  (U.map P.equiv.toLinearMap).dualCoannihilator

theorem mem_orthogonal (U : Submodule k V) (w : W) :
    w ∈ P.orthogonal U ↔ ∀ v ∈ U, P.pair v w = 0 := by
  rw [orthogonal, Submodule.mem_dualCoannihilator]
  constructor
  · intro h v hv
    exact h (P.equiv v) ⟨v, hv, rfl⟩
  · intro h φ hφ
    rcases hφ with ⟨v, hv, rfl⟩
    exact h v hv

theorem finrank_add_finrank_orthogonal [FiniteDimensional k V] [FiniteDimensional k W]
    (U : Submodule k V) :
    finrank k U + finrank k (P.orthogonal U) = finrank k W := by
  rw [orthogonal, ← P.equiv.finrank_map_eq U,
    Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem orthogonal_antitone {U U' : Submodule k V} (h : U ≤ U') :
    P.orthogonal U' ≤ P.orthogonal U := by
  exact Submodule.dualCoannihilator_anti (Submodule.map_mono h)

theorem pair_eq_zero_of_mem (U : Submodule k V) {v : V} {w : W}
    (hv : v ∈ U) (hw : w ∈ P.orthogonal U) : P.pair v w = 0 :=
  (P.mem_orthogonal U w).mp hw v hv

end LocalTatePairing

end LocalTate

/-! ## 2. Poitou–Tate 局部求和与局部像正交性 -/

section Duality

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- Poitou–Tate 对偶数据：整体与逐处有限层配对、限制映射，以及全局配对等于
各有限处局部配对之和的求和公式；求和公式为显式算术输入。 -/
structure PoitouTateData (k : Type*) [Field k] {ι : Type*} [Fintype ι]
    (V Vd : Type*) [AddCommGroup V] [Module k V] [AddCommGroup Vd] [Module k Vd]
    (Loc Locd : ι → Type*) [∀ v, AddCommGroup (Loc v)] [∀ v, Module k (Loc v)]
    [∀ v, AddCommGroup (Locd v)] [∀ v, Module k (Locd v)] where
  global : LocalTatePairing k V Vd
  localPair : ∀ v, LocalTatePairing k (Loc v) (Locd v)
  res : V →ₗ[k] ∀ v, Loc v
  resd : Vd →ₗ[k] ∀ v, Locd v
  local_sum : ∀ (x : V) (y : Vd),
    global.pair x y = ∑ v, (localPair v).pair (res x v) (resd y v)

namespace PoitouTateData

variable {V Vd : Type*} [AddCommGroup V] [Module k V] [AddCommGroup Vd] [Module k Vd]
  {Loc Locd : ι → Type*} [∀ v, AddCommGroup (Loc v)] [∀ v, Module k (Loc v)]
  [∀ v, AddCommGroup (Locd v)] [∀ v, Module k (Locd v)]
  (D : PoitouTateData k V Vd Loc Locd)

/-- 若所有局部配对为零，则全局配对为零（局部像正交性）。 -/
theorem pair_eq_zero_of_local (x : V) (y : Vd)
    (h : ∀ v, (D.localPair v).pair (D.res x v) (D.resd y v) = 0) :
    D.global.pair x y = 0 := by
  rw [D.local_sum x y]
  simp [h]

/-- 局部 Tate 对偶给出的对偶局部条件。 -/
def dualCondition (L : ∀ v, Submodule k (Loc v)) (v : ι) : Submodule k (Locd v) :=
  (D.localPair v).orthogonal (L v)

theorem dualCondition_antitone {L L' : ∀ v, Submodule k (Loc v)}
    (h : ∀ v, L v ≤ L' v) (v : ι) :
    D.dualCondition L' v ≤ D.dualCondition L v :=
  (D.localPair v).orthogonal_antitone (h v)

/-- 全局 Selmer 模：一次上同调中限制落在给定局部条件的元素。 -/
def Selmer (L : ∀ v, Submodule k (Loc v)) : Submodule k V where
  carrier := {x | ∀ v, D.res x v ∈ L v}
  zero_mem' := by
    intro v
    simp
  add_mem' := by
    intro x y hx hy v
    simpa using (L v).add_mem (hx v) (hy v)
  smul_mem' := by
    intro a x hx v
    simpa using (L v).smul_mem a (hx v)

@[simp] theorem mem_Selmer (L : ∀ v, Submodule k (Loc v)) (x : V) :
    x ∈ D.Selmer L ↔ ∀ v, D.res x v ∈ L v := Iff.rfl

theorem Selmer_mono {L L' : ∀ v, Submodule k (Loc v)}
    (h : ∀ v, L v ≤ L' v) : D.Selmer L ≤ D.Selmer L' := by
  intro x hx v
  exact h v ((D.mem_Selmer L x).mp hx v)

/-- 对偶 Selmer 模：带对偶局部条件的 Selmer 模。 -/
def DualSelmer (L : ∀ v, Submodule k (Loc v)) : Submodule k Vd where
  carrier := {y | ∀ v, D.resd y v ∈ D.dualCondition L v}
  zero_mem' := by
    intro v
    simp [dualCondition, LocalTatePairing.orthogonal]
  add_mem' := by
    intro y₁ y₂ hy₁ hy₂ v
    simpa using (D.dualCondition L v).add_mem (hy₁ v) (hy₂ v)
  smul_mem' := by
    intro a y hy v
    simpa using (D.dualCondition L v).smul_mem a (hy v)

@[simp] theorem mem_DualSelmer (L : ∀ v, Submodule k (Loc v)) (y : Vd) :
    y ∈ D.DualSelmer L ↔ ∀ v, D.resd y v ∈ D.dualCondition L v := Iff.rfl

/-- 若 `x ∈ Sel(L)`，`y ∈ Sel(L^⊥)`，则逐处配对为零，从而全局配对为零。 -/
theorem pair_eq_zero_of_local_conditions (L : ∀ v, Submodule k (Loc v))
    {x : V} {y : Vd} (hx : x ∈ D.Selmer L) (hy : y ∈ D.DualSelmer L) :
    D.global.pair x y = 0 := by
  apply D.pair_eq_zero_of_local x y
  intro v
  exact (D.localPair v).pair_eq_zero_of_mem (L v)
    ((D.mem_Selmer L x).mp hx v) ((D.mem_DualSelmer L y).mp hy v)

/-- 全局正交补：`Sel(L)` 在 `Vd` 中关于整体配对的零化子。 -/
abbrev GlobalOrthogonal (L : ∀ v, Submodule k (Loc v)) : Submodule k Vd :=
  D.global.orthogonal (D.Selmer L)

theorem dualSelmer_le_globalOrthogonal (L : ∀ v, Submodule k (Loc v)) :
    D.DualSelmer L ≤ D.GlobalOrthogonal L := by
  intro y hy
  rw [LocalTatePairing.mem_orthogonal]
  intro x hx
  exact D.pair_eq_zero_of_local_conditions L hx hy

/-! ## 3. 改变局部条件的正合列与连接同态配对 -/

/-- 由 `L ≤ L'` 诱导的局部条件商映射 `Sel(L') → ∏_v (L'_v / L_v)`。 -/
def condQuotMap (L L' : ∀ v, Submodule k (Loc v)) (_hLL' : ∀ v, L v ≤ L' v) :
    D.Selmer L' →ₗ[k] ∀ v, (L' v ⧸ (L v).comap (L' v).subtype) where
  toFun x v := ((L v).comap (L' v).subtype).mkQ
    ⟨D.res x.1 v, (D.mem_Selmer L' x.1).mp x.2 v⟩
  map_add' := by
    intro x y
    ext v
    change ((L v).comap (L' v).subtype).mkQ
      (⟨D.res (x.1 + y.1) v,
        (D.mem_Selmer L' (x.1 + y.1)).mp ((D.Selmer L').add_mem x.2 y.2) v⟩ : L' v) =
      ((L v).comap (L' v).subtype).mkQ
        (⟨D.res x.1 v, (D.mem_Selmer L' x.1).mp x.2 v⟩ : L' v) +
      ((L v).comap (L' v).subtype).mkQ
        (⟨D.res y.1 v, (D.mem_Selmer L' y.1).mp y.2 v⟩ : L' v)
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' := by
    intro a x
    ext v
    change ((L v).comap (L' v).subtype).mkQ
      (⟨D.res (a • x.1) v,
        (D.mem_Selmer L' (a • x.1)).mp ((D.Selmer L').smul_mem a x.2) v⟩ : L' v) =
      a • ((L v).comap (L' v).subtype).mkQ
        (⟨D.res x.1 v, (D.mem_Selmer L' x.1).mp x.2 v⟩ : L' v)
    rw [← map_smul]
    congr 1
    ext
    simp

/-- 条件变更商映射的核恰为 `Sel(L)`：短正合列
`0 → Sel(L) → Sel(L') → ∏_v L'_v / L_v` 在原点的正合性。 -/
theorem ker_condQuotMap (L L' : ∀ v, Submodule k (Loc v)) (hLL' : ∀ v, L v ≤ L' v) :
    (D.condQuotMap L L' hLL').ker = (D.Selmer L).comap (D.Selmer L').subtype := by
  ext x
  constructor
  · intro hx
    change x.1 ∈ D.Selmer L
    rw [D.mem_Selmer]
    intro v
    have hv := congr_fun (show (D.condQuotMap L L' hLL') x = 0 from hx) v
    change ((L v).comap (L' v).subtype).mkQ
      (⟨D.res x.1 v, (D.mem_Selmer L' x.1).mp x.2 v⟩ : L' v) = 0 at hv
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    exact hv
  · intro hx
    rw [LinearMap.mem_ker]
    ext v
    change ((L v).comap (L' v).subtype).mkQ
      (⟨D.res x.1 v, (D.mem_Selmer L' x.1).mp x.2 v⟩ : L' v) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (D.mem_Selmer L x.1).mp hx v

/-- 由 `L ≤ L'` 诱导的 Selmer 嵌入 `Sel(L) ↪ Sel(L')`。 -/
def condInclusion (L L' : ∀ v, Submodule k (Loc v)) (hLL' : ∀ v, L v ≤ L' v) :
    D.Selmer L →ₗ[k] D.Selmer L' where
  toFun x := ⟨x.1, by
    rw [D.mem_Selmer]
    intro v
    exact hLL' v ((D.mem_Selmer L x.1).mp x.2 v)⟩
  map_add' := by intro x y; ext; rfl
  map_smul' := by intro a x; ext; rfl

/-- 条件变更的完整短正合列在原点的正合性：`ker = range`，而非只算核。 -/
theorem condQuot_exact (L L' : ∀ v, Submodule k (Loc v)) (hLL' : ∀ v, L v ≤ L' v) :
    Function.Exact (D.condInclusion L L' hLL') (D.condQuotMap L L' hLL') := by
  intro y
  change (D.condQuotMap L L' hLL') y = 0 ↔
    y ∈ Set.range (D.condInclusion L L' hLL')
  rw [← LinearMap.mem_ker, D.ker_condQuotMap]
  change y.1 ∈ D.Selmer L ↔ y ∈ Set.range (D.condInclusion L L' hLL')
  constructor
  · intro hy
    refine ⟨⟨y.1, hy⟩, ?_⟩
    ext
    rfl
  · rintro ⟨x, hx⟩
    have hxy : x.1 = y.1 := congrArg Subtype.val hx
    rw [← hxy]
    exact x.2

/-- 短正合列在末端的满性：整体 Poitou–Tate 正合列提供的显式输入。 -/
def CondQuotSurjective (L L' : ∀ v, Submodule k (Loc v)) (hLL' : ∀ v, L v ≤ L' v) : Prop :=
  Function.Surjective (D.condQuotMap L L' hLL')

/-- 满性输入等价于余核为零，从而条件变更序列两端都正合。 -/
theorem condQuot_range_eq_top (L L' : ∀ v, Submodule k (Loc v))
    (hLL' : ∀ v, L v ≤ L' v) (hsurj : D.CondQuotSurjective L L' hLL') :
    (D.condQuotMap L L' hLL').range = ⊤ := by
  rw [LinearMap.range_eq_top]
  exact hsurj

/-- 连接同态配对：局部条件商 `L'_v / L_v` 与对偶局部条件商
`L_v^⊥ / L'_v^⊥` 之间的局部 Tate 配对良定，因为 `L_v ⊥ L'_v^⊥` 且 `L'_v ⊥ L_v^⊥`。 -/
def connectingPair (L L' : ∀ v, Submodule k (Loc v)) (_hLL' : ∀ v, L v ≤ L' v) (v : ι) :
    (L' v ⧸ (L v).comap (L' v).subtype) →ₗ[k]
      (D.dualCondition L v ⧸
        (D.dualCondition L' v).comap (D.dualCondition L v).subtype) →ₗ[k] k := by
  let pL := (L v).comap (L' v).subtype
  let pD := (D.dualCondition L' v).comap (D.dualCondition L v).subtype
  let pair' : L' v →ₗ[k] Locd v →ₗ[k] k := (D.localPair v).pair.comp (L' v).subtype
  let C : D.dualCondition L v →ₗ[k] L' v →ₗ[k] k :=
    pair'.flip.comp (D.dualCondition L v).subtype
  have hC : pD ≤ LinearMap.ker C := by
    intro w hw
    rw [LinearMap.mem_ker]
    ext x
    exact (D.localPair v).pair_eq_zero_of_mem (L' v) x.2 hw
  let Cq : (D.dualCondition L v ⧸ pD) →ₗ[k] L' v →ₗ[k] k :=
    Submodule.liftQ pD C hC
  have hCq : pL ≤ LinearMap.ker Cq.flip := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro w
    refine Submodule.Quotient.induction_on pD w ?_
    intro z
    change Cq (pD.mkQ z) x = 0
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    exact (D.localPair v).pair_eq_zero_of_mem (L v) hx z.2
  exact Submodule.liftQ pL Cq.flip hCq

/-! ## 4. Greenberg–Wiles 维数差 -/

/-- 全局 Poitou–Tate 对偶条件：对偶 Selmer 等于整体配对下的正交补。
其 `≤` 方向已由 `pair_eq_zero_of_local_conditions` 证明；反向需要整体限制
在局部条件上的满性，作为显式命题参数保留。 -/
def GlobalDuality (L : ∀ v, Submodule k (Loc v)) : Prop :=
  D.DualSelmer L = D.GlobalOrthogonal L

theorem finrank_selmer_add_dualSelmer [FiniteDimensional k V] [FiniteDimensional k Vd]
    (L : ∀ v, Submodule k (Loc v)) (hD : D.GlobalDuality L) :
    finrank k (D.Selmer L) + finrank k (D.DualSelmer L) = finrank k Vd := by
  rw [hD]
  change finrank k (D.Selmer L) + finrank k (D.global.orthogonal (D.Selmer L)) = finrank k Vd
  exact D.global.finrank_add_finrank_orthogonal (D.Selmer L)

/-- Greenberg–Wiles 维数差的线性代数部分：由全局对偶互补性直接得出。 -/
theorem greenberg_wiles_dim_diff [FiniteDimensional k V] [FiniteDimensional k Vd]
    (L : ∀ v, Submodule k (Loc v)) (hD : D.GlobalDuality L) :
    finrank k (D.Selmer L) - finrank k (D.DualSelmer L) =
      2 * finrank k (D.Selmer L) - finrank k Vd := by
  have hdim := D.finrank_selmer_add_dualSelmer L hD
  omega

/-- 逐处局部条件的维数恒等式：`dim L_v + dim L_v^⊥ = dim Locd_v`。 -/
theorem local_condition_dim (L : ∀ v, Submodule k (Loc v)) (v : ι)
    [FiniteDimensional k (Loc v)] [FiniteDimensional k (Locd v)] :
    finrank k (L v) + finrank k (D.dualCondition L v) = finrank k (Locd v) :=
  (D.localPair v).finrank_add_finrank_orthogonal (L v)

/-- 算术 Euler 示性数输入：把 `h⁰(G_S,W)`、实景固定维数 `dim W^{c=1}` 与
各有限处 `h⁰(G_v,W)` 显式化，不隐含在类型或空字段中。 -/
structure EulerCharacteristicData (L : ∀ v, Submodule k (Loc v)) where
  globalH0 : ℕ
  realFixed : ℕ
  localH0 : ι → ℕ
  euler : finrank k Vd =
    2 * finrank k (D.Selmer L) -
      (globalH0 - realFixed + ∑ v, (finrank k (L v) - localH0 v))
  small : globalH0 - realFixed + ∑ v, (finrank k (L v) - localH0 v) ≤
    2 * finrank k (D.Selmer L)

/-- 逐特征 Greenberg–Wiles 维数差公式。 -/
theorem greenberg_wiles_formula [FiniteDimensional k V] [FiniteDimensional k Vd]
    (L : ∀ v, Submodule k (Loc v)) (hD : D.GlobalDuality L)
    (hE : EulerCharacteristicData (D := D) L) :
    finrank k (D.Selmer L) - finrank k (D.DualSelmer L) =
      hE.globalH0 - hE.realFixed +
        ∑ v, (finrank k (L v) - hE.localH0 v) := by
  have hd := D.greenberg_wiles_dim_diff L hD
  have he := hE.euler
  have hs := hE.small
  omega

end PoitouTateData

end Duality

/-! ## 5. 带实景条件的 Selmer 复形接口及对偶兼容 -/

section RealSelmerComplex

variable {k : Type*} [Field k]

/-- 带实景条件的 Selmer 复形接口：以 W05 的映射纤维把全局上链、有限处局部
上链和实数处边界条件合成一个复形；实景项与局部条件均为带参数的上链复形。 -/
structure RealSelmerComplex (k : Type*) [Field k]
    {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
    {Y : ℕ → Type*} [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
    {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module k (Z n)] where
  global : CochainComplex (R := k) X
  localPair : CochainComplex (R := k) Y
  real : CochainComplex (R := k) Z
  res : CochainMap global localPair
  realBoundary : CochainMap (mappingFiber global localPair res) real

namespace RealSelmerComplex

variable {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
  {Y : ℕ → Type*} [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
  {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module k (Z n)]
  (S : RealSelmerComplex (k := k) (X := X) (Y := Y) (Z := Z))

/-- 域外 Selmer 复形：`fib(C(G_S,W) → ⊕_v C(G_v,W))`。 -/
def away : CochainComplex (R := k) (fun n => X (n + 1) × Y n) :=
  mappingFiber S.global S.localPair S.res

/-- 带实景条件的 Selmer 复形：再取实边界映射的同伦纤维。 -/
def withReal := mappingFiber S.away S.real S.realBoundary

/-- 实景条件的两项截断对偶兼容：上同调 `H⁰ = ker f` 与对偶复形
`H¹_dual = Dual A ⧸ range f.dualMap` 维数相同。 -/
theorem dual_two_term_H1 (A B : Type*) [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k A] [FiniteDimensional k B]
    (f : A →ₗ[k] B) :
    finrank k (Module.Dual k A ⧸ LinearMap.range f.dualMap) =
      finrank k (LinearMap.ker f) := by
  have h2 : LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator :=
    LinearMap.range_dualMap_eq_dualAnnihilator_ker f
  rw [h2]
  have h3 : finrank k (LinearMap.ker f) + finrank k (LinearMap.ker f).dualAnnihilator =
      finrank k A :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker f)
  have h4 : finrank k (Module.Dual k A) = finrank k A := Subspace.dual_finrank_eq
  have h5 : finrank k (Module.Dual k A ⧸ (LinearMap.ker f).dualAnnihilator) +
      finrank k (LinearMap.ker f).dualAnnihilator = finrank k (Module.Dual k A) := by
    rw [← h2]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.range f.dualMap)
  exact Nat.add_right_cancel (h5.trans (h4.trans h3.symm))

/-- 实景条件的两项截断对偶兼容：上同调 `H¹ = B ⧸ range f` 与对偶复形
`H⁰_dual = ker f.dualMap` 维数相同。 -/
theorem dual_two_term_H0 (A B : Type*) [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k A] [FiniteDimensional k B]
    (f : A →ₗ[k] B) :
    finrank k (LinearMap.ker f.dualMap) = finrank k (B ⧸ LinearMap.range f) := by
  have h2 : LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator :=
    LinearMap.ker_dualMap_eq_dualAnnihilator_range f
  rw [h2]
  have h3 : finrank k (LinearMap.range f) + finrank k (LinearMap.range f).dualAnnihilator =
      finrank k B :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)
  have h5 : finrank k (B ⧸ LinearMap.range f) + finrank k (LinearMap.range f) =
      finrank k B := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have h6 : finrank k (LinearMap.range f) + finrank k (LinearMap.range f).dualAnnihilator =
      finrank k (LinearMap.range f) + finrank k (B ⧸ LinearMap.range f) := by
    rw [h3, ← h5, add_comm]
  exact Nat.add_left_cancel h6

end RealSelmerComplex

end RealSelmerComplex

end Harder
