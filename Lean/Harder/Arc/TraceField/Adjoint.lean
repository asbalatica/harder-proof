import Harder.Arc.TraceField.Euler
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Lie.Killing

/-!
# Z08 · 伴随迹域、Pink 开像模型与对数导数余循环

设 `L` 为域，`W` 为有限维 `L`-向量空间（在 Pink 模型中为有限维 `L`-李代数），`Γ` 为群，
`Ad : Γ →* (W ≃ₗ[L] W)` 为伴随表示。

* `adjointTraceField`：由 `k₀` 与全部伴随迹 `tr (Ad g)` 生成的子域（最小性见
  `adjointTraceField_minimal`）。
* `PinkOpenImage`：Pink 开像模型的代数内容——伴随表示由李代数自同构给出、伴随模绝对单、
  Killing 型非退化、伴随算子的 `L`-张成为整个 `End(W)`；由此得到 `ad` 与共轭作用的等变性
  及 `ad` 的单射性。
* `endDeriv`：由基逐项作用得到的 `End(W)` 上的导子；`logDeriv g := D(Ad g) · Ad(g)⁻¹`
  是对数导数余循环（`logDeriv_cocycle`），且 `D (tr Ad g) = tr (logDeriv g · Ad g)`
  （`logDeriv_trace`）。
* 非零检测：若 `logDeriv` 落在 `ad W` 中且相应的余循环是上边界，则全部伴随迹被 `D` 消灭
  （`coboundary_implies_trace_killed`）；逆否命题给出余循环类非零的判据
  （`not_coboundary_of_trace`）。
-/

open scoped BigOperators

namespace Harder

/-! ### 矩阵上的导子 -/

section MatrixDeriv

variable {L R : Type*} [Field L] [CommRing R] [Algebra R L] {m n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
lemma Matrix.map_deriv_smul (D : Derivation R L L) (c : L) (M : Matrix m n L) :
    (c • M).map D = D c • M + c • M.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Derivation.leibniz]
  ring

omit [DecidableEq n] in
lemma Matrix.map_deriv_mul (D : Derivation R L L) (M N : Matrix n n L) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, smul_eq_mul,
    Derivation.leibniz, Finset.sum_add_distrib, mul_comm, add_comm]

omit [Fintype n] in
lemma Matrix.map_deriv_one (D : Derivation R L L) : ((1 : Matrix n n L).map D) = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split <;> simp

omit [DecidableEq n] in
lemma Matrix.map_deriv_trace (D : Derivation R L L) (M : Matrix n n L) :
    (M.map D).trace = D M.trace := by
  show (∑ i, D (M i i)) = D (∑ i, M i i)
  rw [map_sum]

end MatrixDeriv

/-! ### 伴随迹域、共轭作用与对数导数余循环 -/

section Linear

variable {L : Type*} [Field L] {E : Type*} [AddCommGroup E] [Module L E] {Γ : Type*}

/-- 伴随迹域：由 `k₀` 与全部伴随迹 `tr (Ad g)` 生成的子域。 -/
def adjointTraceField (k₀ : Subfield L) (Ad : Γ → (E →ₗ[L] E)) : Subfield L :=
  Subfield.closure (k₀ ∪ Set.range (fun g => LinearMap.trace L E (Ad g)))

lemma adjointTrace_mem (k₀ : Subfield L) (Ad : Γ → (E →ₗ[L] E)) (g : Γ) :
    LinearMap.trace L E (Ad g) ∈ adjointTraceField k₀ Ad :=
  Subfield.subset_closure (Set.mem_union_right _ ⟨g, rfl⟩)

lemma adjointTraceField_minimal (k₀ : Subfield L) (Ad : Γ → (E →ₗ[L] E)) (F : Subfield L)
    (hk : k₀ ≤ F) (htr : ∀ g, LinearMap.trace L E (Ad g) ∈ F) : adjointTraceField k₀ Ad ≤ F :=
  Subfield.closure_le.2 (Set.union_subset hk (Set.range_subset_iff.2 htr))

variable {W : Type*} [AddCommGroup W] [Module L W] [FiniteDimensional L W] [Group Γ]

omit [FiniteDimensional L W] in
lemma coe_toLinearMap_symm_apply (e : W ≃ₗ[L] W) (y : W) :
    (e : W →ₗ[L] W) ((e.symm : W →ₗ[L] W) y) = y := by
  show (e : W →ₗ[L] W) (e.symm y) = y
  exact LinearEquiv.apply_symm_apply e y

omit [FiniteDimensional L W] in
lemma symm_mul_self (A : W ≃ₗ[L] W) :
    ((A.symm : W →ₗ[L] W) * (A : W →ₗ[L] W) = 1 ∧ (A : W →ₗ[L] W) * (A.symm : W →ₗ[L] W) = 1) := by
  constructor <;> ext x <;> simp

/-- 伴随算子上的共轭作用 `X ↦ Ad(g) X Ad(g)⁻¹`。 -/
def conjAd (Ad : Γ →* (W ≃ₗ[L] W)) (g : Γ) : (W →ₗ[L] W) →ₗ[L] (W →ₗ[L] W) where
  toFun X := (Ad g : W →ₗ[L] W) * X * ((Ad g).symm : W →ₗ[L] W)
  map_add' X Y := by
    rw [mul_add, add_mul]
  map_smul' c X := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, smul_mul_assoc]

omit [FiniteDimensional L W] in
lemma conjAd_apply (Ad : Γ →* (W ≃ₗ[L] W)) (g : Γ) (X : W →ₗ[L] W) :
    conjAd Ad g X = (Ad g : W →ₗ[L] W) * X * ((Ad g).symm : W →ₗ[L] W) := rfl

omit [FiniteDimensional L W] in
lemma conjAd_one (Ad : Γ →* (W ≃ₗ[L] W)) (X : W →ₗ[L] W) : conjAd Ad 1 X = X := by
  rw [conjAd_apply, map_one]
  have h1 : ((1 : W ≃ₗ[L] W).symm : W →ₗ[L] W) = 1 := by
    ext y
    rfl
  rw [h1]
  simp [Module.End.mul_eq_comp]

omit [FiniteDimensional L W] in
lemma conjAd_comp (Ad : Γ →* (W ≃ₗ[L] W)) (g h : Γ) (X : W →ₗ[L] W) :
    conjAd Ad g (conjAd Ad h X) = conjAd Ad (g * h) X := by
  rw [conjAd_apply, conjAd_apply, conjAd_apply, map_mul, LinearEquiv.coe_toLinearMap_mul]
  have hs : (((Ad g) * (Ad h)).symm : W →ₗ[L] W) =
      ((Ad h).symm : W →ₗ[L] W) * ((Ad g).symm : W →ₗ[L] W) := by
    have h : ((Ad g) * (Ad h)).symm = ((Ad h).symm * (Ad g).symm : W ≃ₗ[L] W) := by
      rw [LinearEquiv.mul_eq_trans, LinearEquiv.mul_eq_trans, LinearEquiv.trans_symm]
    rw [h, LinearEquiv.coe_toLinearMap_mul]
  rw [hs]
  ext y
  simp only [Module.End.mul_apply]
section EndDeriv


variable {R : Type*} [CommRing R] [Algebra R L]

/-- 由基 `e` 逐项作用得到的 `End(W)` 上的导子 `T ↦ (D T_ij)`。 -/
noncomputable def endDeriv (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W) :
    (W →ₗ[L] W) → (W →ₗ[L] W) :=
  fun T => Matrix.toLin e e ((LinearMap.toMatrix e e T).map D)

omit [FiniteDimensional L W] in
lemma endDeriv_apply (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (T : W →ₗ[L] W) :
    endDeriv D e T = Matrix.toLin e e ((LinearMap.toMatrix e e T).map D) := rfl

omit [FiniteDimensional L W] in
lemma endDeriv_add (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (T S : W →ₗ[L] W) : endDeriv D e (T + S) = endDeriv D e T + endDeriv D e S := by
  rw [endDeriv_apply, endDeriv_apply, endDeriv_apply, map_add,
    Matrix.map_add (D : L → L) (fun a b => D.map_add a b), map_add]

omit [FiniteDimensional L W] in
lemma endDeriv_smul (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (c : L) (T : W →ₗ[L] W) :
    endDeriv D e (c • T) = D c • T + c • endDeriv D e T := by
  rw [endDeriv_apply, endDeriv_apply, map_smul, Matrix.map_deriv_smul, map_add, map_smul,
    map_smul, Matrix.toLin_toMatrix]

omit [FiniteDimensional L W] in
lemma endDeriv_one (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W) :
    endDeriv D e 1 = 0 := by
  rw [endDeriv_apply, LinearMap.toMatrix_one, Matrix.map_deriv_one, map_zero]

omit [FiniteDimensional L W] in
lemma endDeriv_mul (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (T S : W →ₗ[L] W) :
    endDeriv D e (T * S) = endDeriv D e T * S + T * endDeriv D e S := by
  rw [endDeriv_apply, endDeriv_apply, endDeriv_apply, LinearMap.toMatrix_mul,
    Matrix.map_deriv_mul, map_add, Matrix.toLin_mul e e e, Matrix.toLin_mul e e e, Matrix.toLin_toMatrix,
    Matrix.toLin_toMatrix, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp]

omit [FiniteDimensional L W] in
lemma endDeriv_trace (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (T : W →ₗ[L] W) :
    LinearMap.trace L W (endDeriv D e T) = D (LinearMap.trace L W T) := by
  rw [endDeriv_apply, Matrix.trace_toLin_eq, Matrix.map_deriv_trace,
    LinearMap.trace_eq_matrix_trace L e]

omit [FiniteDimensional L W] in
lemma endDeriv_inv (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (A : W ≃ₗ[L] W) :
    endDeriv D e ((A.symm : W →ₗ[L] W)) =
      -((A.symm : W →ₗ[L] W) * endDeriv D e (A : W →ₗ[L] W) * (A.symm : W →ₗ[L] W)) := by
  obtain ⟨h1, h2⟩ := symm_mul_self A
  have h' := (endDeriv_mul D e (A : W →ₗ[L] W) (A.symm : W →ₗ[L] W)).symm
  rw [h2, endDeriv_one, add_eq_zero_iff_eq_neg'] at h'
  calc endDeriv D e ((A.symm : W →ₗ[L] W))
      = (A.symm : W →ₗ[L] W) * ((A : W →ₗ[L] W) * endDeriv D e ((A.symm : W →ₗ[L] W))) := by
        rw [← mul_assoc, h1, one_mul]
    _ = (A.symm : W →ₗ[L] W) * (-(endDeriv D e ((A : W →ₗ[L] W)) * (A.symm : W →ₗ[L] W))) := by
        rw [h']
    _ = -((A.symm : W →ₗ[L] W) * endDeriv D e ((A : W →ₗ[L] W)) * (A.symm : W →ₗ[L] W)) := by
        rw [show ((A.symm : W →ₗ[L] W) * endDeriv D e ((A : W →ₗ[L] W)) * (A.symm : W →ₗ[L] W))
              = (A.symm : W →ₗ[L] W) * (endDeriv D e ((A : W →ₗ[L] W)) * (A.symm : W →ₗ[L] W)) from
            mul_assoc _ _ _]
        exact (mul_neg ((A.symm : W →ₗ[L] W)) (endDeriv D e ((A : W →ₗ[L] W)) * (A.symm : W →ₗ[L] W)))

/-- 对数导数余循环 `logDeriv g := D(Ad g) · Ad(g)⁻¹`。 -/
noncomputable def logDeriv (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (Ad : Γ →* (W ≃ₗ[L] W)) (g : Γ) : W →ₗ[L] W :=
  endDeriv D e (Ad g) * ((Ad g).symm : W →ₗ[L] W)

omit [FiniteDimensional L W] in
lemma logDeriv_cocycle (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (Ad : Γ →* (W ≃ₗ[L] W)) (g h : Γ) :
    logDeriv D e Ad (g * h) =
      (Ad g : W →ₗ[L] W) * logDeriv D e Ad h * ((Ad g).symm : W →ₗ[L] W) + logDeriv D e Ad g := by
  have h1 : endDeriv D e ((Ad (g * h)) : W →ₗ[L] W) =
      endDeriv D e (Ad g) * (Ad h : W →ₗ[L] W) + (Ad g : W →ₗ[L] W) * endDeriv D e (Ad h) := by
    rw [map_mul, LinearEquiv.coe_toLinearMap_mul]
    exact endDeriv_mul D e _ _
  have h2 : ((Ad (g * h)).symm : W →ₗ[L] W) =
      ((Ad h).symm : W →ₗ[L] W) * ((Ad g).symm : W →ₗ[L] W) := by
    have h : (Ad (g * h)).symm = ((Ad h).symm * (Ad g).symm : W ≃ₗ[L] W) := by
      rw [map_mul, LinearEquiv.mul_eq_trans, LinearEquiv.mul_eq_trans, LinearEquiv.trans_symm]
    rw [h, LinearEquiv.coe_toLinearMap_mul]
  rw [logDeriv, logDeriv, logDeriv, h1, h2]
  ext x
  simp only [Module.End.mul_apply, LinearMap.add_apply, coe_toLinearMap_symm_apply, add_comm]

omit [FiniteDimensional L W] in
lemma logDeriv_trace (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (Ad : Γ →* (W ≃ₗ[L] W)) (g : Γ) :
    D (LinearMap.trace L W (Ad g)) =
      LinearMap.trace L W (logDeriv D e Ad g * (Ad g : W →ₗ[L] W)) := by
  rw [logDeriv, ← endDeriv_trace, mul_assoc, (symm_mul_self (Ad g)).1, mul_one]

end EndDeriv

end Linear

/-! ### Pink 开像模型与非零检测 -/

section Lie

variable {L : Type*} [Field L] {k₀ : Subfield L} {W : Type*} [LieRing W] [LieAlgebra L W]
  [FiniteDimensional L W] {Γ : Type*} [Group Γ]

/-- Pink 开像模型的代数内容：伴随表示由李代数自同构给出、伴随模绝对单（无真不变子模）、
Killing 型非退化，且伴随算子的 `L`-张成是整个 `End(W)`（由绝对不可约性与 Burnside 定理）。 -/
structure PinkOpenImage (k₀ : Subfield L) {Γ : Type*} [Group Γ] (Ad : Γ →* (W ≃ₗ[L] W)) : Prop
    where
  /-- `Ad g` 是李代数自同构。 -/
  lie : ∀ (g : Γ) (x y : W), Ad g ⁅x, y⁆ = ⁅Ad g x, Ad g y⁆
  /-- 伴随模绝对单：既对李括号又对群作用稳定的子模只有平凡者。 -/
  absSimple : ∀ U : Submodule L W, (∀ x y : W, y ∈ U → ⁅x, y⁆ ∈ U) →
    (∀ g y, y ∈ U → Ad g y ∈ U) → U = ⊥ ∨ U = ⊤
  /-- Killing 型非退化。 -/
  isKilling : LieAlgebra.IsKilling L W
  /-- 伴随算子的 `L`-张成是整个 `End(W)`。 -/
  spanAd_top : Submodule.span L (Set.range (fun g : Γ => (Ad g : W →ₗ[L] W))) = ⊤

variable {Ad : Γ →* (W ≃ₗ[L] W)}

omit [FiniteDimensional L W] in
/-- `ad` 与共轭作用的等变性：`Ad(g) ad(x) Ad(g)⁻¹ = ad(Ad(g) x)`。 -/
lemma ad_equivariance (hP : PinkOpenImage k₀ Ad) (g : Γ) (x : W) :
    (Ad g : W →ₗ[L] W) * LieAlgebra.ad L W x * ((Ad g).symm : W →ₗ[L] W)
      = LieAlgebra.ad L W ((Ad g : W →ₗ[L] W) x) := by
  ext y
  simp only [Module.End.mul_apply]
  have h := hP.lie g x ((Ad g).symm y)
  rw [LinearEquiv.apply_symm_apply] at h
  calc (Ad g : W →ₗ[L] W) (LieAlgebra.ad L W x ((Ad g).symm y))
      = (Ad g : W →ₗ[L] W) ⁅x, (Ad g).symm y⁆ := rfl
    _ = ⁅Ad g x, y⁆ := h
    _ = LieAlgebra.ad L W ((Ad g : W →ₗ[L] W) x) y := rfl

omit [FiniteDimensional L W] in
lemma conjAd_ad (hP : PinkOpenImage k₀ Ad) (g : Γ) (x : W) :
    conjAd Ad g (LieAlgebra.ad L W x) = LieAlgebra.ad L W ((Ad g : W →ₗ[L] W) x) :=
  ad_equivariance hP g x

omit [FiniteDimensional L W] in
/-- `ad` 单射（由 Killing 型非退化）。 -/
lemma ad_injective (hP : PinkOpenImage k₀ Ad) : Function.Injective (LieAlgebra.ad L W) := by
  intro x y hxy
  have h0 : ∀ z : W, killingForm L W (x - y) z = 0 := by
    intro z
    rw [killingForm_apply_apply, map_sub, hxy, sub_self, LinearMap.zero_comp]
    simp
  have h1 := (@LieAlgebra.IsKilling.killingForm_nondegenerate L W _ _ _ hP.isKilling).1 (x - y) h0
  exact sub_eq_zero.mp h1

omit [FiniteDimensional L W] in
lemma ad_injective_linearMap (hP : PinkOpenImage k₀ Ad) :
    Function.Injective (LieAlgebra.ad L W : W →ₗ[L] (W →ₗ[L] W)) := ad_injective hP


variable {R : Type*} [CommRing R] [Algebra R L]

omit [FiniteDimensional L W] in
/-- 若对数导数余循环落在 `ad W` 中且是上边界，则全部伴随迹被 `D` 消灭。 -/
theorem coboundary_implies_trace_killed (hP : PinkOpenImage k₀ Ad)
    (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (c : Γ → W) (hc : ∀ g, logDeriv D e Ad g = LieAlgebra.ad L W (c g))
    (Y : W) (hY : ∀ g, c g = (Ad g : W →ₗ[L] W) Y - Y) (g : Γ) :
    D (LinearMap.trace L W (Ad g)) = 0 := by
  rw [logDeriv_trace, hc g, hY g, map_sub, sub_mul, map_sub]
  have hconj : LieAlgebra.ad L W ((Ad g : W →ₗ[L] W) Y) * (Ad g : W →ₗ[L] W) =
      (Ad g : W →ₗ[L] W) * LieAlgebra.ad L W Y := by
    rw [← ad_equivariance hP g Y]
    calc (Ad g : W →ₗ[L] W) * LieAlgebra.ad L W Y * ((Ad g).symm : W →ₗ[L] W)
        * (Ad g : W →ₗ[L] W)
        = (Ad g : W →ₗ[L] W) * LieAlgebra.ad L W Y
        * (((Ad g).symm : W →ₗ[L] W) * (Ad g : W →ₗ[L] W)) := by rw [mul_assoc]
      _ = (Ad g : W →ₗ[L] W) * LieAlgebra.ad L W Y := by
          rw [(symm_mul_self (Ad g)).1, mul_one]
  rw [hconj, LinearMap.trace_mul_comm, sub_self]

omit [FiniteDimensional L W] in
/-- 逆否：若某条伴随迹不被 `D` 消灭，则余循环 `c` 不是上边界。 -/
theorem not_coboundary_of_trace (hP : PinkOpenImage k₀ Ad)
    (D : Derivation R L L) (e : Module.Basis (Fin (Module.finrank L W)) L W)
    (c : Γ → W) (hc : ∀ g, logDeriv D e Ad g = LieAlgebra.ad L W (c g))
    (g₀ : Γ) (hg : D (LinearMap.trace L W (Ad g₀)) ≠ 0) :
    ¬ ∃ Y : W, ∀ g, c g = (Ad g : W →ₗ[L] W) Y - Y := by
  rintro ⟨Y, hY⟩
  exact hg (coboundary_implies_trace_killed hP D e c hc Y hY g₀)

end Lie

end Harder
