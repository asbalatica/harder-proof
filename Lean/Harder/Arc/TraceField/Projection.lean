import Harder.Arc.TraceField.Adjoint
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection

/-!
# Z08 · 迹配对、到 `ad W` 的正交投影与投影余循环

设 `W` 为有限维 `L`-李代数，`Ad : Γ →* (W ≃ₗ[L] W)` 满足 Pink 开像模型 `PinkOpenImage`。

* `traceForm`：`End(W)` 上的迹配对 `(T, S) ↦ tr (T S)`，对称，且在共轭作用下不变
  （`traceForm_conjAd`）。
* `traceForm_restrict_nondegenerate`：迹配对限制在 `ad W` 上非退化（由 Killing 型非退化）。
* `projAd`：沿迹配对正交补投影到 `ad W` 再通过 `ad` 等同于 `W`；它在 `ad W` 上是恒等
  （`projAd_ad`），与共轭作用等变（`projAd_equivariant`）。
* `projLogDeriv g := projAd (logDeriv g)` 是 `W`-值的余循环（`projLogDeriv_cocycle`）；
  在分裂情形 `logDeriv ∈ ad W` 下它恰为 `logDeriv` 的 `ad`-原像（`projLogDeriv_of_mem`）。
-/

open scoped BigOperators

namespace Harder

/-! ### 迹配对 -/

section TraceForm

variable {L : Type*} [Field L] {W : Type*} [AddCommGroup W] [Module L W] {Γ : Type*} [Group Γ]

/-- `End(W)` 上的迹配对 `(T, S) ↦ tr (T S)`。 -/
noncomputable def traceForm (L : Type*) [Field L] (W : Type*) [AddCommGroup W] [Module L W] :
    LinearMap.BilinForm L (W →ₗ[L] W) where
  toFun T :=
    { toFun := fun S => LinearMap.trace L W (T * S)
      map_add' := fun S₁ S₂ => by
        show LinearMap.trace L W (T * (S₁ + S₂)) = _
        rw [mul_add, map_add]
      map_smul' := fun c S => by
        show LinearMap.trace L W (T * (c • S)) = c • LinearMap.trace L W (T * S)
        rw [smul_eq_mul, Algebra.mul_smul_comm, map_smul, smul_eq_mul] }
  map_add' := fun T₁ T₂ => by
    refine LinearMap.ext fun S => ?_
    show LinearMap.trace L W ((T₁ + T₂) * S)
      = LinearMap.trace L W (T₁ * S) + LinearMap.trace L W (T₂ * S)
    rw [add_mul, map_add]
  map_smul' := fun c T => by
    refine LinearMap.ext fun S => ?_
    show LinearMap.trace L W ((c • T) * S) = c • LinearMap.trace L W (T * S)
    rw [smul_eq_mul, smul_mul_assoc, map_smul, smul_eq_mul]

lemma traceForm_apply (L : Type*) [Field L] (W : Type*) [AddCommGroup W] [Module L W]
    (T S : W →ₗ[L] W) : traceForm L W T S = LinearMap.trace L W (T * S) := rfl

lemma traceForm_isSymm (L : Type*) [Field L] (W : Type*) [AddCommGroup W] [Module L W] :
    (traceForm L W).IsSymm := LinearMap.BilinForm.isSymm_def.2 fun T S => by
  rw [traceForm_apply, traceForm_apply, LinearMap.trace_mul_comm]

lemma traceForm_isRefl (L : Type*) [Field L] (W : Type*) [AddCommGroup W] [Module L W] :
    (traceForm L W).IsRefl := (traceForm_isSymm L W).isRefl

/-- 迹配对在共轭作用下不变。 -/
lemma traceForm_conjAd (Ad : Γ →* (W ≃ₗ[L] W)) (g : Γ) (X Y : W →ₗ[L] W) :
    traceForm L W (conjAd Ad g X) (conjAd Ad g Y) = traceForm L W X Y := by
  rw [traceForm_apply, traceForm_apply, conjAd_apply, conjAd_apply]
  have hA : ((Ad g).symm : W →ₗ[L] W) * (Ad g : W →ₗ[L] W) = 1 := (symm_mul_self (Ad g)).1
  have h2 : ((Ad g).symm : W →ₗ[L] W) * ((Ad g : W →ₗ[L] W) * Y * ((Ad g).symm : W →ₗ[L] W))
      = Y * ((Ad g).symm : W →ₗ[L] W) := by
    calc ((Ad g).symm : W →ₗ[L] W) * ((Ad g : W →ₗ[L] W) * Y * ((Ad g).symm : W →ₗ[L] W))
        = (((Ad g).symm : W →ₗ[L] W) * ((Ad g : W →ₗ[L] W) * Y))
            * ((Ad g).symm : W →ₗ[L] W) := (mul_assoc _ _ _).symm
      _ = ((((Ad g).symm : W →ₗ[L] W) * (Ad g : W →ₗ[L] W)) * Y)
            * ((Ad g).symm : W →ₗ[L] W) := by rw [← mul_assoc]
      _ = (1 * Y) * ((Ad g).symm : W →ₗ[L] W) := by rw [hA]
      _ = Y * ((Ad g).symm : W →ₗ[L] W) := by rw [one_mul]
  have h3 : ((Ad g : W →ₗ[L] W) * X * ((Ad g).symm : W →ₗ[L] W))
        * ((Ad g : W →ₗ[L] W) * Y * ((Ad g).symm : W →ₗ[L] W))
      = ((Ad g : W →ₗ[L] W) * (X * Y)) * ((Ad g).symm : W →ₗ[L] W) := by
    calc ((Ad g : W →ₗ[L] W) * X * ((Ad g).symm : W →ₗ[L] W))
          * ((Ad g : W →ₗ[L] W) * Y * ((Ad g).symm : W →ₗ[L] W))
        = (Ad g : W →ₗ[L] W) * X
          * (((Ad g).symm : W →ₗ[L] W)
            * ((Ad g : W →ₗ[L] W) * Y * ((Ad g).symm : W →ₗ[L] W))) := by rw [mul_assoc]
      _ = (Ad g : W →ₗ[L] W) * X * (Y * ((Ad g).symm : W →ₗ[L] W)) := by rw [h2]
      _ = ((Ad g : W →ₗ[L] W) * (X * Y)) * ((Ad g).symm : W →ₗ[L] W) := by
          simp only [mul_assoc]
  have hs : ((Ad g).symm : W →ₗ[L] W) = (((Ad g)⁻¹ : W ≃ₗ[L] W) : W →ₗ[L] W) := rfl
  have h4 : (X * Y) * ((Ad g).symm : W →ₗ[L] W) * (Ad g : W →ₗ[L] W) = X * Y := by
    rw [mul_assoc, hA, mul_one]
  rw [h3, mul_assoc (Ad g : W →ₗ[L] W) (X * Y) ((Ad g).symm : W →ₗ[L] W),
    LinearMap.trace_mul_comm L (Ad g : W →ₗ[L] W) ((X * Y) * ((Ad g).symm : W →ₗ[L] W)), h4]

/-- 共轭作用把关于 `N` 的正交补映到自身，只要 `conjAd g⁻¹` 保持 `N`。 -/
lemma conjAd_mem_orthogonal (Ad : Γ →* (W ≃ₗ[L] W)) (g : Γ) (N : Submodule L (W →ₗ[L] W))
    (hN : ∀ Z ∈ N, conjAd Ad g⁻¹ Z ∈ N) {X : W →ₗ[L] W}
    (hX : X ∈ (traceForm L W).orthogonal N) : conjAd Ad g X ∈ (traceForm L W).orthogonal N := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hX ⊢
  intro Z hZ
  have h1 : conjAd Ad g (conjAd Ad g⁻¹ (Z : W →ₗ[L] W)) = (Z : W →ₗ[L] W) := by
    rw [conjAd_comp, mul_inv_cancel, conjAd_one]
  rw [← h1, traceForm_conjAd Ad g (conjAd Ad g⁻¹ (Z : W →ₗ[L] W)) X]
  exact hX (conjAd Ad g⁻¹ (Z : W →ₗ[L] W)) (hN _ hZ)

end TraceForm

/-! ### 到 `ad W` 的正交投影 -/

section Proj

variable {L : Type*} [Field L] {k₀ : Subfield L} {W : Type*} [LieRing W] [LieAlgebra L W]
  [FiniteDimensional L W] {Γ : Type*} [Group Γ] {Ad : Γ →* (W ≃ₗ[L] W)}
  {R : Type*} [CommRing R] [Algebra R L]

/-- `ad` 的像。 -/
def adRange : Submodule L (W →ₗ[L] W) := LinearMap.range (LieAlgebra.ad L W : W →ₗ[L] (W →ₗ[L] W))

omit [FiniteDimensional L W] in
lemma adRange_mem_ad (x : W) : LieAlgebra.ad L W x ∈ adRange :=
  LinearMap.mem_range_self _ x

omit [FiniteDimensional L W] in
lemma conjAd_mem_adRange (hP : PinkOpenImage k₀ Ad) (g : Γ) {X : W →ₗ[L] W} (hX : X ∈ adRange) :
    conjAd Ad g X ∈ adRange := by
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hX
  refine LinearMap.mem_range.mpr ⟨(Ad g : W →ₗ[L] W) x, ?_⟩
  exact (conjAd_ad hP g x).symm

omit [FiniteDimensional L W] in
/-- 迹配对限制在 `ad W` 上非退化（由 Killing 型非退化）。 -/
lemma traceForm_restrict_nondegenerate (hP : PinkOpenImage k₀ Ad) :
    ((traceForm L W).restrict adRange).Nondegenerate := by
  constructor
  · rintro ⟨x, hx⟩ h
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hx
    have h0 : ∀ b : W, killingForm L W a b = 0 := by
      intro b
      have h1 := h ⟨LieAlgebra.ad L W b, adRange_mem_ad b⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        traceForm_apply, Module.End.mul_eq_comp] at h1
      rw [killingForm_apply_apply]
      exact h1
    have h2 := congrArg (fun a : W => (LieAlgebra.ad L W a : W →ₗ[L] W))
      ((@LieAlgebra.IsKilling.killingForm_nondegenerate L W _ _ _ hP.isKilling).1 a h0)
    rw [map_zero] at h2
    exact Subtype.ext h2
  · rintro ⟨y, hy⟩ h
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hy
    have h0 : ∀ a : W, killingForm L W a b = 0 := by
      intro a
      have h1 := h ⟨LieAlgebra.ad L W a, adRange_mem_ad a⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        traceForm_apply, Module.End.mul_eq_comp] at h1
      rw [killingForm_apply_apply]
      exact h1
    have h2 := congrArg (fun b : W => (LieAlgebra.ad L W b : W →ₗ[L] W))
      ((@LieAlgebra.IsKilling.killingForm_nondegenerate L W _ _ _ hP.isKilling).2 b h0)
    rw [map_zero] at h2
    exact Subtype.ext h2

lemma isCompl_adRange (hP : PinkOpenImage k₀ Ad) :
    IsCompl adRange ((traceForm L W).orthogonal adRange) :=
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate (traceForm_isRefl L W)
    (traceForm_restrict_nondegenerate hP)

/-- 沿迹配对的正交补投影到 `ad W`，再通过 `ad` 等同于 `W`。 -/
noncomputable def projAd (hP : PinkOpenImage k₀ Ad) : (W →ₗ[L] W) →ₗ[L] W :=
  LinearMap.linearProjOfIsCompl ((traceForm L W).orthogonal adRange)
    (LieAlgebra.ad L W : W →ₗ[L] (W →ₗ[L] W)) (ad_injective_linearMap hP) (isCompl_adRange hP)

lemma projAd_ad (hP : PinkOpenImage k₀ Ad) (x : W) : projAd hP (LieAlgebra.ad L W x) = x :=
  LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ x

lemma projAd_eq_zero (hP : PinkOpenImage k₀ Ad) {X : W →ₗ[L] W}
    (hX : X ∈ (traceForm L W).orthogonal adRange) : projAd hP X = 0 := by
  have h1 : LinearMap.ker (projAd hP) = (traceForm L W).orthogonal adRange :=
    LinearMap.ker_linearProjOfIsCompl (q := (traceForm L W).orthogonal adRange)
      (i := (LieAlgebra.ad L W : W →ₗ[L] (W →ₗ[L] W))) (hi := ad_injective_linearMap hP)
      (h := isCompl_adRange hP)
  exact LinearMap.mem_ker.mp (h1 ▸ hX)

lemma projAd_sub_ad (hP : PinkOpenImage k₀ Ad) (X : W →ₗ[L] W) :
    X - LieAlgebra.ad L W (projAd hP X) ∈ (traceForm L W).orthogonal adRange := by
  have h1 : LinearMap.ker (projAd hP) = (traceForm L W).orthogonal adRange :=
    LinearMap.ker_linearProjOfIsCompl (q := (traceForm L W).orthogonal adRange)
      (i := (LieAlgebra.ad L W : W →ₗ[L] (W →ₗ[L] W))) (hi := ad_injective_linearMap hP)
      (h := isCompl_adRange hP)
  have h2 : X - LieAlgebra.ad L W (projAd hP X) ∈ LinearMap.ker (projAd hP) :=
    LinearMap.mem_ker.mpr (by rw [map_sub, projAd_ad, sub_self])
  exact h1 ▸ h2

omit [FiniteDimensional L W] in
lemma conjAd_mem_orthogonal_adRange (hP : PinkOpenImage k₀ Ad) (g : Γ) {X : W →ₗ[L] W}
    (hX : X ∈ (traceForm L W).orthogonal adRange) :
    conjAd Ad g X ∈ (traceForm L W).orthogonal adRange :=
  conjAd_mem_orthogonal Ad g adRange (fun _ hZ => conjAd_mem_adRange hP g⁻¹ hZ) hX

/-- 投影与共轭作用等变。 -/
lemma projAd_equivariant (hP : PinkOpenImage k₀ Ad) (g : Γ) (X : W →ₗ[L] W) :
    projAd hP (conjAd Ad g X) = (Ad g : W →ₗ[L] W) (projAd hP X) := by
  have hdec : conjAd Ad g X = conjAd Ad g (LieAlgebra.ad L W (projAd hP X))
      + conjAd Ad g (X - LieAlgebra.ad L W (projAd hP X)) := by
    rw [map_sub]
    abel
  rw [hdec, map_add, projAd_eq_zero hP (conjAd_mem_orthogonal_adRange hP g (projAd_sub_ad hP X)),
    add_zero, conjAd_ad hP]
  exact projAd_ad hP _

/-- 投影余循环 `projLogDeriv g := projAd (logDeriv g)`。 -/
noncomputable def projLogDeriv (hP : PinkOpenImage k₀ Ad) (D : Derivation R L L)
    (e : Module.Basis (Fin (Module.finrank L W)) L W) (g : Γ) : W :=
  projAd hP (logDeriv D e Ad g)

lemma projLogDeriv_cocycle (hP : PinkOpenImage k₀ Ad) (D : Derivation R L L)
    (e : Module.Basis (Fin (Module.finrank L W)) L W) (g h : Γ) :
    projLogDeriv hP D e (g * h)
      = (Ad g : W →ₗ[L] W) (projLogDeriv hP D e h) + projLogDeriv hP D e g := by
  rw [projLogDeriv, projLogDeriv, projLogDeriv, logDeriv_cocycle, map_add, ← conjAd_apply,
    projAd_equivariant]

lemma projLogDeriv_of_mem (hP : PinkOpenImage k₀ Ad) (D : Derivation R L L)
    (e : Module.Basis (Fin (Module.finrank L W)) L W) {g : Γ} {c : W}
    (hc : logDeriv D e Ad g = LieAlgebra.ad L W (c)) :
    projLogDeriv hP D e g = c := by
  rw [projLogDeriv, hc, projAd_ad]

end Proj

end Harder
