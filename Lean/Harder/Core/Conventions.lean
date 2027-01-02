import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Ring.Parity
import Harder.Core.Weights

set_option linter.style.haveILetI false

open scoped BigOperators Matrix

namespace Harder

/-! # Z02 · Frobenius、对偶扭转与剩余表示规范

本文件统一几何与算术 Frobenius 的矩阵约定，证明对偶在逆元处的特征多项式
与行列式恒等式，实现 Tate 扭转与带扭对偶，并构造剩余三块、四标号与固定
乘子的共同数据。所有来自 Galois 表示论的上游性质以显式命题参数传入。
-/

namespace Conventions

/-! ## 1. 几何与算术 Frobenius 及其对偶逆元 -/

/-- 上同调表示用几何 Frobenius 矩阵 `M`；变形使用对偶，故算术 Frobenius
`F_q = Frob_q⁻¹` 为 `M⁻¹`（非奇异逆）。 -/
noncomputable def arithFrob {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) : Matrix ι ι R :=
  M⁻¹

/-- 对偶表示的几何 Frobenius 矩阵：`(M⁻¹)ᵀ`。 -/
noncomputable def dualGeomFrob {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) : Matrix ι ι R :=
  (M⁻¹)ᵀ

/-- 对偶表示的算术 Frobenius 矩阵：`((M⁻¹)ᵀ)⁻¹`，在 `M` 可逆时恰为 `Mᵀ`。 -/
noncomputable def dualArithFrob {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) : Matrix ι ι R :=
  (dualGeomFrob M)⁻¹

lemma transpose_arithFrob {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) :
    (arithFrob M)ᵀ = dualGeomFrob M := by
  simp [arithFrob, dualGeomFrob, Matrix.transpose_nonsing_inv]

lemma dualGeomFrob_eq_arithFrob_transpose {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    dualGeomFrob M = (arithFrob M)ᵀ :=
  (transpose_arithFrob M).symm

/-- 对偶矩阵在逆元处是原矩阵的转置。 -/
lemma dualArithFrob_eq_transpose {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : IsUnit M.det) : dualArithFrob M = Mᵀ := by
  unfold dualArithFrob dualGeomFrob
  rw [Matrix.transpose_nonsing_inv]
  exact Matrix.nonsing_inv_nonsing_inv (A := Mᵀ) (Matrix.isUnit_det_transpose (A := M) hM)

/-- 对偶算术 Frobenius 的特征多项式与原几何 Frobenius 相同。 -/
lemma dualArithFrob_charpoly {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : IsUnit M.det) : (dualArithFrob M).charpoly = M.charpoly := by
  rw [dualArithFrob_eq_transpose hM, Matrix.charpoly_transpose]

/-- 对偶算术 Frobenius 的行列式与原矩阵相同，即 `det V_f^∨ = ω^w` 与 `det V_f = ω^{-w}` 相容。 -/
lemma dualArithFrob_det {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : IsUnit M.det) : (dualArithFrob M).det = M.det := by
  rw [dualArithFrob_eq_transpose hM, Matrix.det_transpose]

/-- 算术 Frobenius 的行列式为几何 Frobenius 行列式的环逆元。 -/
lemma arithFrob_det {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    (arithFrob M).det = Ring.inverse M.det := by
  simp [arithFrob, Matrix.det_nonsing_inv]

lemma arithFrob_det_mul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R}
    (hM : IsUnit M.det) : (arithFrob M).det * M.det = 1 := by
  rw [arithFrob_det]
  exact Ring.inverse_mul_cancel M.det hM

/-- Frobenius 共轭关系 `F_q τ F_q⁻¹ = τ^q` 的矩阵表达：环自同态 `φ`
逐项作用与取逆相容，故 `φ(F τ F⁻¹) = φ(F) φ(τ) φ(F)⁻¹`。 -/
lemma map_mul_inv_conj {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : R →+* R) (F τ : Matrix ι ι R) (hF : IsUnit F.det) :
    (F * τ * F⁻¹).map φ = F.map φ * τ.map φ * (F.map φ)⁻¹ := by
  have hinv : (F.map φ)⁻¹ = F⁻¹.map φ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul (A := F) hF]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hinv]
  simp only [Matrix.map_mul]

/-! ## 2. Tate 扭转、带扭对偶与行列式恒等式 -/

/-- `r` 次 Tate 扭转在几何 Frobenius 上乘标量 `c = q⁻ʳ`；把 `c` 作为参数保留，
以便同时处理 `T^∨(1)` 与 `T^∨` 两个不同对象。 -/
noncomputable def tateTwist {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : R) (M : Matrix ι ι R) : Matrix ι ι R :=
  c • M

/-- 带 `r` 次扭转的对偶：`c • (M⁻¹)ᵀ`，对应 `T^∨(r)`，区别于未扭的 `T^∨`。 -/
noncomputable def twistedDual {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : R) (M : Matrix ι ι R) :
    Matrix ι ι R :=
  c • dualGeomFrob M

/-- 带扭对偶的自反性：`(V^∨(r))^∨(r) ≅ V`。 -/
lemma twistedDual_twistedDual {R : Type*} [Field R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : R} (hc : c ≠ 0) {M : Matrix ι ι R} (hM : IsUnit M.det) :
    twistedDual c (twistedDual c M) = M := by
  letI : Invertible c := invertibleOfNonzero hc
  have hdetInv : IsUnit (M⁻¹).det := Matrix.isUnit_nonsing_inv_det (A := M) hM
  have hdetDG : IsUnit ((M⁻¹)ᵀ).det := Matrix.isUnit_det_transpose (A := M⁻¹) hdetInv
  have hdetTrans : IsUnit (Mᵀ).det := Matrix.isUnit_det_transpose (A := M) hM
  unfold twistedDual dualGeomFrob
  rw [Matrix.inv_smul (A := (M⁻¹)ᵀ) c hdetDG]
  rw [Matrix.transpose_nonsing_inv]
  rw [Matrix.nonsing_inv_nonsing_inv (A := Mᵀ) hdetTrans]
  rw [Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [smul_smul, mul_invOf_self, one_smul]

lemma tateTwist_det {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : R) (M : Matrix ι ι R) :
    (tateTwist c M).det = c ^ Fintype.card ι * M.det := by
  simp [tateTwist]

lemma twistedDual_det {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : R) (M : Matrix ι ι R) :
    (twistedDual c M).det = c ^ Fintype.card ι * Ring.inverse M.det := by
  simp [twistedDual, dualGeomFrob, Matrix.det_transpose, Matrix.det_nonsing_inv]

/-- 带扭对偶与原行列式的相容恒等式。 -/
lemma twistedDual_det_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : IsUnit M.det) (c : R) :
    (twistedDual c M).det * M.det = c ^ Fintype.card ι := by
  rw [twistedDual_det, mul_assoc, Ring.inverse_mul_cancel _ hM, mul_one]

/-- `T^∨(1)` 与 `T^∨` 的带扭对偶行列式仅差 `(c₁ / c₂)^d` 倍。 -/
lemma twistedDual_det_ratio {R : Type*} [Field R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : R) (hc₂ : c₂ ≠ 0) (M : Matrix ι ι R) :
    (twistedDual c₁ M).det = (c₁ / c₂) ^ Fintype.card ι * (twistedDual c₂ M).det := by
  rw [twistedDual_det, twistedDual_det, div_pow]
  field_simp [hc₂]

/-- §03.1 的辛对合共轭形式 `r ↦ ω^w J⁻¹ (r⁻¹)ᵀ J`；把 `J` 显式作为参数，
与 `twistedDual` 只在标准辛形式的取基下相等。 -/
noncomputable def symplecticConj {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : R) (J M : Matrix ι ι R) : Matrix ι ι R :=
  c • (J⁻¹ * dualGeomFrob M * J)

/-- 标准辛形式 `J = 1` 时共轭退化为 Z02 的带扭对偶。 -/
lemma symplecticConj_one {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : R) (M : Matrix ι ι R) :
    symplecticConj (R := R) c (1 : Matrix ι ι R) M = twistedDual c M := by
  simp [symplecticConj, twistedDual]

/-- 四维辛相似条件：乘子 `μ` 与 `J` 的相容恒等式。 -/
def IsSimilitude {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J M : Matrix ι ι R) (μ : R) : Prop :=
  Mᵀ * J * M = μ • J

/-- 辛相似的行列式恒等式：`det J * (det M)^2 = μ^d * det J`。 -/
lemma IsSimilitude.det_compat {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J M : Matrix ι ι R} {μ : R} (h : IsSimilitude J M μ) :
    J.det * M.det ^ 2 = μ ^ Fintype.card ι * J.det := by
  have hdet := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at hdet
  rw [mul_assoc] at hdet
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hdet

/-- 当 `J` 可逆时消去 `det J` 得 `det M ^ 2 = μ ^ d`。 -/
lemma IsSimilitude.det_sq_eq_mul_pow {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J M : Matrix ι ι R} {μ : R} (hJ : IsUnit J.det) (h : IsSimilitude J M μ) :
    M.det ^ 2 = μ ^ Fintype.card ι := by
  exact hJ.mul_right_cancel (by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h.det_compat)

/-! ## 3. 剩余三块、四标号与固定乘子的共同数据 -/

/-- 四标号 `(0, a, b, w)` 的整数范围，来自 `Weights.AbValid` 并补上 `w = a + b`。 -/
structure ResidualLabels where
  a : ℤ
  b : ℤ
  w : ℤ
  a_pos : 1 ≤ a
  gap : 3 ≤ b - a
  parity : Even (b - a + 1)
  total : w = a + b

namespace ResidualLabels

lemma a_lt_b (L : ResidualLabels) : L.a < L.b := by
  have hg := L.gap
  omega
lemma b_lt_w (L : ResidualLabels) : L.b < L.w := by
  have ha := L.a_pos
  have hw := L.total
  omega
lemma w_odd (L : ResidualLabels) : Odd L.w := by
  rcases L.parity with ⟨r, hr⟩
  have hw := L.total
  refine ⟨L.a + r - 1, ?_⟩
  omega

end ResidualLabels

/-- 由原始权范围 `(n, t)` 构造四标号。 -/
def ResidualLabels.ofWeights {n t : ℤ} (h : Harder.WeightBounds n t) : ResidualLabels where
  a := Harder.WeightBounds.a n t
  b := Harder.WeightBounds.b n t
  w := Harder.WeightBounds.w n t
  a_pos := h.a_pos
  gap := by
    have h3 := h.a_add_three_le_b
    omega
  parity := h.b_eq_k_sub_one_mod_two
  total := Harder.WeightBounds.a_add_b n t

/-- 共同数据：三块 `A ⊕ M^{ss} ⊕ B`、四标号 `(0, a, b, w)` 与固定乘子 `ω^w`
在一条记录中对齐，供下游 W03、W06、W08 交量使用。
论文约定：外块是 `A = κ(a), B = κ(b)`（故 `ω^a ω^b = ω^w`），中块是
`M = T_f^∨` 的剩余表示（Hodge–Tate 权 `{0, w}`，`det M = ω^w`；仅在可约情形
才有 `M^{ss} = 1 ⊕ κ(w)`）。`twistDualOne` 与 `twistDual` 独立记录
`T^∨(1)` 与 `T^∨` 的扭转标量，不与中块 Frobenius 特征值混同。 -/
structure ResidualData (R : Type*) [CommRing R] where
  n : ℤ
  t : ℤ
  bounds : Harder.WeightBounds n t
  labels : ResidualLabels
  labels_a : labels.a = Harder.WeightBounds.a n t
  labels_b : labels.b = Harder.WeightBounds.b n t
  labels_w : labels.w = Harder.WeightBounds.w n t
  /-- 固定乘子 `ω^w`，以可逆元表示；与 `IsSimilitude` 的 `μ` 对齐。 -/
  multiplier : Rˣ
  /-- `T^∨(1)` 的扭标量与 `T^∨` 的扭标量分开记录。 -/
  twistDualOne : R
  twistDual : R
  /-- 三块 `A ⊕ M^{ss} ⊕ B` 的 Frobenius 标量：外块 `A = κ(a), B = κ(b)`
  对应 `rootA, rootB`（`a + b = w` 给出 `rootA * rootB = ω^w`），
  中块 `M` 的两个特征值对应 `middleFst, middleSnd`（权 `{0, w}`，
  可约时为 `{1, ω^w}`）。 -/
  rootA : R
  rootB : R
  middleFst : R
  middleSnd : R
  /-- 外块行列式：`ω^a * ω^b = ω^w`。 -/
  outer_det_eq : rootA * rootB = (multiplier : R)
  /-- `a + b = w` 在行列式上的体现：外块行列式等于中块行列式。 -/
  det_compat : rootA * rootB = middleFst * middleSnd

namespace ResidualData

/-- 可约中块谓词：`M^{ss} = 1 ⊕ κ(w)`（或相反次序），两个特征值为 `1` 与 `ω^w`。 -/
def IsReducibleMiddle {R : Type*} [CommRing R] (D : ResidualData R) : Prop :=
  (D.middleFst = 1 ∧ D.middleSnd = (D.multiplier : R)) ∨
    (D.middleFst = (D.multiplier : R) ∧ D.middleSnd = 1)

/-- 可约中块的行列式为固定乘子 `ω^w`。 -/
theorem IsReducibleMiddle.middle_det_eq_multiplier {R : Type*} [CommRing R]
    {D : ResidualData R} (h : D.IsReducibleMiddle) :
    D.middleFst * D.middleSnd = (D.multiplier : R) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, one_mul]
  · rw [h1, h2, mul_one]

/-- 由原始权范围、固定乘子、外块标量 `(rA, rB)`、中块标量 `(m₁, m₂)` 与
独立的扭转标量 `(tDualOne, tDual)` 构造共同数据。 -/
def ofWeights {R : Type*} [CommRing R] {n t : ℤ} (h : Harder.WeightBounds n t)
    (μ : Rˣ) (rA rB m₁ m₂ tDualOne tDual : R)
    (hAB : rA * rB = (μ : R)) (hm : m₁ * m₂ = (μ : R)) : ResidualData R where
  n := n
  t := t
  bounds := h
  labels := ResidualLabels.ofWeights h
  labels_a := rfl
  labels_b := rfl
  labels_w := rfl
  multiplier := μ
  twistDualOne := tDualOne
  twistDual := tDual
  rootA := rA
  rootB := rB
  middleFst := m₁
  middleSnd := m₂
  outer_det_eq := hAB
  det_compat := hAB.trans hm.symm

/-- 三块的行列式相容给出中块行列式等于固定乘子 `ω^w`（消费三块数据）。 -/
theorem middle_det_eq_multiplier {R : Type*} [CommRing R] (D : ResidualData R) :
    D.middleFst * D.middleSnd = (D.multiplier : R) := by
  rw [← D.det_compat, D.outer_det_eq]

/-- 外块行列式等于固定乘子 `ω^w`。 -/
theorem outer_det_eq_multiplier {R : Type*} [CommRing R] (D : ResidualData R) :
    D.rootA * D.rootB = (D.multiplier : R) :=
  D.outer_det_eq

/-- 固定乘子的辛相似条件：四维表示 Frobenius 矩阵对 `J` 的乘子为 `ω^w`。 -/
def MultiplierCompatible {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ResidualData R) (J M : Matrix ι ι R) : Prop :=
  IsSimilitude J M (D.multiplier : R)

end ResidualData

end Conventions

end Harder
