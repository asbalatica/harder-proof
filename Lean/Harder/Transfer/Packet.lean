import Mathlib
import Harder.Core.Weights
import Harder.Core.Conventions
import Harder.Upstream.GLn
import Harder.Hecke.Local

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Transfer.Packet

/-!
# W12 · 辛型判据、全纯包与附随表示

对应 `Harder-Lean-Plan.md` 任务 W12（F、§1.4，论文 356–511 行）与计划 §06
共同自守接口（848–860 行）。

本文件完成五项内容：

1. 由权范围计算参数 `a,b,w,d`，证明 `w,d` 奇且不同；用平方根角色实现酉扭转，
   证明四维 GSp_2 标准表示的中心特征在扭转后平凡；用实 Weil 群的局部型理论证明
   无穷参数 `I_w ⊕ I_d` 只有辛型全局符号；并验证正则代数权的整性与支配性。
2. 逐有限处选取虚二次域，以第二个分歧素数处的惯性作用排除二次自扭，由 AC 循环
   基变换保持尖性、BCGP 分裂处局部一致，再经 Caraiani 推论 5.9 得有限处温和性。
3. 对简单参数 `Π[1]` 的 GSpin_5 ≃ GSp_2 包，由分量群平凡与外平方 L 极点经
   GSpLL 取得整体 generic 尖成员；在 Gan--Takeda 与重数公式下保留指定球面/辅助
   有限分量，并证明两种无穷离散系列均出现。
4. 计算全纯离散系列 Harish--Chandra 参数 `(b,a)` 与最低权 `(j+k,k)`，由 Wallach
   定理从无穷处温和性推出所得全纯成员尖。
5. 分开一级 ChL 转移与辅助层转移；第 5 节通过 Z04 `Upstream.GLn` 的互反、匹配族
   与单尖成员接口比较两者的附随表示。

外部自守/几何定理（GT、GSpLL、BCGP、Wallach、ChL、Chebotarev--Brauer--Nesbitt
等）按计划 §5 作为显式结构和蕴涵参数传入，不引入未说明公理、占位证明或空字段。
-/

/-! ## 0. 权参数与基本算术 -/

lemma d_eq_j_add_one (n t : ℤ) :
    WeightBounds.b n t - WeightBounds.a n t = WeightBounds.j n t + 1 := by
  unfold WeightBounds.b WeightBounds.a WeightBounds.j
  ring

lemma w_eq_a_add_b (n t : ℤ) :
    WeightBounds.w n t = WeightBounds.a n t + WeightBounds.b n t := rfl

lemma w_sub_d_eq_two_a (n t : ℤ) :
    WeightBounds.w n t - (WeightBounds.b n t - WeightBounds.a n t) =
      2 * WeightBounds.a n t := by
  unfold WeightBounds.w
  ring

lemma w_add_d_eq_two_b (n t : ℤ) :
    WeightBounds.w n t + (WeightBounds.b n t - WeightBounds.a n t) =
      2 * WeightBounds.b n t := by
  unfold WeightBounds.w
  ring

lemma d_pos {n t : ℤ} (h : WeightBounds n t) :
    0 < WeightBounds.b n t - WeightBounds.a n t := by
  have h3 := h.a_add_three_le_b
  omega

lemma d_odd {n t : ℤ} (h : WeightBounds n t) :
    Odd (WeightBounds.b n t - WeightBounds.a n t) := by
  rw [d_eq_j_add_one]
  rcases h.j_even with ⟨r, hr⟩
  exact ⟨r, by omega⟩

lemma w_ne_d {n t : ℤ} (h : WeightBounds n t) :
    WeightBounds.w n t ≠ WeightBounds.b n t - WeightBounds.a n t := by
  have hsub := w_sub_d_eq_two_a n t
  have ha := h.a_pos
  omega

lemma d_lt_w {n t : ℤ} (h : WeightBounds n t) :
    WeightBounds.b n t - WeightBounds.a n t < WeightBounds.w n t := by
  have hsub := w_sub_d_eq_two_a n t
  have ha := h.a_pos
  omega

/-- Harish--Chandra 参数 `((w+d)/2, (w-d)/2)`，其中 `d = b - a`。 -/
def harishChandraParam (w d : ℤ) : ℤ × ℤ :=
  ((w + d) / 2, (w - d) / 2)

/-- 全纯离散系列的最低权 `(b+1, a+2)`。 -/
def holomorphicLowestWeight (a b : ℤ) : ℤ × ℤ :=
  (b + 1, a + 2)

lemma harishChandra_eq_ba {n t : ℤ} (_h : WeightBounds n t) :
    harishChandraParam (WeightBounds.w n t)
        (WeightBounds.b n t - WeightBounds.a n t) =
      (WeightBounds.b n t, WeightBounds.a n t) := by
  have h1 := w_add_d_eq_two_b n t
  have h2 := w_sub_d_eq_two_a n t
  unfold harishChandraParam
  ext
  · rw [h1]
    omega
  · rw [h2]
    omega

lemma holomorphicLowestWeight_eq_jk {n t : ℤ} (_h : WeightBounds n t) :
    holomorphicLowestWeight (WeightBounds.a n t) (WeightBounds.b n t) =
      (WeightBounds.j n t + WeightBounds.k n t, WeightBounds.k n t) := by
  unfold holomorphicLowestWeight WeightBounds.a WeightBounds.b
  ext
  · ring
  · ring

/-- 论文 440 行：减去半正根和后的正则权
`((w-3)/2, (d-1)/2, (1-d)/2, (3-w)/2)`。 -/
def regularAlgebraicWeights (w d : ℤ) : Fin 4 → ℚ :=
  ![((w : ℚ) - 3) / 2, ((d : ℚ) - 1) / 2,
    (1 - (d : ℚ)) / 2, (3 - (w : ℚ)) / 2]

def IntegralValued (q : Fin 4 → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, q i = (z : ℚ)

def DominantWeights (q : Fin 4 → ℚ) : Prop :=
  q 0 ≥ q 1 ∧ q 1 ≥ q 2 ∧ q 2 ≥ q 3

lemma regularWeights_integral {n t : ℤ} (h : WeightBounds n t) :
    IntegralValued (regularAlgebraicWeights (WeightBounds.w n t)
      (WeightBounds.b n t - WeightBounds.a n t)) := by
  intro i
  rcases h.w_odd with ⟨rw, hrw⟩
  rcases d_odd h with ⟨rd, hrd⟩
  fin_cases i
  · refine ⟨rw - 1, ?_⟩
    simp only [regularAlgebraicWeights]
    have hw : (WeightBounds.w n t : ℚ) = 2 * (rw : ℚ) + 1 := by
      exact_mod_cast hrw
    rw [hw]
    push_cast
    ring
  · refine ⟨rd, ?_⟩
    simp only [regularAlgebraicWeights]
    have hd : ((WeightBounds.b n t - WeightBounds.a n t : ℤ) : ℚ) =
        2 * (rd : ℚ) + 1 := by
      exact_mod_cast hrd
    push_cast at hd ⊢
    rw [hd]
    ring
  · refine ⟨-rd, ?_⟩
    simp only [regularAlgebraicWeights]
    have hd : ((WeightBounds.b n t - WeightBounds.a n t : ℤ) : ℚ) =
        2 * (rd : ℚ) + 1 := by
      exact_mod_cast hrd
    push_cast at hd ⊢
    rw [hd]
    ring
  · refine ⟨1 - rw, ?_⟩
    simp only [regularAlgebraicWeights]
    have hw : (WeightBounds.w n t : ℚ) = 2 * (rw : ℚ) + 1 := by
      exact_mod_cast hrw
    rw [hw]
    push_cast
    ring

lemma regularWeights_dominant {n t : ℤ} (h : WeightBounds n t) :
    DominantWeights (regularAlgebraicWeights (WeightBounds.w n t)
      (WeightBounds.b n t - WeightBounds.a n t)) := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hdpos := d_pos h
  have hwd : WeightBounds.w n t - (WeightBounds.b n t - WeightBounds.a n t) =
      2 * WeightBounds.a n t := w_sub_d_eq_two_a n t
  simp only [DominantWeights]
  simp [regularAlgebraicWeights]
  constructor
  · have hZ : WeightBounds.b n t - WeightBounds.a n t - 1 ≤
        WeightBounds.w n t - 3 := by omega
    have hQ : ((WeightBounds.b n t - WeightBounds.a n t : ℤ) : ℚ) - 1 ≤
        (WeightBounds.w n t : ℚ) - 3 := by exact_mod_cast hZ
    push_cast at hQ
    linarith
  constructor
  · have hZ : 1 - (WeightBounds.b n t - WeightBounds.a n t) ≤
        (WeightBounds.b n t - WeightBounds.a n t) - 1 := by omega
    have hQ : (1 : ℚ) - ((WeightBounds.b n t - WeightBounds.a n t : ℤ) : ℚ) ≤
        ((WeightBounds.b n t - WeightBounds.a n t : ℤ) : ℚ) - 1 := by
      exact_mod_cast hZ
    push_cast at hQ
    linarith
  · have hZ : 3 - WeightBounds.w n t ≤
        1 - (WeightBounds.b n t - WeightBounds.a n t) := by omega
    have hQ : (3 : ℚ) - (WeightBounds.w n t : ℚ) ≤
        (1 : ℚ) - ((WeightBounds.b n t - WeightBounds.a n t : ℤ) : ℚ) := by
      exact_mod_cast hZ
    push_cast at hQ
    linarith

/-- 论文 434--440 行的正则代数权：整值、支配且等于显式公式。 -/
structure RegularAlgebraicWeights (w d : ℤ) where
  weights : Fin 4 → ℚ
  eq_regular : weights = regularAlgebraicWeights w d
  integral : IntegralValued weights
  dominant : DominantWeights weights

def RegularAlgebraicWeights.ofWeightBounds {n t : ℤ} (h : WeightBounds n t) :
    RegularAlgebraicWeights (WeightBounds.w n t)
      (WeightBounds.b n t - WeightBounds.a n t) where
  weights := regularAlgebraicWeights (WeightBounds.w n t)
    (WeightBounds.b n t - WeightBounds.a n t)
  eq_regular := rfl
  integral := regularWeights_integral h
  dominant := regularWeights_dominant h

/-! ## 1. 酉扭转、无穷参数与辛型符号 -/

section UnitaryTwist

variable {W : Type*} [Group W]

/-- 角色 `χ` 的整数幂 `χ^m`，保持幺半群同态。 -/
def charZpow (χ : W →* ℂˣ) (m : ℤ) : W →* ℂˣ where
  toFun g := (χ g) ^ m
  map_one' := by simp
  map_mul' g h := by simp [map_mul, mul_zpow]

lemma charZpow_mul (χ : W →* ℂˣ) (m n : ℤ) :
    charZpow (charZpow χ m) n = charZpow χ (m * n) := by
  ext g
  simp [charZpow, zpow_mul]

/-- 几何 Frobenius 约定下，自守参数对应的四维 GSp_2 标准表示乘子 `ω^{-w}`。 -/
def gsp4Multiplier (ω : W →* ℂˣ) (w : ℤ) : W →* ℂˣ :=
  charZpow ω (-w)

/-- GSp_2 标准四维表示的乘子与行列式关系：`det = μ^2`。 -/
def gsp4StandardDet (μ : W →* ℂˣ) : W →* ℂˣ :=
  charZpow μ 2

/-- 酉归一化扭转的角色 `|·|^{w/2}`，以 `ρ^2 = ω` 的平方根角色 `ρ^w` 表示。 -/
def unitaryTwistChar (ρ : W →* ℂˣ) (w : ℤ) : W →* ℂˣ :=
  charZpow ρ w

/-- 标量角色在四维参数上的行列式因子 `χ^4`。 -/
def scalarTwistFourDim (χ : W →* ℂˣ) : W →* ℂˣ :=
  charZpow χ 4

def unitaryNormalizedDet (ω ρ : W →* ℂˣ) (w : ℤ) : W →* ℂˣ :=
  gsp4StandardDet (gsp4Multiplier ω w) *
    scalarTwistFourDim (unitaryTwistChar ρ w)

lemma gsp4StandardDet_multiplier (ω : W →* ℂˣ) (w : ℤ) :
    gsp4StandardDet (gsp4Multiplier ω w) = charZpow ω (-2 * w) := by
  unfold gsp4StandardDet gsp4Multiplier
  rw [charZpow_mul]
  congr 1
  ring

lemma scalarTwistFourDim_unitary (ρ : W →* ℂˣ) (w : ℤ) :
    scalarTwistFourDim (unitaryTwistChar ρ w) = charZpow ρ (w * 4) := by
  unfold scalarTwistFourDim unitaryTwistChar
  rw [charZpow_mul]

/-- 论文 397--407 行：乘子 `ω^{-w}` 使 `det WD(R^∨) = ω^{-2w}`；乘以
`|·|^{w/2}` 的四维行列式因子 `(ρ^w)^4 = ρ^{4w} = ω^{2w}` 后中心特征平凡。 -/
theorem unitary_twist_central_character_trivial (ω ρ : W →* ℂˣ)
    (hroot : ∀ g, (ρ g) ^ (2 : ℤ) = ω g) (w : ℤ) :
    unitaryNormalizedDet ω ρ w = 1 := by
  unfold unitaryNormalizedDet
  rw [gsp4StandardDet_multiplier, scalarTwistFourDim_unitary]
  apply MonoidHom.ext
  intro g
  dsimp only [MonoidHom.mul_apply, Pi.mul_apply]
  change ((ω g : ℂˣ) ^ (-2 * w)) * ((ρ g : ℂˣ) ^ (w * 4)) = 1
  have h1 : ((ρ g : ℂˣ) ^ (w * (4 : ℤ))) =
      (((ρ g : ℂˣ) ^ (2 : ℤ))) ^ (2 * w) := by
    rw [← zpow_mul]
    congr 1
    ring
  rw [h1, hroot g, ← zpow_add]
  have hz : -2 * w + 2 * w = 0 := by ring
  rw [hz]
  simp

lemma charZpow_mul_neg (χ : W →* ℂˣ) :
    χ * charZpow χ (-1) = 1 := by
  apply MonoidHom.ext
  intro g
  dsimp only [MonoidHom.mul_apply, Pi.mul_apply, Pi.one_apply]
  change (χ g) * ((χ g) ^ (-1 : ℤ)) = 1
  rw [zpow_neg_one, mul_inv_cancel]

/-- 参数同构类上的张量/对偶演算：`V ≅ V^∨ ⊗ μ`（GSp_2 辛对偶）与
`(V ⊗ χ)^∨ ≅ V^∨ ⊗ χ^{-1}` 给出酉扭转参数 `V ⊗ |·|^{w/2}` 的自对偶。 -/
structure ParameterSelfDualityCalculus (W : Type*) [Group W] where
  P : Type*
  iso : P → P → Prop
  iso_refl : ∀ x : P, iso x x
  iso_symm : ∀ {x y : P}, iso x y → iso y x
  iso_trans : ∀ {x y z : P}, iso x y → iso y z → iso x z
  dual : P → P
  tensor : P → (W →* ℂˣ) → P
  base : P
  omega : W →* ℂˣ
  root : W →* ℂˣ
  root_sq : ∀ g : W, (root g) ^ (2 : ℤ) = omega g
  w : ℤ
  symplectic_duality : iso base (tensor (dual base) (gsp4Multiplier omega w))
  dual_tensor : ∀ (x : P) (χ : W →* ℂˣ),
    iso (dual (tensor x χ)) (tensor (dual x) (charZpow χ (-1)))
  tensor_congr_left : ∀ {x y : P}, iso x y → ∀ χ, iso (tensor x χ) (tensor y χ)
  tensor_char_mul : ∀ (x : P) (χ ψ : W →* ℂˣ),
    iso (tensor (tensor x χ) ψ) (tensor x (χ * ψ))
  tensor_one : ∀ (x : P), iso (tensor x 1) x

lemma zpow_sqrt_cancel (a : ℂˣ) (w : ℤ) :
    ((a ^ (2 : ℤ)) ^ (-w)) ^ (-1 : ℤ) * (a ^ (-w)) = a ^ w := by
  have hA : ((a ^ (2 : ℤ)) ^ (-w)) ^ (-1 : ℤ) = a ^ (-(2 * (-w))) := by
    rw [← zpow_mul, ← zpow_mul]
    congr 1
    ring
  rw [hA, ← zpow_add]
  congr 1
  ring

lemma self_duality_char_mul {C : ParameterSelfDualityCalculus W} :
    charZpow (gsp4Multiplier C.omega C.w) (-1) *
        charZpow C.root (-C.w) = charZpow C.root C.w := by
  apply MonoidHom.ext
  intro g
  dsimp only [MonoidHom.mul_apply, Pi.mul_apply]
  change (((C.omega g) ^ (-C.w)) ^ (-1 : ℤ)) * ((C.root g) ^ (-C.w)) =
    (C.root g) ^ C.w
  rw [show C.omega g = (C.root g) ^ (2 : ℤ) from (C.root_sq g).symm]
  exact zpow_sqrt_cancel (C.root g) C.w

/-- 酉扭转局部参数自对偶：由辛对偶 `V ≅ V^∨ ⊗ ω^{-w}` 与平方根角色
`ρ² = ω` 推出 `V ⊗ ρ^w ≅ (V ⊗ ρ^w)^∨`。 -/
theorem unitary_parameter_self_dual {C : ParameterSelfDualityCalculus W} :
    C.iso (C.tensor C.base (unitaryTwistChar C.root C.w))
      (C.dual (C.tensor C.base (unitaryTwistChar C.root C.w))) := by
  let μ := gsp4Multiplier C.omega C.w
  let μInv := charZpow μ (-1)
  let φ := C.tensor C.base (unitaryTwistChar C.root C.w)
  have hchar : charZpow (unitaryTwistChar C.root C.w) (-1) =
      charZpow C.root (-C.w) := by
    unfold unitaryTwistChar
    rw [charZpow_mul]
    congr 1
    ring
  have hDual : C.iso (C.dual φ)
      (C.tensor (C.dual C.base) (charZpow C.root (-C.w))) := by
    have h := C.dual_tensor C.base (unitaryTwistChar C.root C.w)
    have hrew : C.tensor (C.dual C.base)
        (charZpow (unitaryTwistChar C.root C.w) (-1)) =
        C.tensor (C.dual C.base) (charZpow C.root (-C.w)) := by rw [hchar]
    rw [hrew] at h
    exact h
  have hMul : μ * μInv = 1 := charZpow_mul_neg μ
  have h0 : C.iso (C.tensor (C.dual C.base) 1)
      (C.tensor (C.tensor (C.dual C.base) μ) μInv) := by
    have h := C.tensor_char_mul (C.dual C.base) μ μInv
    simp only [hMul] at h
    exact C.iso_symm h
  have h1 : C.iso (C.dual C.base) (C.tensor (C.dual C.base) 1) :=
    C.iso_symm (C.tensor_one (C.dual C.base))
  have hSym : C.iso (C.tensor (C.dual C.base) μ) C.base :=
    C.iso_symm C.symplectic_duality
  have h3 : C.iso (C.tensor (C.tensor (C.dual C.base) μ) μInv)
      (C.tensor C.base μInv) :=
    C.tensor_congr_left hSym μInv
  have hDualBase : C.iso (C.dual C.base) (C.tensor C.base μInv) :=
    C.iso_trans h1 (C.iso_trans h0 h3)
  have h4 : C.iso (C.tensor (C.dual C.base) (charZpow C.root (-C.w)))
      (C.tensor (C.tensor C.base μInv) (charZpow C.root (-C.w))) :=
    C.tensor_congr_left hDualBase (charZpow C.root (-C.w))
  have h5 : C.iso (C.tensor (C.tensor C.base μInv) (charZpow C.root (-C.w)))
      (C.tensor C.base (μInv * charZpow C.root (-C.w))) :=
    C.tensor_char_mul C.base μInv (charZpow C.root (-C.w))
  have h6 : C.iso (C.tensor C.base (μInv * charZpow C.root (-C.w))) φ := by
    have hEq : μInv * charZpow C.root (-C.w) =
        unitaryTwistChar C.root C.w := self_duality_char_mul
    rw [hEq]
    exact C.iso_refl _
  have hToPhi : C.iso (C.tensor (C.dual C.base) (charZpow C.root (-C.w))) φ :=
    C.iso_trans h4 (C.iso_trans h5 h6)
  exact C.iso_symm (C.iso_trans hDual hToPhi)

end UnitaryTwist

/-- GL_4 强重数一：除有限个处外局部参数相同的尖自守表示相等。 -/
structure StrongMultiplicityOne (Place Param Rep : Type*) where
  localParameter : Place → Rep → Param
  bad : Set Place
  bad_finite : bad.Finite
  equal_of_away : ∀ π σ : Rep,
    (∀ v : Place, v ∉ bad → localParameter v π = localParameter v σ) → π = σ

/-- 由各有限处局部参数自对偶及强重数一得到整体自守表示自对偶。 -/
theorem selfDual_of_local_selfDual {Place Param Rep : Type*}
    (S : StrongMultiplicityOne Place Param Rep)
    (dual : Rep → Rep) (π : Rep)
    (h : ∀ v : Place, v ∉ S.bad →
      S.localParameter v (dual π) = S.localParameter v π) :
    dual π = π :=
  S.equal_of_away (dual π) π h

/-- 合并接口：酉参数自对偶与由强重数一得到的整体自对偶。 -/
theorem unitary_selfDual_and_global
    {W Place Param Rep : Type*} [Group W]
    (C : ParameterSelfDualityCalculus W)
    (S : StrongMultiplicityOne Place Param Rep)
    (dual : Rep → Rep) (π : Rep)
    (h : ∀ v : Place, v ∉ S.bad →
      S.localParameter v (dual π) = S.localParameter v π) :
    C.iso (C.tensor C.base (unitaryTwistChar C.root C.w))
        (C.dual (C.tensor C.base (unitaryTwistChar C.root C.w))) ∧
      dual π = π :=
  ⟨unitary_parameter_self_dual, selfDual_of_local_selfDual S dual π h⟩

/-- 无穷参数 `I_w ⊕ I_d` 的两个整数指标。 -/
structure InfinityParameter where
  w : ℤ
  d : ℤ
  odd_w : Odd w
  odd_d : Odd d
  distinct : w ≠ d

def InfinityParameter.ofWeightBounds {n t : ℤ} (h : WeightBounds n t) :
    InfinityParameter where
  w := WeightBounds.w n t
  d := WeightBounds.b n t - WeightBounds.a n t
  odd_w := h.w_odd
  odd_d := d_odd h
  distinct := w_ne_d h

/-- 无穷处全局双线性型符号：正交型或辛型。 -/
inductive BilinearSign where
  | orthogonal
  | symplectic
  deriving DecidableEq

/-- GT 定义 2.5.2 与定理 2.6.1 对实 Weil 群参数 `I_m` 的显式接口：
奇指标局部因子只有交替型且无正交型；不同指标之间不能配对；整体正交符号
在局部因子化后必在两个直和项上给出正交型。 -/
structure RealWeilInfinityTheory (P : InfinityParameter) where
  localSymplectic : ℤ → Prop
  localOrthogonal : ℤ → Prop
  crossPairing : ℤ → ℤ → Prop
  globalSign : BilinearSign
  symplectic_of_odd : ∀ {m : ℤ}, Odd m → localSymplectic m
  no_orthogonal_of_odd : ∀ {m : ℤ}, Odd m → ¬ localOrthogonal m
  no_cross_of_distinct : P.w ≠ P.d → ¬ crossPairing P.w P.d
  orthogonal_restricts :
    globalSign = BilinearSign.orthogonal →
      crossPairing P.w P.d ∨ (localOrthogonal P.w ∧ localOrthogonal P.d)

/-- 无穷参数的两个局部因子均只有交替型，且指标不同不能互相配对。 -/
theorem infinity_local_symplectic {P : InfinityParameter}
    (T : RealWeilInfinityTheory P) :
    T.localSymplectic P.w ∧ T.localSymplectic P.d :=
  ⟨T.symplectic_of_odd P.odd_w, T.symplectic_of_odd P.odd_d⟩

theorem infinity_no_cross_pairing {P : InfinityParameter}
    (T : RealWeilInfinityTheory P) :
    ¬ T.crossPairing P.w P.d :=
  T.no_cross_of_distinct P.distinct

/-- 正交全局符号会迫使两个奇指标直和项正交，与局部分类矛盾（论文 414--419 行）。 -/
theorem infinity_no_orthogonal_sign {P : InfinityParameter}
    (T : RealWeilInfinityTheory P) :
    T.globalSign ≠ BilinearSign.orthogonal := by
  intro horth
  rcases T.orthogonal_restricts horth with hcross | ⟨hw, _hd⟩
  · exact T.no_cross_of_distinct P.distinct hcross
  · exact T.no_orthogonal_of_odd P.odd_w hw

/-- 辛型判据：无穷参数 `I_w ⊕ I_d` 必为辛型全局符号。 -/
theorem infinity_symplectic_sign {P : InfinityParameter}
    (T : RealWeilInfinityTheory P) :
    T.globalSign = BilinearSign.symplectic := by
  cases h : T.globalSign with
  | orthogonal => exact False.elim (infinity_no_orthogonal_sign T h)
  | symplectic => rfl

structure SymplecticSignResult (P : InfinityParameter) where
  theory : RealWeilInfinityTheory P
  notOrthogonal : theory.globalSign ≠ BilinearSign.orthogonal
  symplectic : theory.globalSign = BilinearSign.symplectic
  localW : theory.localSymplectic P.w
  localD : theory.localSymplectic P.d

def SymplecticSignResult.ofTheory {P : InfinityParameter}
    (T : RealWeilInfinityTheory P) : SymplecticSignResult P where
  theory := T
  notOrthogonal := infinity_no_orthogonal_sign T
  symplectic := infinity_symplectic_sign T
  localW := (infinity_local_symplectic T).1
  localD := (infinity_local_symplectic T).2

/-! ## 2. 虚二次域选择、自扭排除、循环基变换与有限处温和性 -/

section ImaginaryQuadratic

variable {I : Type*} [Group I]

/-- 以惯性角色扭转四维局部参数：`(ρ ⊗ χ)(g) = χ(g) • ρ(g)`。 -/
def twistByChar (χ : I →* ℂˣ) (ρ : I →* Module.End ℂ (Fin 4 → ℂ)) :
    I →* Module.End ℂ (Fin 4 → ℂ) where
  toFun i := (χ i : ℂ) • ρ i
  map_one' := by simp
  map_mul' i j := by
    apply LinearMap.ext
    intro v
    rw [MonoidHom.map_mul, MonoidHom.map_mul, Module.End.mul_apply]
    change ((χ i * χ j : ℂˣ) : ℂ) • (ρ i) ((ρ j) v) =
      (((χ i : ℂ) • ρ i) * ((χ j : ℂ) • ρ j)) v
    rw [Module.End.mul_apply]
    simp only [LinearMap.smul_apply, map_smul, smul_smul, Units.val_mul]
    rw [mul_comm (χ j : ℂ) (χ i : ℂ)]

/-- 有限处参数在惯性群上平凡。 -/
def IsUnramified (ρ : I →* Module.End ℂ (Fin 4 → ℂ)) : Prop :=
  ∀ i, ρ i = 1

/-- 二次角色在惯性群上非平凡，即该处分歧。 -/
def IsRamifiedChar (χ : I →* ℂˣ) : Prop :=
  ∃ i, χ i ≠ 1

/-- 惯性平凡的四维局部参数不可能等于它自己的分歧二次扭转。 -/
theorem twist_ne_self_of_unramified_ramified
    (χ : I →* ℂˣ) (ρ : I →* Module.End ℂ (Fin 4 → ℂ))
    (hρ : IsUnramified ρ) (hχ : IsRamifiedChar χ) :
    twistByChar χ ρ ≠ ρ := by
  intro heq
  obtain ⟨i, hi⟩ := hχ
  have hval : (twistByChar χ ρ) i = ρ i := by rw [heq]
  let v : Fin 4 → ℂ := Pi.single 0 1
  have h2 : (twistByChar χ ρ i) v = (ρ i) v := by rw [hval]
  have h3 : (ρ i) v = v := by simp [hρ i, v]
  have h1 : (twistByChar χ ρ i) v = ((χ i : ℂ) • v) := by
    simp [twistByChar, hρ i]
  have hc : ((χ i : ℂ) • v) = v := by
    rw [h1] at h2
    exact h2.trans h3
  have h0 := congrFun hc 0
  simp [v, Pi.single] at h0
  have hunit : χ i = 1 := Units.ext (by simpa using h0)
  exact hi hunit

/-- 判别式 `D` 在素数 `q` 处分裂的算术条件（二次剩余）。 -/
def SplitsAtQ (q : ℕ) (D : ℤ) : Prop :=
  ∃ x : ℤ, (q : ℤ) ∣ x ^ 2 - D

/-- 论文 442--447 行的逐处虚二次域选择：判别式负、在指定素数 `q` 分裂，
并在另一个 Π 非分歧的素数处分歧（弱逼近输入）。 -/
structure ImaginaryQuadraticChoice (I : Type*) [Group I] where
  discriminant : ℤ
  discriminant_negative : discriminant < 0
  qPrime : ℕ
  hqPrime : Nat.Prime qPrime
  split : SplitsAtQ qPrime discriminant
  inertiaChar : I →* ℂˣ
  ramified : IsRamifiedChar inertiaChar
  secondLocalRep : I →* Module.End ℂ (Fin 4 → ℂ)
  second_unramified : IsUnramified secondLocalRep

namespace ImaginaryQuadraticChoice

variable (Q : ImaginaryQuadraticChoice I)

/-- 第二个素数处的二次惯性角色确实分歧。 -/
lemma char_ramified : IsRamifiedChar Q.inertiaChar :=
  Q.ramified

/-- 二次自扭不可能：在 Π 非分歧的第二个素数处，分歧二次扭转改变惯性作用。 -/
theorem no_self_twist :
    twistByChar Q.inertiaChar Q.secondLocalRep ≠ Q.secondLocalRep :=
  twist_ne_self_of_unramified_ramified Q.inertiaChar Q.secondLocalRep
    Q.second_unramified Q.char_ramified

/-- 弱逼近所选虚二次域的完整字段：负判别式、在指定素数 `q` 分裂、在第二处分歧，
且 Π 在该第二处非分歧。 -/
lemma field_properties :
    Q.discriminant < 0 ∧ Nat.Prime Q.qPrime ∧ SplitsAtQ Q.qPrime Q.discriminant ∧
      IsRamifiedChar Q.inertiaChar ∧ IsUnramified Q.secondLocalRep :=
  ⟨Q.discriminant_negative, Q.hqPrime, Q.split, Q.ramified, Q.second_unramified⟩

end ImaginaryQuadraticChoice

/-- AC 循环基变换、BCGP 分裂处局部一致与 Caraiani 推论 5.9 的显式接口：
排除自扭后循环基变换仍尖，分裂处局部参数不变，共轭自对偶且正则代数，
故该有限处温和。 -/
structure CyclicBaseChangeWitness (Q : ImaginaryQuadraticChoice I)
    (w d : ℤ) (RepBC LocalParam : Type*) where
  piBC : RepBC
  localParamBC : LocalParam
  localParamPi : LocalParam
  IsCuspidal : RepBC → Prop
  IsConjugateSelfDual : RepBC → Prop
  IsTempered : LocalParam → Prop
  ac_cuspidal :
    ¬ (twistByChar Q.inertiaChar Q.secondLocalRep = Q.secondLocalRep) →
      IsCuspidal piBC
  bcgp_local : IsCuspidal piBC → localParamBC = localParamPi
  conjugate_self_dual : IsConjugateSelfDual piBC
  caraini :
    IsCuspidal piBC → IsConjugateSelfDual piBC → RegularAlgebraicWeights w d →
      SplitsAtQ Q.qPrime Q.discriminant → localParamBC = localParamPi →
        IsTempered localParamPi

/-- 排除自扭后循环基变换尖，且分裂处局部参数与 Π_q 一致。 -/
theorem cyclic_baseChange_cuspidal {Q : ImaginaryQuadraticChoice I}
    {w d : ℤ} {RepBC LocalParam : Type*}
    (C : CyclicBaseChangeWitness Q w d RepBC LocalParam) :
    C.IsCuspidal C.piBC ∧ C.localParamBC = C.localParamPi := by
  have hno := Q.no_self_twist
  have hbc := C.ac_cuspidal hno
  exact ⟨hbc, C.bcgp_local hbc⟩

/-- 论文 442--454 行的有限处温和性：逐处选择虚二次域后，由 AC、BCGP、
权计算与 Caraiani 推论 5.9 得 `Π_q` 温和。 -/
theorem finite_tempered_of_cyclic_base_change {Q : ImaginaryQuadraticChoice I}
    {w d : ℤ} {RepBC LocalParam : Type*}
    (C : CyclicBaseChangeWitness Q w d RepBC LocalParam)
    (R : RegularAlgebraicWeights w d) :
    C.IsTempered C.localParamPi := by
  obtain ⟨hbc, hloc⟩ := cyclic_baseChange_cuspidal C
  exact C.caraini hbc C.conjugate_self_dual R Q.split hloc

/-- 对每个有限处独立选择虚二次域，得到全体有限处温和。 -/
theorem all_finite_places_tempered {Place RepBC LocalParam : Type*} {w d : ℤ}
    (R : RegularAlgebraicWeights w d)
    (Q : Place → ImaginaryQuadraticChoice I)
    (C : ∀ q : Place, CyclicBaseChangeWitness (Q q) w d RepBC LocalParam) :
    ∀ q : Place, (C q).IsTempered (C q).localParamPi := by
  intro q
  exact finite_tempered_of_cyclic_base_change (C q) R

end ImaginaryQuadratic

/-! ## 2b. Z07 球面局部成员接口 -/

section SphericalInduction

variable {A G : Type*} [CommRing A] [Group G]

/-- 局部球面主系列的 Z07 数据：抛物子群 `P`、特征标 `χ`、紧子群 `K`
连同 Iwasawa 分解 `G = P K`，且 `χ` 在 `K` 上平凡。 -/
structure SphericalLocalModel where
  P : Subgroup G
  χ : ↥P → A
  hχ : ∀ p q : ↥P, χ (p * q) = χ p * χ q
  K : Subgroup G
  hKP : K ≤ P
  hK : ∀ k : ↥K, χ ⟨k.1, hKP k.2⟩ = 1
  hiw : ∀ g : G, ∃ p : ↥P, ∃ k ∈ K, g = p.1 * k

lemma sphericalVector_is_K_invariant (M : SphericalLocalModel (A := A) (G := G)) :
    ∀ (k : G), k ∈ M.K →
      Harder.inducedRep M.P M.χ M.hχ k
          ⟨Harder.sphericalVector M.P M.χ, Harder.sphericalVector_mem M.hχ⟩ =
        ⟨Harder.sphericalVector M.P M.χ, Harder.sphericalVector_mem M.hχ⟩ := by
  intro k hk
  exact Harder.sphericalVector_invariant M.hχ M.hKP M.hK k hk

/-- Z07 的 Iwasawa 不变量定理：诱导表示的 `K`-不变量恰为球面向量的张成。 -/
theorem spherical_invariants_eq_span (M : SphericalLocalModel (A := A) (G := G)) :
    Harder.repInvariants ((Harder.inducedRep M.P M.χ M.hχ).comp M.K.subtype) =
      Submodule.span A
        {⟨Harder.sphericalVector M.P M.χ, Harder.sphericalVector_mem M.hχ⟩} :=
  Harder.repInvariants_induced M.hKP M.hK M.hiw

end SphericalInduction

/-! ## 3. 简单参数、GSpin_5 包与指定有限成员 -/

/-- 全局 GSpin_5 ≃ GSp_2 简单参数包系统的抽象接口。

`Place` 为有限处集合，`Param` 记录各处的局部参数，`LocalChoice` 为局部包成员，
`Inf` 为无穷离散系列类型。所有外部自守定理均在后继结构中以蕴涵传入。 -/
structure SimplePacketSystem (Place Param LocalChoice Member Inf : Type*) where
  parameterAt : Place → Param
  localHasParameter : Place → Param → LocalChoice → Prop
  finite : Member → Place → LocalChoice
  infinity : Member → Inf
  packet : Member → Prop
  globallyGeneric : Member → Prop
  cuspidal : Member → Prop
  isDiscreteSeries : Inf → Prop
  holomorphic : Inf
  otherDiscrete : Inf
  holomorphic_discrete : isDiscreteSeries holomorphic
  other_discrete : isDiscreteSeries otherDiscrete
  holomorphic_ne_other : holomorphic ≠ otherDiscrete
  infinityTempered : Inf → Prop
  holomorphic_tempered : infinityTempered holomorphic
  temperedFinite : Place → LocalChoice → Prop
  sphericalLocal : Place → LocalChoice
  genericLocal : Place → LocalChoice
  isUnramified : Place → Prop
  isAuxiliary : Place → Prop
  place_partition : ∀ v : Place, isUnramified v ∨ isAuxiliary v
  spherical_tempered : ∀ v : Place, temperedFinite v (sphericalLocal v)
  generic_tempered : ∀ v : Place, temperedFinite v (genericLocal v)
  samePacket : LocalChoice → LocalChoice → Prop
  packet_tempered : ∀ m : Member, packet m →
    ∀ v : Place, temperedFinite v (finite m v)
  packet_hasParameter : ∀ m : Member, packet m →
    ∀ v : Place, localHasParameter v (parameterAt v) (finite m v)

/-- 指定的有限成员：在非分歧处取球面成员，在辅助处取 generic 成员，
且各处都是同一局部参数下的成员。 -/
structure SpecifiedFiniteTarget {Place Param LocalChoice Member Inf : Type*}
    (S : SimplePacketSystem Place Param LocalChoice Member Inf) where
  finite : Place → LocalChoice
  hasParameter : ∀ v : Place,
    S.localHasParameter v (S.parameterAt v) (finite v)
  spherical_at_unramified :
    ∀ v : Place, S.isUnramified v → finite v = S.sphericalLocal v
  generic_at_auxiliary :
    ∀ v : Place, S.isAuxiliary v → finite v = S.genericLocal v

lemma SpecifiedFiniteTarget.tempered {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    (T : SpecifiedFiniteTarget S) (v : Place) :
    S.temperedFinite v (T.finite v) := by
  rcases S.place_partition v with h | h
  · rw [T.spherical_at_unramified v h]
    exact S.spherical_tempered v
  · rw [T.generic_at_auxiliary v h]
    exact S.generic_tempered v

/-- 简单参数 `Π[1]` 的两项已核实性质：辛型符号结果与模中心分量群平凡。 -/
structure SimpleParameter (P : InfinityParameter) (CompGrp : Type*) where
  signResult : SymplecticSignResult P
  component_subsingleton : Subsingleton CompGrp

/-- GSpLL、Gan--Takeda 内窥包一致性与重数公式的显式上游接口。 -/
structure GSpin5PacketInputs {Place Param LocalChoice Member Inf : Type*}
    (S : SimplePacketSystem Place Param LocalChoice Member Inf)
    (PInf : InfinityParameter) (CompGrp : Type*) where
  extSquarePoleOrder : ℕ
  pole_of_symplectic :
    ∀ (P : SimpleParameter PInf CompGrp),
      P.signResult.theory.globalSign = BilinearSign.symplectic →
      Subsingleton CompGrp → 0 < extSquarePoleOrder
  gspll :
    0 < extSquarePoleOrder →
      ∃ m : Member, S.packet m ∧ S.globallyGeneric m ∧ S.cuspidal m
  ganTakeda :
    ∀ (v : Place) (l₁ l₂ : LocalChoice),
      S.temperedFinite v l₁ → S.temperedFinite v l₂ →
        S.localHasParameter v (S.parameterAt v) l₁ →
          S.localHasParameter v (S.parameterAt v) l₂ →
            S.samePacket l₁ l₂
  multiplicityFormula :
    ∀ (base : Member) (targetFinite : Place → LocalChoice) (inf : Inf),
      S.packet base →
      (∀ v : Place, S.samePacket (S.finite base v) (targetFinite v)) →
      S.isDiscreteSeries inf →
      ∃! m : Member,
        S.packet m ∧ S.finite m = targetFinite ∧ S.infinity m = inf

/-- 论文 456--471 行：由简单参数包取得指定有限成员（给定无穷离散系列）。
先用 GSpLL 取得一个整体 generic 尖成员，再在有限处由 Gan--Takeda 比较局部包，
最后用重数公式固定球面/辅助有限分量与无穷离散系列。 -/
theorem exists_specified_finite_member
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {PInf : InfinityParameter} {CompGrp : Type*}
    (U : GSpin5PacketInputs S PInf CompGrp) (P : SimpleParameter PInf CompGrp)
    (T : SpecifiedFiniteTarget S) (inf : Inf) (hinf : S.isDiscreteSeries inf) :
    ∃! m : Member, S.packet m ∧ S.finite m = T.finite ∧ S.infinity m = inf := by
  have hpole := U.pole_of_symplectic P P.signResult.symplectic P.component_subsingleton
  obtain ⟨base, hbaseP, _, _⟩ := U.gspll hpole
  have hsame : ∀ v : Place, S.samePacket (S.finite base v) (T.finite v) := by
    intro v
    exact U.ganTakeda v (S.finite base v) (T.finite v)
      (S.packet_tempered base hbaseP v) (T.tempered v)
      (S.packet_hasParameter base hbaseP v) (T.hasParameter v)
  exact U.multiplicityFormula base T.finite inf hbaseP hsame hinf

/-- 指定有限分量下，两种无穷离散系列都出现且各具唯一重数（论文 467--475 行）。 -/
theorem both_discrete_series_occur
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {PInf : InfinityParameter} {CompGrp : Type*}
    (U : GSpin5PacketInputs S PInf CompGrp) (P : SimpleParameter PInf CompGrp)
    (T : SpecifiedFiniteTarget S) :
    (∃! m : Member,
        S.packet m ∧ S.finite m = T.finite ∧ S.infinity m = S.holomorphic) ∧
      (∃! m : Member,
        S.packet m ∧ S.finite m = T.finite ∧ S.infinity m = S.otherDiscrete) :=
  ⟨exists_specified_finite_member U P T S.holomorphic S.holomorphic_discrete,
    exists_specified_finite_member U P T S.otherDiscrete S.other_discrete⟩

/-- 两个不同无穷离散系列对应的成员互不相同。 -/
lemma discrete_series_members_distinct
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {m₁ m₂ : Member}
    (h₁ : S.infinity m₁ = S.holomorphic)
    (h₂ : S.infinity m₂ = S.otherDiscrete) :
    m₁ ≠ m₂ := by
  intro hEq
  apply S.holomorphic_ne_other
  rw [← h₁, ← h₂, hEq]
/-! ## 4. 全纯离散系列、最低权与尖性 -/

/-- Wallach 定理 4.3：若无穷处局部成员温和，则对应的整体自守表示尖。 -/
structure WallachTheorem {Place Param LocalChoice Member Inf : Type*}
    (S : SimplePacketSystem Place Param LocalChoice Member Inf) where
  cuspidal_of_tempered_infinity :
    ∀ m : Member, S.packet m →
      S.infinityTempered (S.infinity m) → S.cuspidal m

/-- 论文 457--478 行：在指定有限成员上取全纯离散系列，由 Wallach 定理得尖；
该成员在相同有限分量与全纯无穷分量下唯一。 -/
theorem holomorphic_member_cuspidal
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {PInf : InfinityParameter} {CompGrp : Type*}
    (U : GSpin5PacketInputs S PInf CompGrp) (P : SimpleParameter PInf CompGrp)
    (T : SpecifiedFiniteTarget S) (W : WallachTheorem S) :
    ∃! m : Member,
      S.packet m ∧ S.finite m = T.finite ∧
        S.infinity m = S.holomorphic ∧ S.cuspidal m := by
  obtain ⟨m, hm, huniq⟩ :=
    exists_specified_finite_member U P T S.holomorphic S.holomorphic_discrete
  have hcus : S.cuspidal m :=
    W.cuspidal_of_tempered_infinity m hm.1 (by
      rw [hm.2.2]
      exact S.holomorphic_tempered)
  refine ⟨m, ⟨hm.1, hm.2.1, hm.2.2, hcus⟩, ?_⟩
  intro y hy
  exact huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩

/-- 选定的全纯尖成员数据，供下游 `W27`/`Z35` 直接引用。 -/
structure HolomorphicSelection {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    (T : SpecifiedFiniteTarget S) where
  member : Member
  packet : S.packet member
  finite_eq : S.finite member = T.finite
  infinity_eq : S.infinity member = S.holomorphic
  cuspidal : S.cuspidal member

theorem exists_holomorphic_selection
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {PInf : InfinityParameter} {CompGrp : Type*}
    (U : GSpin5PacketInputs S PInf CompGrp) (P : SimpleParameter PInf CompGrp)
    (T : SpecifiedFiniteTarget S) (W : WallachTheorem S) :
    Nonempty (HolomorphicSelection (S := S) T) := by
  obtain ⟨m, hm, _⟩ := holomorphic_member_cuspidal U P T W
  exact ⟨{
    member := m
    packet := hm.1
    finite_eq := hm.2.1
    infinity_eq := hm.2.2.1
    cuspidal := hm.2.2.2
  }⟩

/-- 论文 474--475 行：全纯成员 Harish--Chandra 参数 `(b,a)` 与最低权
`(b+1,a+2)=(j+k,k)` 的计算，同时给出该成员的存在唯一与尖性。 -/
theorem holomorphic_parameters_and_cuspidality
    {n t : ℤ} (h : WeightBounds n t)
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {PInf : InfinityParameter} {CompGrp : Type*}
    (U : GSpin5PacketInputs S PInf CompGrp) (P : SimpleParameter PInf CompGrp)
    (T : SpecifiedFiniteTarget S) (W : WallachTheorem S) :
    harishChandraParam (WeightBounds.w n t)
        (WeightBounds.b n t - WeightBounds.a n t) =
        (WeightBounds.b n t, WeightBounds.a n t) ∧
      holomorphicLowestWeight (WeightBounds.a n t) (WeightBounds.b n t) =
        (WeightBounds.j n t + WeightBounds.k n t, WeightBounds.k n t) ∧
      ∃! m : Member,
        S.packet m ∧ S.finite m = T.finite ∧
          S.infinity m = S.holomorphic ∧ S.cuspidal m :=
  ⟨harishChandra_eq_ba h, holomorphicLowestWeight_eq_jk h,
    holomorphic_member_cuspidal U P T W⟩

/-! ## 5. 一级与辅助层转移的分开及附随表示比较 -/

/-- 转移路线标签：一级全层 ChL 与辅助层循环基变换/简单参数包严格分开。 -/
inductive TransferRegime where
  | levelOne
  | auxiliary
  deriving DecidableEq

/-- ChL 第 IX 章命题 1.4(ii),(iii) 对应的四维权集 `{±w/2, ±d/2}`。 -/
def levelOneGL4Weights (w d : ℤ) : Finset ℚ :=
  {((w : ℚ) / 2), -((w : ℚ) / 2), ((d : ℚ) / 2), -((d : ℚ) / 2)}

/-- 一级全层转移的显式接口：ChL 权集、偶正 `j` 与 `k ≥ 3` 给出双射，
全级尖形式在其上转移为尖。 -/
structure LevelOneSpinTransfer (Source Target : Type*)
    (w d j k : ℤ) where
  transfer : Source → Target
  targetCuspidal : Target → Prop
  weightSet : Finset ℚ
  weightSet_eq : weightSet = levelOneGL4Weights w d
  chL_bijection_of_weights :
    weightSet = levelOneGL4Weights w d → Even j → 0 < j → 3 ≤ k →
      Function.Bijective transfer
  cuspidal_of_chL :
    Function.Bijective transfer → ∀ s : Source, targetCuspidal (transfer s)

/-- 一级转移：权范围自动给出 `j` 偶正、`k ≥ 3`，故 ChL 双射适用且输出尖。 -/
theorem levelOne_transfer_cuspidal {Source Target : Type*} {n t : ℤ}
    (h : WeightBounds n t)
    (L : LevelOneSpinTransfer Source Target
      (WeightBounds.w n t)
      (WeightBounds.b n t - WeightBounds.a n t)
      (WeightBounds.j n t) (WeightBounds.k n t))
    (s : Source) :
    L.targetCuspidal (L.transfer s) := by
  have hjpos : 0 < WeightBounds.j n t := by
    have hj := h.j_ge_two
    omega
  have hbij := L.chL_bijection_of_weights L.weightSet_eq h.j_even hjpos h.k_ge_three
  exact L.cuspidal_of_chL hbij s

/-- 带路线标签的转移输出，使一级与辅助层结果不混用。 -/
structure TaggedTransferOutput (Target : Type*) (IsCuspidal : Target → Prop) where
  regime : TransferRegime
  target : Target
  cuspidal_h : IsCuspidal target

def levelOneRouteOutput {Source Target : Type*} {n t : ℤ}
    (h : WeightBounds n t)
    (L : LevelOneSpinTransfer Source Target
      (WeightBounds.w n t)
      (WeightBounds.b n t - WeightBounds.a n t)
      (WeightBounds.j n t) (WeightBounds.k n t))
    (s : Source) : TaggedTransferOutput Target L.targetCuspidal where
  regime := TransferRegime.levelOne
  target := L.transfer s
  cuspidal_h := levelOne_transfer_cuspidal h L s

/-- 辅助层转移输出：保留指定的球面/辅助有限分量，取全纯离散系列并为尖。 -/
structure AuxiliaryRouteOutput {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    (T : SpecifiedFiniteTarget S) where
  regime : TransferRegime
  regime_eq : regime = TransferRegime.auxiliary
  member : Member
  packet : S.packet member
  finite_eq : S.finite member = T.finite
  infinity_eq : S.infinity member = S.holomorphic
  cuspidal : S.cuspidal member

/-- 辅助层路线存在：所用工具是循环基变换、简单参数包、Gan--Takeda 与重数公式，
不调用一级 ChL 双射。 -/
theorem exists_auxiliary_route_output
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {PInf : InfinityParameter} {CompGrp : Type*}
    (U : GSpin5PacketInputs S PInf CompGrp) (P : SimpleParameter PInf CompGrp)
    (T : SpecifiedFiniteTarget S) (W : WallachTheorem S) :
    Nonempty (AuxiliaryRouteOutput T) := by
  obtain ⟨m, hm, _⟩ := holomorphic_member_cuspidal U P T W
  exact ⟨{
    regime := TransferRegime.auxiliary
    regime_eq := rfl
    member := m
    packet := hm.1
    finite_eq := hm.2.1
    infinity_eq := hm.2.2.1
    cuspidal := hm.2.2.2
  }⟩

/-- 两条路线在标签上严格分离：一级输出永不被标为辅助层输出。 -/
lemma levelOne_route_regime_ne_auxiliary
    {Source Target : Type*} {n t : ℤ} (h : WeightBounds n t)
    (L : LevelOneSpinTransfer Source Target
      (WeightBounds.w n t)
      (WeightBounds.b n t - WeightBounds.a n t)
      (WeightBounds.j n t) (WeightBounds.k n t))
    (s : Source)
    {Place Param LocalChoice Member Inf : Type*}
    {S : SimplePacketSystem Place Param LocalChoice Member Inf}
    {T : SpecifiedFiniteTarget S} (A : AuxiliaryRouteOutput T) :
    (levelOneRouteOutput h L s).regime ≠ A.regime := by
  change TransferRegime.levelOne ≠ A.regime
  rw [A.regime_eq]
  decide

/-! ### Z04 `Upstream.GLn` 附随表示比较 -/

section AttachedRepresentationComparison

variable {F : Type*} [Field F] [NumberField F]
variable {G E : Type*} [Group G] [Field E]

/-- 一个几何/等压自守族与 Z04 `Matching`、相容性、自动性的共同数据。 -/
structure AttachedGLnFamily
    (LP : Upstream.GLn.LocalPredicates F G E)
    (FP : Upstream.GLn.FieldPredicates F G E)
    (rho : Upstream.GLn.Rep G E 4)
    (psi : Upstream.GLn.Fam F 4) where
  isobaric : FP.Isobaric psi
  geometric : FP.Geometric rho
  matching : FP.Matching rho psi
  automorphic : Upstream.GLn.IsAutomorphic LP FP rho psi
  irreducible : Upstream.GLn.IsIrreducible rho

/-- Z04 `unique_nonzero_cuspidal_member` 的包装：从不可约几何表示的自动性
取得唯一的尖成员及其匹配族和局部相容性。 -/
structure AttachedCuspidalWitness
    (LP : Upstream.GLn.LocalPredicates F G E)
    (FP : Upstream.GLn.FieldPredicates F G E)
    (rho : Upstream.GLn.Rep G E 4)
    (psi : Upstream.GLn.Fam F 4) where
  sourceIsobaric : FP.Isobaric psi
  sourceMatching : FP.Matching rho psi
  s : ℕ
  d : Fin s → ℕ
  e : (Σ i, Fin (d i)) ≃ Fin 4
  τ : ∀ i, Upstream.GLn.Rep G E (d i)
  i0 : Fin s
  pieces : Upstream.GLn.HasPieces e rho τ
  dim_pos : 0 < d i0
  others_zero : ∀ j : Fin s, j ≠ i0 → d j = 0
  dim_eq : d i0 = 4
  irreducible : Upstream.GLn.IsIrreducible (τ i0)
  semisimple : Upstream.GLn.IsSemisimple (τ i0)
  pure : ∃ w : ℤ, FP.IsPure (τ i0) w
  equivalent : Upstream.GLn.IsEquivalent rho (τ i0)
  factor : Upstream.GLn.IsFactorOf rho (τ i0)
  cuspidalRep : Upstream.GLn.AutomorphicRep F (d i0)
  family : Upstream.GLn.Fam F (d i0)
  cuspidal : cuspidalRep.cuspidal
  isRec : cuspidalRep.isRec family
  matching : FP.Matching (τ i0) family
  compatible : Upstream.GLn.IsCompatible LP FP (τ i0) family

theorem exists_attached_cuspidal_witness
    {LP : Upstream.GLn.LocalPredicates F G E}
    {FP : Upstream.GLn.FieldPredicates F G E}
    {rho : Upstream.GLn.Rep G E 4}
    {psi : Upstream.GLn.Fam F 4}
    (D : AttachedGLnFamily LP FP rho psi) :
    Nonempty (AttachedCuspidalWitness LP FP rho psi) := by
  obtain ⟨s, d, e, τ, i0, hpieces, hpos, hzero, hdeq, hirr, hss, hpure,
    heq, hfac, π, χ, hcus, hrec, hmatch, hcompat⟩ :=
    Upstream.GLn.unique_nonzero_cuspidal_member D.automorphic D.irreducible
  exact ⟨{
    sourceIsobaric := D.isobaric
    sourceMatching := D.matching
    s := s
    d := d
    e := e
    τ := τ
    i0 := i0
    pieces := hpieces
    dim_pos := hpos
    others_zero := hzero
    dim_eq := hdeq
    irreducible := hirr
    semisimple := hss
    pure := hpure
    equivalent := heq
    factor := hfac
    cuspidalRep := π
    family := χ
    cuspidal := hcus
    isRec := hrec
    matching := hmatch
    compatible := hcompat
  }⟩

/-- 一级与辅助层分别给出匹配到同一个 `rho` 的附随族，此结构分开记录两条路线。 -/
structure TransferAttachedComparison
    (LP : Upstream.GLn.LocalPredicates F G E)
    (FP : Upstream.GLn.FieldPredicates F G E)
    (rho : Upstream.GLn.Rep G E 4)
    (psiLevelOne psiAuxiliary : Upstream.GLn.Fam F 4) where
  geometricTheory : Upstream.GLn.GeometricRepresentations FP
  levelOne : AttachedGLnFamily LP FP rho psiLevelOne
  auxiliary : AttachedGLnFamily LP FP rho psiAuxiliary

/-- 论文 477--488 行：两条路线的附随族经 Z04 几何互反的唯一匹配族比较：
它们都 `Iso` 到同一个规范等压族；同时每条路线都有 Z04 单尖成员见证。 -/
theorem compare_levelOne_auxiliary_attached
    {LP : Upstream.GLn.LocalPredicates F G E}
    {FP : Upstream.GLn.FieldPredicates F G E}
    {rho : Upstream.GLn.Rep G E 4}
    {psiLevelOne psiAuxiliary : Upstream.GLn.Fam F 4}
    (C : TransferAttachedComparison LP FP rho psiLevelOne psiAuxiliary) :
    ∃ psi : Upstream.GLn.Fam F 4,
      FP.Isobaric psi ∧ FP.Algebraic psi ∧ FP.Matching rho psi ∧
      (∀ psi', FP.Isobaric psi' →
        (FP.Matching rho psi' ↔ FP.Iso psi psi')) ∧
      FP.Iso psi psiLevelOne ∧ FP.Iso psi psiAuxiliary ∧
      Nonempty (AttachedCuspidalWitness LP FP rho psiLevelOne) ∧
      Nonempty (AttachedCuspidalWitness LP FP rho psiAuxiliary) := by
  obtain ⟨psi, hiso, halg, hmatch, huniq, _⟩ :=
    Upstream.GLn.geometric_representation_data C.geometricTheory C.levelOne.geometric
  have hIsoL : FP.Iso psi psiLevelOne :=
    (huniq psiLevelOne C.levelOne.isobaric).mp C.levelOne.matching
  have hIsoA : FP.Iso psi psiAuxiliary :=
    (huniq psiAuxiliary C.auxiliary.isobaric).mp C.auxiliary.matching
  exact ⟨psi, hiso, halg, hmatch, huniq, hIsoL, hIsoA,
    exists_attached_cuspidal_witness C.levelOne,
    exists_attached_cuspidal_witness C.auxiliary⟩

/-- Chebotarev--Brauer--Nesbitt 的半单表示比较接口：几乎处处 Frobenius
特征多项式相同即给出四维表示的等价。 -/
structure FrobeniusPolynomialComparison (Place : Type*) where
  rho₁ : Upstream.GLn.Rep G E 4
  rho₂ : Upstream.GLn.Rep G E 4
  semisimple₁ : Upstream.GLn.IsSemisimple rho₁
  semisimple₂ : Upstream.GLn.IsSemisimple rho₂
  bad : Set Place
  bad_finite : bad.Finite
  frob : Place → G
  charpoly_agree :
    ∀ v : Place, v ∉ bad →
      ((rho₁ (frob v)).val).charpoly = ((rho₂ (frob v)).val).charpoly
  chebotarevBrauerNesbitt :
    Upstream.GLn.IsSemisimple rho₁ → Upstream.GLn.IsSemisimple rho₂ →
      (∀ v : Place, v ∉ bad →
        ((rho₁ (frob v)).val).charpoly = ((rho₂ (frob v)).val).charpoly) →
        Upstream.GLn.IsEquivalent rho₁ rho₂

/-- 论文 477--478 行：由好素数处的特征多项式比较和 CBN 得附随表示等价。 -/
theorem cbn_attached_representations_equivalent
    {Place : Type*}
    (C : FrobeniusPolynomialComparison (G := G) (E := E) Place) :
    Upstream.GLn.IsEquivalent C.rho₁ C.rho₂ :=
  C.chebotarevBrauerNesbitt C.semisimple₁ C.semisimple₂ C.charpoly_agree

end AttachedRepresentationComparison

end Harder.Transfer.Packet
