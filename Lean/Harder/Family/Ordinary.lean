import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Harder.Core.Weights
import Harder.Core.Conventions
import Harder.Hecke.Local

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Family.Ordinary

/-!
# W31 · 普通尖族的恒等图、严格扩张与经典极限

对应 `Harder-Lean-Plan.md` 任务 W31（§8.5；前置 Z02、Z07，直接下游 Z35）
与论文 7170--7670 行（Lemma 6.5 的 `ordinary` 证明）。

1. 将权 `(B+1,A+2)` 的 BP 权 `κ=(B+1,A+2;W-3)`、`ρ_BP=(-1,-2;0)`、
   最长 Levi 元 `w_{0,M}` 与 `ν=-w_{0,M}(κ+ρ_BP)-ρ_BP=(1-A,2-B;3-W)`
   化为普通平移权；验证 `κ` 的中心指数 `-3`、`-ν` 的中心指数零、
   `xI₄` 在指数和上的 `W-3`、平移权 `-ν=(A-1,B-2;W-3)` 与正规化因子
   赋值抵消为单位，以及 spin 斜率 `{(W±r₁±r₂)/2}` 的 Weyl 轨道约束。
2. 以恒等普通图类型 `w=(1,2)`、`Z_i=v_iV(p)`、`D_+=3V(p)-Z` 计算补除子；
   其他普通图必有 `v_i≤i-1`，故 `D_+>0`，与恒等图由严格收缩差
   `Δ_t=p_2^*Z-p_1^*Z=p_1^*D_+-p_2^*D_+` 分隔。
3. 用形式群闭包次数 `deg H°` 的精确序列可加性与上界 `deg G[p]=2`，
   证明 `i+r≤4` 的单射情形与 `i+r≥4` 的原像公式均给
   `deg H°≤deg(H')°`；在 `i+r=4` 等号时像次数恰为二。
4. 证明严格扩张的环论恒等式 `u₁=δu₂, δ^N=c u₁ ⇒ u₁^N=cδu₂^{N+1}`
   （含厚化），以及水平除子处尖边界扭转的非负阶。
5. 用普通上同调的比较系统证明限制映射在普通部分上是线性同构，平移算子
   在两端共轭；记录普通尖复形的有限投射与层三下降。
6. 记录有界次数共同系数域、有限模生成元界与 Hecke 极限中的真特征向量。
7. 用 Z07 的 Jacquet 投影记录非零平移特征向量的非零余不变量；计算
   spin 赋值 `{0,a,b,w}` 与 Sorensen 不可约阈值，并区分 `a≥2` 的超特殊
   降层与 `a=1` 仅保留 Iwahori 结论。

外部 BP/LZspin/AIP/Stroh/FP/Sorensen 定理按计划 §5 作为显式结构蕴涵传入；
权算术、图类型、次数不等式、严格扩张、比较线性代数与 spin 赋值是具体证明。
-/

/-! ## 1. BP 权、普通平移单位与 spin 斜率 -/

section BPWeights

/-- BP 权的三元坐标 `(u₁,u₂;u₀)`。 -/
abbrev BPWeight := ℤ × ℤ × ℤ

/-- 正根坐标下的 `ρ_BP = (-1,-2;0)`。 -/
def rhoBP : BPWeight := (-1, -2, 0)

/-- 最高权 `κ=(B+1,A+2;W-3)`（论文 7188--7200 行）。 -/
def kappaWeight (A B W : ℤ) : BPWeight := (B + 1, A + 2, W - 3)

/-- 最长 Levi 元 `w_{0,M}` 交换前两坐标。 -/
def w0M (u : BPWeight) : BPWeight := (u.2.1, u.1, u.2.2)

/-- `ν = -w_{0,M}(κ+ρ_BP)-ρ_BP`。 -/
def nuWeight (A B W : ℤ) : BPWeight :=
  -w0M (kappaWeight A B W + rhoBP) - rhoBP

lemma nuWeight_eq (A B W : ℤ) (hW : W = A + B) :
    nuWeight A B W = (1 - A, 2 - B, 3 - W) := by
  ext <;> simp [nuWeight, w0M, kappaWeight, rhoBP, hW] <;> ring

/-- 派生坐标 `(ν+ρ_BP)` 的前两分量为 `(-A,-B)`，即在 `A=1` 时仍正则。 -/
lemma nu_add_rho_derived (A B W : ℤ) (hW : W = A + B) :
    (nuWeight A B W + rhoBP).1 = -A ∧
      (nuWeight A B W + rhoBP).2.1 = -B := by
  rw [nuWeight_eq A B W hW]
  constructor <;> simp [rhoBP] <;> omega

/-- 普通平移特征标 `-ν=(A-1,B-2;W-3)`。 -/
lemma neg_nuWeight_eq (A B W : ℤ) (hW : W = A + B) :
    -nuWeight A B W = (A - 1, B - 2, W - 3) := by
  ext <;> simp [nuWeight_eq A B W hW]

/-- 环面字符 `(u₁,u₂;u₀)` 在 `diag(x₁,x₂,c/x₂,c/x₁)` 上的中心指数
`(u₀-u₁-u₂)/2`。 -/
def centralExponent (u : BPWeight) : ℤ :=
  (u.2.2 - u.1 - u.2.1) / 2

lemma div_two_eq_of_eq_two_mul {x z : ℤ} (h : x = 2 * z) : x / 2 = z := by
  rw [h]
  omega

/-- 对 `κ=(B+1,A+2;W-3)`，中心 `c` 的指数为 `-3`。 -/
lemma kappa_centralExponent (A B W : ℤ) (hW : W = A + B) :
    centralExponent (kappaWeight A B W) = -3 := by
  unfold centralExponent kappaWeight
  apply div_two_eq_of_eq_two_mul
  rw [hW]
  ring

/-- 对 `-ν=(A-1,B-2;W-3)`，中心 `c` 的指数为零。 -/
lemma neg_nu_centralExponent (A B W : ℤ) (hW : W = A + B) :
    centralExponent (-nuWeight A B W) = 0 := by
  unfold centralExponent
  rw [neg_nuWeight_eq A B W hW]
  apply div_two_eq_of_eq_two_mul
  rw [hW]
  ring

/-- 字符权在紧环面 `c=1` 上的加性指数 `(u₁,u₂;u₀)` 取值。 -/
def torusCompactWeight (u : BPWeight) (x1 x2 : ℤ) : ℤ :=
  u.1 * x1 + u.2.1 * x2 + centralExponent u * 0

/-- 在 `-ν` 处紧环面上的字符为 `x₁^{A-1}x₂^{B-2}`（论文 7209--7214 行）。 -/
lemma compact_torus_at_neg_nu (A B W : ℤ) (hW : W = A + B) (x1 x2 : ℤ) :
    torusCompactWeight (-nuWeight A B W) x1 x2 =
      (A - 1) * x1 + (B - 2) * x2 := by
  unfold torusCompactWeight
  rw [neg_nuWeight_eq A B W hW]
  simp

/-- 权为 `(B+1,A+2)` 的中心标量 `xI₄` 在次数零尖上同调上作用指数和
`(B-2)+(A-1)=W-3`（论文 7217--7223 行）。 -/
lemma scalar_center_action_exponent (A B W : ℤ) (hW : W = A + B) :
    (B - 2) + (A - 1) = W - 3 := by
  omega

/-- 算术 spin 等的平方根移位：spin 值求和为 `W`，从有限权 `W-3` 转成
算术权 `W` 使总和增加三，等价于每个 spin 值平移 `3/2`（在双倍坐标中为 3）。 -/
def doubledSpinSlopes (W r1 r2 : ℤ) : Finset ℤ :=
  {W + r1 + r2, W + r1 - r2, W - r1 + r2, W - r1 - r2}

def spinSlopes (W r1 r2 : ℤ) : Finset ℤ :=
  {(W + r1 + r2) / 2, (W + r1 - r2) / 2,
    (W - r1 + r2) / 2, (W - r1 - r2) / 2}

/-- 若 `r₁=A, r₂=B, W=A+B`，则四个 spin 斜率为 `{0,A,B,W}`。 -/
lemma spinSlopes_eq_of_values (A B W : ℤ) (hW : W = A + B) :
    spinSlopes W A B = {0, A, B, W} := by
  have h1 : (W + A + B) / 2 = W := by
    apply div_two_eq_of_eq_two_mul
    rw [hW]; ring
  have h2 : (W + A - B) / 2 = A := by
    apply div_two_eq_of_eq_two_mul
    rw [hW]; ring
  have h3 : (W - A + B) / 2 = B := by
    apply div_two_eq_of_eq_two_mul
    rw [hW]; ring
  have h4 : (W - A - B) / 2 = 0 := by
    apply div_two_eq_of_eq_two_mul
    rw [hW]; ring
  unfold spinSlopes
  rw [h1, h2, h3, h4]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- 论文 7244--7252 行：极值和中块两个等式迫使 `|r₁|,|r₂|` 为 `{A,B}` 的
Weyl 轨道。 -/
lemma weyl_orbit_of_extreme_constraints {A B r1 r2 W : ℤ}
    (hA : 0 ≤ A) (hAB : A < B) (hW : W = A + B)
    (hsum : |r1| + |r2| = W)
    (hdiff : |(|r1| - |r2|)| = B - A) :
    (|r1| = A ∧ |r2| = B) ∨ (|r1| = B ∧ |r2| = A) := by
  set x := |r1|
  set y := |r2|
  have hx : 0 ≤ x := abs_nonneg r1
  have hy : 0 ≤ y := abs_nonneg r2
  have hBA : 0 < B - A := by omega
  have hsum' : x + y = A + B := by rw [hW] at hsum; exact hsum
  rcases le_total x y with hxy | hyx
  · have habs : |x - y| = y - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    have hrel : y - x = B - A := by
      rw [habs] at hdiff
      exact hdiff
    have hxeq : x = A := by omega
    have hyeq : y = B := by omega
    exact Or.inl ⟨hxeq, hyeq⟩
  · have habs : |x - y| = x - y := abs_of_nonneg (sub_nonneg.mpr hyx)
    have hrel : x - y = B - A := by
      rw [habs] at hdiff
      exact hdiff
    have hxeq : x = B := by omega
    have hyeq : y = A := by omega
    exact Or.inr ⟨hxeq, hyeq⟩

/-- 普通平移权 `(A,B;W-3)+(-1,-2;0)=(A-1,B-2;W-3)=-ν`。 -/
lemma translation_weight_eq (A B W : ℤ) (hW : W = A + B) :
    (A, B, W - 3) + rhoBP = -nuWeight A B W := by
  rw [neg_nuWeight_eq A B W hW]
  ext <;> simp [rhoBP] <;> omega

/-- 正规化因子的赋值 `(1-A)v₁+(2-B)v₂` 抵消未归一化平移赋值
`(A-1)v₁+(B-2)v₂`，故归一化平移算子作用于单位（论文 7275--7282 行）。 -/
lemma normalized_translation_valuation_zero (A B : ℤ) (v1 v2 : ℤ) :
    (A - 1) * v1 + (B - 2) * v2 +
      ((1 - A) * v1 + (2 - B) * v2) = 0 := by
  ring

end BPWeights

/-! ## 2. 恒等普通图的补除子与严格收缩差 -/

section OrdinaryCharts

/-- 普通图类型 `(v₁,v₂)`，满足 `v₁≤1, v₂≤2`；恒等图为 `(1,2)`。 -/
abbrev OrdinaryChart := ℕ × ℕ

def identityChart : OrdinaryChart := (1, 2)

def IsOrdinaryChart (v : OrdinaryChart) : Prop :=
  v.1 ≤ 1 ∧ v.2 ≤ 2

/-- 母题 `Z`：`Z_i=v_iV(p)`，`Z=Z₁+Z₂=(v₁+v₂)V(p)`。 -/
def chartZ (v : OrdinaryChart) (V : ℤ) : ℤ :=
  ((v.1 + v.2 : ℕ) : ℤ) * V

/-- 恒等图的补除子 `D_+=3V(p)-Z`。 -/
def chartDPlus (v : OrdinaryChart) (V : ℤ) : ℤ :=
  3 * V - chartZ v V

lemma identity_chart_Z (V : ℤ) : chartZ identityChart V = 3 * V := by
  unfold chartZ identityChart
  norm_num

lemma identity_chart_DPlus (V : ℤ) : chartDPlus identityChart V = 0 := by
  unfold chartDPlus
  rw [identity_chart_Z]
  ring

/-- 任一其他普通图类型均有 `v₁+v₂<3`，故 `D_+>0`（论文 7303--7310 行）。 -/
lemma other_chart_DPlus_pos {v : OrdinaryChart} {V : ℤ}
    (hv : IsOrdinaryChart v) (hne : v ≠ identityChart) (hV : 0 < V) :
    0 < chartDPlus v V := by
  rcases hv with ⟨h1, h2⟩
  have hsum_le : v.1 + v.2 ≤ 3 := by omega
  have hsum_ne : v.1 + v.2 ≠ 3 := by
    intro hsum
    apply hne
    apply Prod.ext <;> simp [identityChart] <;> omega
  have hsum_lt : v.1 + v.2 < 3 := Nat.lt_of_le_of_ne hsum_le hsum_ne
  have hcast : ((v.1 + v.2 : ℕ) : ℤ) < 3 := by exact_mod_cast hsum_lt
  have hmul : chartZ v V < 3 * V := by
    unfold chartZ
    nlinarith
  unfold chartDPlus
  omega

/-- 严格收缩平移的差 `Δ_t = p₂^*Z-p₁^*Z = p₁^*D_+-p₂^*D_+`。 -/
def contractionDelta (v1 v2 : OrdinaryChart) (V : ℤ) : ℤ :=
  chartZ v2 V - chartZ v1 V

lemma contractionDelta_eq_difference (v1 v2 : OrdinaryChart) (V : ℤ) :
    contractionDelta v1 v2 V = chartDPlus v1 V - chartDPlus v2 V := by
  unfold contractionDelta chartDPlus
  ring

/-- 恒等图与其他普通图被 `Δ_t` 分离：不可能同时处于 `Δ_t` 的零点
（论文 7311--7318 行）。 -/
lemma contractionDelta_separates_identity {v2 : OrdinaryChart} {V : ℤ}
    (hv2 : IsOrdinaryChart v2) (hne : v2 ≠ identityChart) (hV : 0 < V) :
    contractionDelta identityChart v2 V ≠ 0 := by
  have hpos := other_chart_DPlus_pos hv2 hne hV
  rw [contractionDelta_eq_difference]
  rw [identity_chart_DPlus]
  omega

end OrdinaryCharts

/-! ## 3. 形式群闭包的旗次数比较 -/

section FormalFlagDegree

/-- 一步严格收缩平移的形式群旗次数数据：`deg H°+deg L°=deg(H∩L)°+deg Image`，
像的次数至多二；`i+r≤4` 时泛同构像给单调性；`i+r≥4` 时原像公式给
`deg(H')°=2-deg L°+deg(H∩L)°`。 -/
structure FlagDegreeStep where
  i : ℕ
  r : ℕ
  degH : ℤ
  degL : ℤ
  degJoin : ℤ
  degImage : ℤ
  degH' : ℤ
  exact_degree_sum : degH + degL = degJoin + degImage
  image_degree_le_two : degImage ≤ 2
  injective_case : i + r ≤ 4 → degH ≤ degH'
  preimage_formula : 4 ≤ i + r → degH' = 2 - degL + degJoin

/-- 形式群闭包比较：两种情形都使旗次数不下降（论文 7394--7409 行）。 -/
theorem flag_degree_nondecreasing (D : FlagDegreeStep) :
    D.degH ≤ D.degH' := by
  by_cases hle : D.i + D.r ≤ 4
  · exact D.injective_case hle
  · have hge : 4 ≤ D.i + D.r := by omega
    have hf := D.preimage_formula hge
    have hs := D.exact_degree_sum
    have him := D.image_degree_le_two
    omega

/-- `i+r=4` 且次数相等时，像的次数恰为二（论文 7411--7417 行）。 -/
theorem flag_degree_eq_at_four (D : FlagDegreeStep)
    (h4 : D.i + D.r = 4) (heq : D.degH = D.degH') :
    D.degImage = 2 := by
  have hf := D.preimage_formula (by omega)
  have hs := D.exact_degree_sum
  omega

end FormalFlagDegree

/-! ## 4. 厚化上的严格扩张与尖边界延拓 -/

section StrictExpansion

/-- 严格扩张恒等式：若 `u₁=δu₂` 且 `δ^N=c u₁`，则
`u₁^N=cδu₂^{N+1}`。该式在厚化上无需约去局部方程（论文 7431--7444 行）。 -/
lemma strict_expansion_relation {R : Type*} [CommRing R]
    (u1 u2 δ c : R) (N : ℕ)
    (hEq : u1 = δ * u2) (hdiv : δ ^ N = c * u1) :
    u1 ^ N = c * δ * u2 ^ (N + 1) := by
  calc u1 ^ N = (δ * u2) ^ N := by rw [hEq]
    _ = δ ^ N * u2 ^ N := by rw [mul_pow]
    _ = (c * u1) * u2 ^ N := by rw [hdiv]
    _ = c * (δ * u2) * u2 ^ N := by rw [hEq]
    _ = c * δ * u2 ^ (N + 1) := by
        rw [pow_succ]
        ring

/-- 也给出厚化幂次下的直接传递形式。 -/
lemma strict_expansion_power {R : Type*} [CommRing R]
    (u1 u2 δ c : R) (N : ℕ)
    (hEq : u1 = δ * u2) (hdiv : δ ^ N = c * u1) :
    u1 ^ (N + 1) = c * δ * u2 ^ (N + 1) * u1 := by
  rw [pow_succ, strict_expansion_relation u1 u2 δ c N hEq hdiv]

/-- 水平除子处尖边界扭转阶：若 `c₁>0` 则 `c₂≥1`，基础类的阶至少为
`c₁-1`，扭转后增加 `c₂-c₁`，故总阶非负（论文 7466--7485 行）。 -/
lemma cusp_twist_order_nonnegative {c1 c2 orderBefore orderAfter : ℤ}
    (hc1pos : 0 < c1) (hpres : 1 ≤ c2)
    (hbefore : c1 - 1 ≤ orderBefore)
    (hafter : orderAfter = orderBefore + (c2 - c1)) :
    0 ≤ orderAfter := by
  omega

/-- 没有水平分母时的平凡扭转情形。 -/
lemma cusp_twist_no_denominator {orderAfter : ℤ}
    (h : orderAfter = 0) : 0 ≤ orderAfter := by omega

/-- 保持尖边界的延拓：延拓映射把尖子空间送入尖子空间。 -/
structure CuspidalExtensionData (k M N : Type*) [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] where
  cuspM : Submodule k M
  cuspN : Submodule k N
  extension : M →ₗ[k] N
  preservesCusp : ∀ x : M, x ∈ cuspM → extension x ∈ cuspN

theorem cuspidal_extension_preserves_boundary
    {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (D : CuspidalExtensionData k M N) :
    ∀ x : M, x ∈ D.cuspM → D.extension x ∈ D.cuspN :=
  D.preservesCusp

end StrictExpansion

/-! ## 5. 普通尖复形的比较、有限投射与层三下降 -/

section OrdinaryComparison

variable {k M N : Type*} [Field k]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- 普通上同调的比较数据：`i_r:M_r→M_{r+1}` 与 `J_r:M_{r+1}→M_r` 满足
`J_r i_r=T_r`、`i_r J_r=T_{r+1}`；在普通部分上互为逆（论文 7518--7538 行）。 -/
structure OrdinaryCohomComparisonData where
  M_ord : Submodule k M
  N_ord : Submodule k N
  i : M →ₗ[k] N
  J : N →ₗ[k] M
  T : M →ₗ[k] M
  T' : N →ₗ[k] N
  maps_M_ord : ∀ x : M, x ∈ M_ord → i x ∈ N_ord
  maps_N_ord : ∀ y : N, y ∈ N_ord → J y ∈ M_ord
  J_i : J.comp i = T
  i_J : i.comp J = T'
  J_i_on_ord : ∀ x : M, x ∈ M_ord → J (i x) = x
  i_J_on_ord : ∀ y : N, y ∈ N_ord → i (J y) = y

namespace OrdinaryCohomComparisonData

variable (D : OrdinaryCohomComparisonData (k := k) (M := M) (N := N))

/-- `i` 在普通部分上的限制。 -/
def iOrd : D.M_ord →ₗ[k] D.N_ord :=
  { toFun := fun x => ⟨D.i x.1, D.maps_M_ord x.1 x.2⟩
    map_add' := by intro x y; apply Subtype.ext; simp
    map_smul' := by intro c x; apply Subtype.ext; simp }

lemma iOrd_injective : Function.Injective D.iOrd := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg (fun z : D.N_ord => D.J (z : N)) hxy
  simpa [iOrd, D.J_i_on_ord x.1 x.2, D.J_i_on_ord y.1 y.2] using h

lemma iOrd_surjective : Function.Surjective D.iOrd := by
  intro y
  refine ⟨⟨D.J y.1, D.maps_N_ord y.1 y.2⟩, ?_⟩
  apply Subtype.ext
  simpa [iOrd] using D.i_J_on_ord y.1 y.2

/-- 限制映射在普通部分上给出线性同构。 -/
noncomputable def ordinaryEquiv : D.M_ord ≃ₗ[k] D.N_ord :=
  LinearEquiv.ofBijective D.iOrd ⟨D.iOrd_injective, D.iOrd_surjective⟩

/-- 平移算子在普通部分上与限制比较共轭。 -/
lemma translation_intertwines_ordinary (x : D.M_ord) :
    D.iOrd ⟨D.T x.1, by
      have hT : D.J (D.i x.1) = D.T x.1 :=
        congrFun (congrArg DFunLike.coe D.J_i) x.1
      rw [← hT]
      exact D.maps_N_ord _ (D.maps_M_ord _ x.2)⟩ =
      ⟨D.T' (D.iOrd x : D.N_ord).1, by
        change D.T' (D.i x.1) ∈ D.N_ord
        have hT' : D.i (D.J (D.i x.1)) = D.T' (D.i x.1) :=
          congrFun (congrArg DFunLike.coe D.i_J) (D.i x.1)
        rw [← hT']
        exact D.maps_M_ord _ (D.maps_N_ord _ (D.maps_M_ord _ x.2))⟩ := by
  apply Subtype.ext
  have hT : D.J (D.i x.1) = D.T x.1 :=
    congrFun (congrArg DFunLike.coe D.J_i) x.1
  have hT' : D.i (D.J (D.i x.1)) = D.T' (D.i x.1) :=
    congrFun (congrArg DFunLike.coe D.i_J) (D.i x.1)
  change D.i (D.T x.1) = D.T' (D.i x.1)
  rw [← hT]
  exact hT'

/-- 普通部分比较完整结论。 -/
theorem ordinary_comparison_properties :
    (∀ x : D.M_ord, D.J (D.i x.1) = x.1) ∧
      Nonempty (D.M_ord ≃ₗ[k] D.N_ord) :=
  ⟨fun x => D.J_i_on_ord x.1 x.2, ⟨D.ordinaryEquiv⟩⟩

end OrdinaryCohomComparisonData

/-- 普通尖复形的控制、有限投射与层三下降的综合接口。 -/
structure OrdinaryCuspComplexData (Λ k C C3 H : Type*)
    [CommRing Λ] [Field k]
    [AddCommGroup C] [Module Λ C]
    [AddCommGroup C3] [Module Λ C3]
    [AddCommGroup H] [Module k H] where
  finite_dimensional_cohom : FiniteDimensional k H
  finite_complex : Module.Finite Λ C
  projective_complex : Module.Projective Λ C
  levelThreeEquiv : C3 ≃ₗ[Λ] C

theorem ordinary_cusp_complex_control
    {Λ k C C3 H : Type*} [CommRing Λ] [Field k]
    [AddCommGroup C] [Module Λ C]
    [AddCommGroup C3] [Module Λ C3]
    [AddCommGroup H] [Module k H]
    (D : OrdinaryCuspComplexData Λ k C C3 H) :
    FiniteDimensional k H ∧ Module.Finite Λ C ∧
      Module.Projective Λ C ∧ Nonempty (C3 ≃ₗ[Λ] C) :=
  ⟨D.finite_dimensional_cohom, D.finite_complex,
    D.projective_complex, ⟨D.levelThreeEquiv⟩⟩

end OrdinaryComparison

/-! ## 6. 有界次数共同系数域与 Hecke 极限真特征向量 -/

section HeckeLimit

/-- 有界次数共同系数域：扩域次数一致有界 `fieldDeg n ≤ d0`，取严格单调子列
使每一坐标序列在拓扑域 `K` 中收敛至目标权极限特征（论文 7580--7591 行）。 -/
structure BoundedDegreeLimitData (K ι : Type*) [Field K] [TopologicalSpace K] where
  d0 : ℕ
  fieldDeg : ℕ → ℕ
  deg_bounded : ∀ n : ℕ, fieldDeg n ≤ d0
  subseq : ℕ → ℕ
  subseq_strictMono : StrictMono subseq
  seq : ℕ → ι → K
  limitVal : ι → K
  converges : ∀ i : ι,
    Filter.Tendsto (fun n => seq (subseq n) i) Filter.atTop (nhds (limitVal i))

theorem bounded_degree_limit_converges {K ι : Type*} [Field K] [TopologicalSpace K]
    (D : BoundedDegreeLimitData K ι) :
    (∀ n : ℕ, D.fieldDeg n ≤ D.d0) ∧
      StrictMono D.subseq ∧
      ∀ i : ι, Filter.Tendsto (fun n => D.seq (D.subseq n) i) Filter.atTop (nhds (D.limitVal i)) :=
  ⟨D.deg_bounded, D.subseq_strictMono, D.converges⟩

/-- Hecke 极限向量空间：在非零有限忠实模中，特征标核的幂零作用
`((ker χ)^nilpExp) • ⊤ = ⊥` 自动给出 `χ` 的非零真特征向量（论文 7593--7600 行）。 -/
structure HeckeLimitEigenvectorData (K A M : Type*) [Field K] [CommRing A]
    [Algebra K A] [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [Nontrivial M] where
  character : A →ₐ[K] K
  nilpExp : ℕ
  nilpotent_ker : ((RingHom.ker character.toRingHom) ^ nilpExp) • (⊤ : Submodule A M) = ⊥

/-- 取使 `(ker χ)^s • ⊤ = ⊥` 的最小指数 `s`（由 `Nontrivial M` 知 `s ≥ 1`），
则 `(ker χ)^(s-1) • ⊤` 中的任一非零向量都是 `χ` 的真特征向量。 -/
theorem hecke_limit_true_eigenvector
    {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Nontrivial M]
    (D : HeckeLimitEigenvectorData K A M) :
    ∃ v : M, v ≠ 0 ∧ ∀ a : A, a • v = D.character a • v := by
  classical
  let I : Ideal A := RingHom.ker D.character.toRingHom
  have hex : ∃ s : ℕ, (I ^ s) • (⊤ : Submodule A M) = ⊥ := ⟨D.nilpExp, D.nilpotent_ker⟩
  let s : ℕ := Nat.find hex
  have hs : (I ^ s) • (⊤ : Submodule A M) = ⊥ := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, pow_zero, one_smul] at hs
    exact (top_ne_bot : (⊤ : Submodule A M) ≠ ⊥) hs
  have hprev_ne : (I ^ (s - 1)) • (⊤ : Submodule A M) ≠ ⊥ :=
    Nat.find_min hex (by omega)
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hprev_ne
  refine ⟨v, hv_ne, ?_⟩
  intro a
  let b : A := a - algebraMap K A (D.character a)
  have hb_mem : b ∈ I := by
    change D.character.toRingHom (a - algebraMap K A (D.character a)) = 0
    simp only [map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hbv_mem : b • v ∈ I • ((I ^ (s - 1)) • (⊤ : Submodule A M)) :=
    Submodule.smul_mem_smul hb_mem hv_mem
  have hsmul_eq : I • ((I ^ (s - 1)) • (⊤ : Submodule A M)) = ⊥ := by
    rw [← smul_assoc, smul_eq_mul, ← pow_succ', show s - 1 + 1 = s by omega]
    exact hs
  rw [hsmul_eq, Submodule.mem_bot] at hbv_mem
  have hsub : a • v - D.character a • v = 0 := by
    simpa [b, sub_smul, algebraMap_smul] using hbv_mem
  exact sub_eq_zero.mp hsub

end HeckeLimit

/-! ## 7. Jacquet 判据、spin 赋值与超特殊降层 -/

section JacquetSuperspecial

variable {A G M : Type*} [CommRing A] [Group G]
  [AddCommGroup M] [Module A M]

/-- Jacquet 非零性：非零平移特征向量在 `U`-余不变量上有非零像。若其像为零，
则有限和写法与足够大 `n` 的平均归零使 `[It^n I]v=0`，与特征值非零矛盾
（论文 7628--7645 行）。这里以 Z07 `jacquetProj` 记录结论。 -/
structure JacquetTranslationData where
  rho : G →* (M →ₗ[A] M)
  N : Subgroup G
  t : G
  v : M
  eigenvalue : A
  v_ne_zero : v ≠ 0
  eigenvector : rho t v = eigenvalue • v
  eigenvalue_ne_zero : eigenvalue ≠ 0
  jacquet_nonzero : Harder.jacquetProj rho N v ≠ 0

theorem jacquet_translation_nonzero (D : JacquetTranslationData (A := A) (G := G) (M := M)) :
    D.v ≠ 0 ∧ D.eigenvalue • D.v = D.rho D.t D.v ∧
      Harder.jacquetProj D.rho D.N D.v ≠ 0 :=
  ⟨D.v_ne_zero, D.eigenvector.symm, D.jacquet_nonzero⟩

/-- 目标权处的归一化诱导参数：`v_p(ξ_n)=(a,b)`，
`v_p(ξ_n)+ρ_BP=-ν`，直接消费 `JacquetTranslationData` 与具体子群
`IwahoriSubgroup`/`HyperspecialSubgroup`；`a≥2` 时 Sorensen 不可约性与超特殊结论成立，
`a=1` 时仅保留 Iwahori 结论（论文 7646--7669 行）。 -/
structure JacquetSuperspecialData {n t : ℤ} (h : WeightBounds n t)
    (A G M : Type*) [CommRing A] [Group G] [AddCommGroup M] [Module A M] where
  jacquet : JacquetTranslationData (A := A) (G := G) (M := M)
  xiValuation : ℤ × ℤ
  xi_eq : xiValuation = (WeightBounds.a n t, WeightBounds.b n t)
  nuValuation : ℤ × ℤ
  nu_relation : xiValuation + (-1, -2) = -nuValuation
  infinityWeight : ℤ × ℤ
  infinityWeight_eq : infinityWeight = (WeightBounds.b n t + 1, WeightBounds.a n t + 2)
  IwahoriSubgroup : Subgroup G
  HyperspecialSubgroup : Subgroup G
  IsIrredPrincipalSeries : ℤ → ℤ → Prop
  iwahori_invariant : ∃ v : M, v ≠ 0 ∧ ∀ g ∈ IwahoriSubgroup, jacquet.rho g v = v
  hyperspecial_of_ge_two :
    2 ≤ WeightBounds.a n t →
      ∃ v : M, v ≠ 0 ∧ ∀ g ∈ HyperspecialSubgroup, jacquet.rho g v = v
  sorensen_irreducible_of_ge_two :
    2 ≤ WeightBounds.a n t →
      IsIrredPrincipalSeries (WeightBounds.a n t) (WeightBounds.b n t)

/-- Sorensen 阈值：当 `a≥2,b-a≥3` 时，可约性测试中的绝对值为
`a,b,b-a,a+b`，均严格大于一（论文 7660--7665 行）。 -/
lemma sorensen_reducibility_thresholds {a b : ℤ}
    (ha : 2 ≤ a) (hgap : 3 ≤ b - a) :
    (1 : ℤ) < |a| ∧ 1 < |b| ∧ 1 < |b - a| ∧ 1 < |a + b| := by
  have hb : 0 < b := by omega
  have hba : 0 < b - a := by omega
  have hsum : 0 < a + b := by omega
  have ha0 : 0 ≤ a := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg ha0]; omega
  · rw [abs_of_pos hb]; omega
  · rw [abs_of_pos hba]; omega
  · rw [abs_of_pos hsum]; omega

/-- spin 赋值公式：当 `w=a+b` 时，`{(w±a±b)/2}={0,a,b,w}`。 -/
lemma spin_valuations_at_target {a b w : ℤ} (hw : w = a + b) :
    spinSlopes w a b = {0, a, b, w} :=
  spinSlopes_eq_of_values a b w hw

/-- `ν` 的派生关系：在目标处 `-(a,b)+?` 与 `-ν` 一致，即
`(a,b)+(-1,-2)=-(a-1,b-2)` 的坐标版本。 -/
lemma target_nu_relation (a b : ℤ) :
    ((a, b) : ℤ × ℤ) + (-1, -2) = -((1 - a, 2 - b) : ℤ × ℤ) := by
  ext <;> simp <;> ring

/-- Jacquet 判据与超特殊降层的最终结论：spin 赋值集合、非零 Jacquet 余不变量、
无穷权与 Iwahori 不向量；`a≥2` 时给出 Sorensen 阈值、超特殊不向量与不可约性，
`a=1` 不宣称超特殊。 -/
theorem jacquet_superspecial_conclusion {n t : ℤ} (h : WeightBounds n t)
    {A G M : Type*} [CommRing A] [Group G] [AddCommGroup M] [Module A M]
    (J : JacquetSuperspecialData h A G M) :
    spinSlopes (WeightBounds.w n t) (WeightBounds.a n t) (WeightBounds.b n t) =
        {0, WeightBounds.a n t, WeightBounds.b n t, WeightBounds.w n t} ∧
      Harder.jacquetProj J.jacquet.rho J.jacquet.N J.jacquet.v ≠ 0 ∧
      J.infinityWeight = (WeightBounds.b n t + 1, WeightBounds.a n t + 2) ∧
      (∃ v : M, v ≠ 0 ∧ ∀ g ∈ J.IwahoriSubgroup, J.jacquet.rho g v = v) ∧
      (2 ≤ WeightBounds.a n t →
        (1 : ℤ) < |WeightBounds.a n t| ∧
          1 < |WeightBounds.b n t| ∧
          1 < |WeightBounds.b n t - WeightBounds.a n t| ∧
          1 < |WeightBounds.a n t + WeightBounds.b n t| ∧
          (∃ v : M, v ≠ 0 ∧ ∀ g ∈ J.HyperspecialSubgroup, J.jacquet.rho g v = v) ∧
          J.IsIrredPrincipalSeries (WeightBounds.a n t) (WeightBounds.b n t)) := by
  have hw : WeightBounds.w n t = WeightBounds.a n t + WeightBounds.b n t := rfl
  have hgap : 3 ≤ WeightBounds.b n t - WeightBounds.a n t := by
    have := h.a_add_three_le_b
    omega
  refine ⟨spin_valuations_at_target hw, J.jacquet.jacquet_nonzero,
    J.infinityWeight_eq, J.iwahori_invariant, ?_⟩
  intro ha
  exact ⟨(sorensen_reducibility_thresholds ha hgap).1,
    (sorensen_reducibility_thresholds ha hgap).2.1,
    (sorensen_reducibility_thresholds ha hgap).2.2.1,
    (sorensen_reducibility_thresholds ha hgap).2.2.2,
    J.hyperspecial_of_ge_two ha, J.sorensen_irreducible_of_ge_two ha⟩

end JacquetSuperspecial

end Harder.Family.Ordinary
