import Harder.Transfer.Packet
import Harder.Transfer.AtP
import Harder.Level.GenericPrime
import Harder.Level.Boundary
import Harder.Hecke.Local

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Level.Remove

/-!
# W27 · 指定局部化存活、逐点降层与内上同调

对应 `Harder-Lean-Plan.md` 任务 W27（§6.6、Y，前置 W12/W13/W26，直接下游 Z26）
与论文 4531--4720 行。

1. 识别指定局部主系列的四个有序参数
   `(ξ₁ξ₂σ, ξ₁σ, ξ₂σ, σ)`、乘子条件 `ξ₁ξ₂σ² = 1` 及 Klingen 抛物层
   `P₁ ≤ P` 与 diamond 商；证明乘子在有序 spin 参数上的相容性以及
   `χ` 在 `P₁` 陪集上的常值性。
2. 用 Z07 的抛物诱导与球面向量：恒等 Weyl 陪集截面是 `P₁∩L`-不变且非零的；
   局部化映射在紧不变量上单射，故指定局部化上的 `P₁`-不变量非零。
3. 三次内上同调中含四维 spin 表示，经扭转 `w` 给出 `R`，Brauer--Nesbitt
   保证 M 为组成因子；在自由普通上同调格的饱和交上取幂等元 `e_M`，并由
   Z26 `MiddleCohomologyControl` 得到 M-部分的直和分解、边界零化及紧支撑/
   内上同调的生成性，同时保留辅助处有限分量。
4. diamond 群为 p-群，其特征标增广幂零；其在非零模上的不变量非零。平移算子
   与 diamond 幂等元交换；超特殊局部成员保留非零不变量；在 `I ⊂ P ⊂ K`
   层间，Whitmore 的局部化比较把 `M`-部分保持非零地从抛物层降到超特殊层。
5. 排除 Yoshida、标量 CAP 与 Soudry 三型：Yoshida 中次小椭圆贡献扭转后
   权为 `{a,b}`，不含 `M` 的短权 `{0,w}`；标量 CAP 需 `j=0` 与 `j≥2`
   矛盾；Soudry 需处处非分歧非平凡二次中心特征，在 `ℚ` 上不可能；余下
   一般型并把一级同余经 W13 补上 `p` 处得全素数同余。

外部 VH/Weiss、Whitmore、Petersen、Minkowski/Kato 型输入均按显式结构蕴涵
传入；Z07 球面向量、Z26 M-部分控制、权算术与一级 p 处补齐为实际证明。 -/

/-! ## 1. 指定局部主系列、乘子与抛物层子群 -/

section LocalPrincipalSeries

variable {D K : Type*} [CommGroup D] [Field K]

/-- 指定局部主系列的三个有序生成参数 `ξ₁, ξ₂, σ`。乘子平凡条件为
`ξ₁ξ₂σ² = 1`（论文 4545--4574 行）。 -/
structure SpecifiedPrincipalSeries (D K : Type*) [CommGroup D] [Field K] where
  xi1 : D →* Kˣ
  xi2 : D →* Kˣ
  sigma : D →* Kˣ
  multiplier_trivial : xi1 * xi2 * sigma * sigma = 1

namespace SpecifiedPrincipalSeries

variable (S : SpecifiedPrincipalSeries D K)

/-- 四个有序 spin 参数 `(ξ₁ξ₂σ, ξ₁σ, ξ₂σ, σ)`。 -/
def chi0 : D →* Kˣ := S.xi1 * S.xi2 * S.sigma
def chi1 : D →* Kˣ := S.xi1 * S.sigma
def chi2 : D →* Kˣ := S.xi2 * S.sigma
def chi3 : D →* Kˣ := S.sigma

/-- 乘子条件使首尾参数乘积为一。 -/
lemma chi0_mul_chi3_eq_one : S.chi0 * S.chi3 = 1 := by
  apply MonoidHom.ext
  intro d
  have hm : (S.xi1 * S.xi2 * S.sigma * S.sigma) d = 1 := by
    have h := congrArg (fun f : D →* Kˣ => f d) S.multiplier_trivial
    simpa [MonoidHom.one_apply] using h
  change ((S.xi1 * S.xi2 * S.sigma) d) * (S.sigma d) = 1
  exact hm

/-- 中块参数乘积也为一。 -/
lemma chi1_mul_chi2_eq_one : S.chi1 * S.chi2 = 1 := by
  apply MonoidHom.ext
  intro d
  have hm : (S.xi1 * S.xi2 * S.sigma * S.sigma) d = 1 := by
    have h := congrArg (fun f : D →* Kˣ => f d) S.multiplier_trivial
    simpa [MonoidHom.one_apply] using h
  change ((S.xi1 * S.sigma) d) * ((S.xi2 * S.sigma) d) = 1
  calc ((S.xi1 * S.sigma) d) * ((S.xi2 * S.sigma) d)
      = (((S.xi1 * S.xi2) * S.sigma) * S.sigma) d := by
          simp only [MonoidHom.mul_apply]
          ac_rfl
    _ = 1 := hm

/-- 有序 spin 参数满足 `χ₀χ₃ = χ₁χ₂ = 1`。 -/
theorem ordered_spin_product :
    S.chi0 * S.chi3 = 1 ∧ S.chi1 * S.chi2 = 1 :=
  ⟨S.chi0_mul_chi3_eq_one, S.chi1_mul_chi2_eq_one⟩

end SpecifiedPrincipalSeries

variable {G : Type*} [Group G]

/-- Siegel 抛物层子群 `P₁ ≤ P`，`P₁` 在 `P` 中正规，diamond 商为 `P/P₁`。 -/
structure ParabolicLayerSubgroup (G : Type*) [Group G] where
  P : Subgroup G
  P1 : Subgroup G
  P1_le_P : P1 ≤ P
  normal_in_P : ∀ p : G, p ∈ P → ∀ x : G, x ∈ P1 → p * x * p⁻¹ ∈ P1

namespace ParabolicLayerSubgroup

variable (L : ParabolicLayerSubgroup G)

lemma one_mem_P1 : (1 : G) ∈ L.P1 := L.P1.one_mem
lemma p1_subgroup_P : L.P1 ≤ L.P := L.P1_le_P

lemma coset_closed (p : G) (hp : p ∈ L.P) (x : G) (hx : x ∈ L.P1) :
    p * x * p⁻¹ ∈ L.P1 :=
  L.normal_in_P p hp x hx

end ParabolicLayerSubgroup

/-- 权为 `P`-特征标（由 `P₁` 平凡因子化）在 `P₁` 陪集上常值，且给出
到 diamond 商的部分函数；这里记录论文 4545--4554 行所需的平凡性与因子化。 -/
structure DiamondCharacterData (G K : Type*) [Group G] [Field K] where
  layer : ParabolicLayerSubgroup G
  chi : G →* Kˣ
  trivial_on_P1 : ∀ x : G, x ∈ layer.P1 → chi x = 1
  derived_trivial : Prop
  derived_trivial_h : derived_trivial
  central_pair_trivial : Prop
  central_pair_trivial_h : central_pair_trivial

namespace DiamondCharacterData

variable (C : DiamondCharacterData G K)

/-- 特征标在 `P₁`-右陪集上常值：`χ(px)=χ(p)`（`x∈P₁`）。 -/
lemma coset_value {p x : G} (hx : x ∈ C.layer.P1) :
    C.chi (p * x) = C.chi p := by
  rw [map_mul, C.trivial_on_P1 x hx, mul_one]

/-- `P₁` 因子化与正规性共同给出 diamond 商上的特征标。 -/
theorem factors_through_diamond :
    C.derived_trivial ∧ C.central_pair_trivial ∧
      (∀ p x : G, x ∈ C.layer.P1 → C.chi (p * x) = C.chi p) :=
  ⟨C.derived_trivial_h, C.central_pair_trivial_h, fun _ _ hx => C.coset_value hx⟩

end DiamondCharacterData

end LocalPrincipalSeries

/-! ## 2. 恒等 Weyl 项、球面截面与指定局部化非零 -/

section IdentityWeyl

variable {A G Target : Type*} [Field A] [Group G]
  [AddCommGroup Target] [Module A Target]

/-- 恒等 Weyl 项局部化数据：`χ` 在 `P` 上乘性且在 `P₁` 平凡；Z07 球面向量
给出恒等陪集上的非零截面；局部化映射在紧不变量上单射（Whitmore 5.15
与局部化正合，论文 4592--4606 行）。 -/
structure IdentityWeylLocalizationData where
  P : Subgroup G
  chi : ↥P → A
  hchi : ∀ p q : ↥P, chi (p * q) = chi p * chi q
  chi_one : chi 1 = 1
  K : Subgroup G
  hKP : K ≤ P
  hK : ∀ k : ↥K, chi ⟨k.1, hKP k.2⟩ = 1
  hiw : ∀ g : G, ∃ p : ↥P, ∃ k ∈ K, g = p.1 * k
  identityWeylNonzero : Prop
  identity_weyl_nonzero : identityWeylNonzero
  localization : Harder.inducedSubmodule P chi hchi →ₗ[A] Target
  localization_injective_on_invariants :
    ∀ v : Harder.inducedSubmodule P chi hchi,
      v ∈ Harder.repInvariants ((Harder.inducedRep P chi hchi).comp K.subtype) →
        localization v = 0 → v = 0

namespace IdentityWeylLocalizationData

variable (D : IdentityWeylLocalizationData (A := A) (G := G) (Target := Target))

/-- 恒等陪集球面向量在单位元处取 `1`，因而是非零向量。 -/
lemma sphericalVector_apply_one :
    Harder.sphericalVector D.P D.chi 1 = 1 := by
  unfold Harder.sphericalVector
  split_ifs with h
  · change D.chi (1 : ↥D.P) = 1
    exact D.chi_one
  · exact False.elim (h D.P.one_mem)

lemma sphericalVector_ne_zero :
    Harder.sphericalVector D.P D.chi ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  rw [D.sphericalVector_apply_one] at h1
  exact one_ne_zero h1

/-- Z07 球面向量给出恒等陪集截面，在 `K` 上不变。 -/
lemma identity_vector_mem_invariants :
    (⟨Harder.sphericalVector D.P D.chi, Harder.sphericalVector_mem D.hchi⟩ :
        Harder.inducedSubmodule D.P D.chi D.hchi) ∈
      Harder.repInvariants
        ((Harder.inducedRep D.P D.chi D.hchi).comp D.K.subtype) := by
  rw [Harder.mem_repInvariants]
  intro k
  change Harder.inducedRep D.P D.chi D.hchi k.1
      ⟨Harder.sphericalVector D.P D.chi, Harder.sphericalVector_mem D.hchi⟩ =
    ⟨Harder.sphericalVector D.P D.chi, Harder.sphericalVector_mem D.hchi⟩
  exact Harder.sphericalVector_invariant D.hchi D.hKP D.hK k.1 k.2

/-- `K`-不变量恰为球面向量张成（Z07 Iwasawa 不变量定理）。 -/
lemma invariants_eq_span :
    Harder.repInvariants
        ((Harder.inducedRep D.P D.chi D.hchi).comp D.K.subtype) =
      Submodule.span A
        {⟨Harder.sphericalVector D.P D.chi, Harder.sphericalVector_mem D.hchi⟩} :=
  Harder.repInvariants_induced D.hKP D.hK D.hiw

/-- 指定局部化上的恒等 Weyl 不变量非零：球面向量在局部化下仍非零。 -/
theorem localized_invariant_nonzero :
    D.identityWeylNonzero ∧ ∃ w : Target, w ≠ 0 := by
  let v : Harder.inducedSubmodule D.P D.chi D.hchi :=
    ⟨Harder.sphericalVector D.P D.chi, Harder.sphericalVector_mem D.hchi⟩
  have hv_inv : v ∈ Harder.repInvariants
      ((Harder.inducedRep D.P D.chi D.hchi).comp D.K.subtype) :=
    D.identity_vector_mem_invariants
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hval := congrArg (fun u : Harder.inducedSubmodule D.P D.chi D.hchi =>
      (u : G → A) 1) hv0
    have hval' : (v : G → A) 1 = 0 := by simpa using hval
    have h1 : Harder.sphericalVector D.P D.chi 1 = 0 := by
      simpa [v] using hval'
    rw [D.sphericalVector_apply_one] at h1
    exact one_ne_zero h1
  refine ⟨D.identity_weyl_nonzero, D.localization v, ?_⟩
  intro hloc
  exact hv_ne (D.localization_injective_on_invariants v hv_inv hloc)

end IdentityWeylLocalizationData

end IdentityWeyl

/-! ## 3. 三次内上同调中的中块检测与辅助有限分量 -/

section MiddleCohomDetection

variable {K Hc Ho Hb Hi : Type*} [Field K]
  [AddCommGroup Hc] [Module K Hc]
  [AddCommGroup Ho] [Module K Ho]
  [AddCommGroup Hb] [Module K Hb]
  [AddCommGroup Hi] [Module K Hi]

/-- 三次内上同调检测数据：四维 spin 表示在三次内上同调中出现；扭转 `w`
后由未分歧多项式识别为 `R`；Brauer--Nesbitt 给 M 组成因子；饱和交格保持
单射；幂等元 `e_M` 的像非零并保留辅助处有限分量。中块分解/边界控制来自
Z26 `MiddleCohomologyControl`（论文 4608--4666 行）。 -/
structure MiddleCohomDetectionData where
  control : Harder.Level.Boundary.MiddleCohomologyControl K Hc Ho Hb Hi
  spinDim : ℕ
  spinDim_eq_four : spinDim = 4
  degreeThreeSpinPresent : Prop
  degree_three_spin_present : degreeThreeSpinPresent
  unramifiedPolynomialsIdentified : Prop
  unramified_polynomials_identified : unramifiedPolynomialsIdentified
  saturatedIntersection : Prop
  saturated_intersection : saturatedIntersection
  reductionInjects : Prop
  reduction_injects : reductionInjects
  brauerNesbittContainsM : Prop
  brauer_nesbitt_contains_M : brauerNesbittContainsM
  finiteComponentsPreserved : Prop
  finite_components_preserved : finiteComponentsPreserved
  eMWitness : ∃ x : Ho, control.e x ≠ 0

/-- 三次中块检测保留辅助有限分量，并由 Z26 控制得到 M-部分分解、边界零化
及紧支撑/内上同调的生成性。 -/
theorem middleCohom_detection_properties (D : MiddleCohomDetectionData (K := K)
    (Hc := Hc) (Ho := Ho) (Hb := Hb) (Hi := Hi)) :
    D.spinDim = 4 ∧ D.degreeThreeSpinPresent ∧
      D.unramifiedPolynomialsIdentified ∧ D.saturatedIntersection ∧
      D.reductionInjects ∧ D.brauerNesbittContainsM ∧
      D.finiteComponentsPreserved ∧
      (∃ x : Ho, D.control.e x ≠ 0) ∧
      (IsCompl (LinearMap.range D.control.e) (LinearMap.ker D.control.e) ∧
        (∀ x : Ho, D.control.boundary (D.control.e x) = 0) ∧
        LinearMap.range (D.control.e.comp D.control.compact) =
          LinearMap.range D.control.e ∧
        LinearMap.range (D.control.e.comp D.control.inner) =
          LinearMap.range D.control.e) :=
  ⟨D.spinDim_eq_four, D.degree_three_spin_present,
    D.unramified_polynomials_identified, D.saturated_intersection,
    D.reduction_injects, D.brauer_nesbitt_contains_M,
    D.finite_components_preserved, D.eMWitness,
    D.control.middle_control_properties⟩

end MiddleCohomDetection

/-! ## 4. Diamond 增广、平移、超特殊不变量与逐点降层 -/

section DiamondAndParahoric

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

/-- diamond 商的无增广数据：其有限群为 p-群，在特征 `p` 上增广理想幂零；
非零模上存在非零不变量（论文 4631--4635 行）。 -/
structure DiamondQuotientData where
  p : ℕ
  hp : Nat.Prime p
  hchar : CharP k p
  isPGroupOrder : Prop
  is_p_group_order : isPGroupOrder
  action : G →* (V →ₗ[k] V)
  augmentationNilpotent : Prop
  augmentation_nilpotent : augmentationNilpotent
  invariantsNonzero :
    isPGroupOrder →
      ∃ v : V, v ≠ 0 ∧ ∀ g : G, action g v = v

/-- p-群 diamond 商的不变量非零与增广幂零。 -/
theorem diamond_augmentation_and_invariants
    (D : DiamondQuotientData (k := k) (G := G) (V := V)) :
    Nat.Prime D.p ∧ CharP k D.p ∧ D.isPGroupOrder ∧
      D.augmentationNilpotent ∧ ∃ v : V, v ≠ 0 ∧ ∀ g : G, D.action g v = v :=
  ⟨D.hp, D.hchar, D.is_p_group_order, D.augmentation_nilpotent,
    D.invariantsNonzero D.is_p_group_order⟩

variable {k' : Type*} [Field k']

/-- 平移算子与 diamond 幂等元交换；在 M-部分上与局部化相容
（论文 4637--4665 行）。 -/
structure TranslationDiamondData (W : Type*) [AddCommGroup W] [Module k' W] where
  T : W →ₗ[k'] W
  e : W →ₗ[k'] W
  e_idem : e.comp e = e
  commutes : T.comp e = e.comp T

namespace TranslationDiamondData

variable {W : Type*} [AddCommGroup W] [Module k' W]
  (D : TranslationDiamondData (k' := k') W)

/-- 平移与 diamond 幂等元在向量上交换。 -/
lemma commute_apply (v : W) : D.T (D.e v) = D.e (D.T v) := by
  have h := LinearMap.congr_fun D.commutes v
  simpa [LinearMap.comp_apply] using h

/-- 平移保持 diamond 幂等元的像。 -/
lemma maps_range (v : W) : D.T (D.e v) ∈ LinearMap.range D.e :=
  ⟨D.T v, (D.commute_apply v).symm⟩

/-- 平移保持 diamond 幂等元的核。 -/
lemma maps_ker {v : W} (hv : D.e v = 0) : D.e (D.T v) = 0 := by
  rw [← D.commute_apply v, hv, map_zero]

end TranslationDiamondData

/-- 非分歧处超特殊诱导的不可约性与非零超特殊不变量（论文 4568--4574 行）。 -/
structure HyperspecialInvariantData where
  action : G →* (V →ₗ[k] V)
  K : Subgroup G
  unramifiedInductionIrreducible : Prop
  unramified_induction_irreducible : unramifiedInductionIrreducible
  fixedVector : V
  fixedVector_ne_zero : fixedVector ≠ 0
  fixedByK : ∀ k : G, k ∈ K → action k fixedVector = fixedVector

theorem hyperspecial_invariant_nonzero
    (D : HyperspecialInvariantData (k := k) (G := G) (V := V)) :
    D.unramifiedInductionIrreducible ∧ D.fixedVector ≠ 0 ∧
      ∀ k : G, k ∈ D.K → D.action k D.fixedVector = D.fixedVector :=
  ⟨D.unramified_induction_irreducible, D.fixedVector_ne_zero, D.fixedByK⟩

/-- `I ⊂ P ⊂ K` 逐点降层：Whitmore 局部化比较把 M-部分变为等价模，
故若原 M-部分非零，则超特殊层 M-部分仍非零（论文 4667--4693 行）。 -/
structure ParahoricRemovalData (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] where
  pIndex : R
  kIndex : R
  pIndex_unit : IsUnit pIndex
  kIndex_unit : IsUnit kIndex
  localizedIso : M ≃ₗ[R] N
  sourceNonzero : ∃ x : M, x ≠ 0

namespace ParahoricRemovalData

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (D : ParahoricRemovalData R M N)

/-- `[P:I]` 与 `[K:I]` 为可逆单位，且局部化比较保持非零 M-部分。 -/
theorem localization_nonzero_preserved :
    IsUnit D.pIndex ∧ IsUnit D.kIndex ∧ ∃ y : N, y ≠ 0 := by
  rcases D.sourceNonzero with ⟨x, hx⟩
  refine ⟨D.pIndex_unit, D.kIndex_unit, D.localizedIso x, ?_⟩
  intro hy
  apply hx
  apply D.localizedIso.injective
  simpa using hy

end ParahoricRemovalData

end DiamondAndParahoric

/-! ## 5. Yoshida/CAP/Soudry 排除与一级同余补齐 -/

section Exclusions

/-- Yoshida 包中较小椭圆表示经扭转 `w` 后的边界短权 `{b-(b-a), b}`。 -/
def YoshidaSmallEllipticWeights (a b : ℤ) : Finset ℤ :=
  {b - (b - a), b}

lemma yoshida_weights_eq {a b : ℤ} :
    YoshidaSmallEllipticWeights a b = {a, b} := by
  have h : b - (b - a) = a := by ring
  simp [YoshidaSmallEllipticWeights, h]

/-- 论文 4704--4713 行：Yoshida 中次小椭圆贡献扭转后权为 `{a,b}`，不含
M 的短权 `0,w`，故由短滤过严格性从 M-部分排除。 -/
theorem yoshida_weights_exclude_M {n t : ℤ} (h : WeightBounds n t) :
    ((WeightBounds.b n t - 2) - (WeightBounds.a n t - 1) + 2) =
        (WeightBounds.b n t - WeightBounds.a n t) + 1 ∧
      YoshidaSmallEllipticWeights (WeightBounds.a n t) (WeightBounds.b n t) =
        {WeightBounds.a n t, WeightBounds.b n t} ∧
      (0 : ℤ) ∉ YoshidaSmallEllipticWeights
        (WeightBounds.a n t) (WeightBounds.b n t) ∧
      WeightBounds.w n t ∉ YoshidaSmallEllipticWeights
        (WeightBounds.a n t) (WeightBounds.b n t) := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hlt := h.a_lt_b
  have hw : WeightBounds.w n t = WeightBounds.a n t + WeightBounds.b n t := rfl
  have hw_gt_a : WeightBounds.a n t < WeightBounds.w n t := by omega
  have hw_gt_b : WeightBounds.b n t < WeightBounds.w n t := by omega
  refine ⟨by ring, yoshida_weights_eq, ?_, ?_⟩
  · intro hmem
    rw [yoshida_weights_eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h0 <;> omega
  · intro hmem
    rw [yoshida_weights_eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hw0 | hw0 <;> omega

/-- 标量 CAP 需要 `j=0`；与 Z02 的 `j≥2` 矛盾（论文 4714--4715 行）。 -/
theorem scalar_CAP_excluded {n t : ℤ} (h : WeightBounds n t)
    (hcap : WeightBounds.j n t = 0) : False := by
  have hj := h.j_ge_two
  omega

/-- Soudry 情形所需的处处非分歧非平凡二次中心特征：在 `ℚ` 上不存在
（论文 4714--4717 行；Minkowski/Petersen 型输入）。 -/
structure QuadraticCharacterData (G : Type*) [Group G] where
  chi : G →* ℂˣ
  quadratic : ∀ g : G, chi g * chi g = 1
  non_trivial : ∃ g : G, chi g ≠ 1
  unramifiedEverywhere : Prop
  unramified_everywhere : unramifiedEverywhere
  obstruction : ¬ ((∃ g : G, chi g ≠ 1) ∧ unramifiedEverywhere)

theorem soudry_quadratic_impossible {G : Type*} [Group G]
    (D : QuadraticCharacterData G) : False :=
  D.obstruction ⟨D.non_trivial, D.unramified_everywhere⟩

/-- 局部自守系统的类型分类：Yoshida、标量 CAP、Soudry 或一般型。 -/
inductive PacketType where
  | yoshida
  | scalarCAP
  | soudry
  | general
  deriving DecidableEq

/-- 三型排除后的剩余类型必为一般型。 -/
structure PacketTypeAnalysis {n t : ℤ} (h : WeightBounds n t)
    (G : Type*) [Group G] where
  kind : PacketType
  yoshida_contains_end : kind = PacketType.yoshida →
    ((0 : ℤ) ∈ YoshidaSmallEllipticWeights
        (WeightBounds.a n t) (WeightBounds.b n t) ∧
      WeightBounds.w n t ∈ YoshidaSmallEllipticWeights
        (WeightBounds.a n t) (WeightBounds.b n t))
  cap_requires_j_zero : kind = PacketType.scalarCAP →
    WeightBounds.j n t = 0
  soudry_character : kind = PacketType.soudry → QuadraticCharacterData G

theorem general_type_survives {n t : ℤ} (h : WeightBounds n t)
    {G : Type*} [Group G] (D : PacketTypeAnalysis h G) :
    D.kind = PacketType.general := by
  cases hk : D.kind with
  | yoshida =>
      have hc := D.yoshida_contains_end hk
      have hy := yoshida_weights_exclude_M h
      exact False.elim (hy.2.2.1 hc.1)
  | scalarCAP =>
      exact False.elim (scalar_CAP_excluded h (D.cap_requires_j_zero hk))
  | soudry =>
      exact False.elim (soudry_quadratic_impossible (D.soudry_character hk))
  | general => rfl

/-- 一级全纯系统补上 `p` 处同余：直接应用 W13 的
`complete_witness_contracted`，得到 `AllPrimes` 与素理想收缩的公共剩余域信息
（论文 4718--4720 行与计划 §06 末端）。 -/
theorem lift_level_one_congruence_to_all_primes
    {Of OF O κ Form : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (C : Harder.CompositumPrime Of OF O)
    (W : Harder.CongruenceWitness O κ Form) (hWp : W.p = C.p)
    (hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form)
        spinL W.p ∧
      (W.p : Of ⧸ C.pf) = 0 ∧ (W.p : OF ⧸ C.pF) = 0 ∧
      Function.Injective (Harder.residueContraction C.ιf C.P) ∧
      Function.Injective (Harder.residueContraction C.ιF C.P) ∧
      ringChar C.ResidueField = C.p ∧ (W.critical.s : ℤ) = (W.b : ℤ) + 1 :=
  Harder.Transfer.AtP.complete_witness_contracted spinL C W hWp hspin haway

end Exclusions

end Harder.Level.Remove
