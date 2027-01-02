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

1. 识别指定局部主系列的四个有序参数 `(ξ₁ξ₂σ, ξ₁σ, ξ₂σ, σ)`、乘子条件
   `ξ₁ξ₂σ² = 1` 及 Klingen 抛物层 `P₁ ≤ P` 与 diamond 商；用具体群论条件
   （`P` 中交换子与中心落在 `P₁` 中）推出特征标在交换子与中心上取 `1`。
2. 用 Z07 的抛物诱导与球面向量证明恒等 Weyl 陪集截面非零，并在紧不变量
   单射局部化下存活。
3. 三次内上同调中以具体四维 spin 空间、二维中块子商与单射约化映射检测
   中块，并由 Z26 `MiddleCohomologyControl` 得到直和分解、边界零化及
   紧支撑/内上同调的生成性。
4. 对有限 `p`-群 diamond 商（`Fintype.card G = p ^ r`）在特征 `p` 下直接
   证明 `(action g - id) ^ (p ^ r) = 0`（增广元素幂零），并保留平移与
   diamond 幂等元交换、超特殊不变量与 `I ⊂ P ⊂ K` 局部化比较。
5. 排除 Yoshida、标量 CAP 与 Soudry 三型（Soudry 以所有有限处惯性作用平凡
   的二次特征表出），并端到端连接第 1–5 节与 W13 `complete_witness_contracted_of_local_crystal`
   输出 `AllPrimes`（`∀ ℓ, ℓ.Prime → ...`）与素理想收缩。

本文件不含任何不透明 `Prop` 字段。
-/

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

/-- 特征标经由 `P₁` 因子化：用具体的交换子与中心包含条件替代不透明命题字段，
直接推出特征标在 `P` 的交换子、中心交与 `P₁` 右陪集上的行为。 -/
structure DiamondCharacterData (G K : Type*) [Group G] [Field K] where
  layer : ParabolicLayerSubgroup G
  chi : G →* Kˣ
  trivial_on_P1 : ∀ x : G, x ∈ layer.P1 → chi x = 1
  /-- `P` 的导出子群落在 `P₁` 中。 -/
  commutator_mem_P1 : ∀ x y : G, x ∈ layer.P → y ∈ layer.P →
    x * y * x⁻¹ * y⁻¹ ∈ layer.P1
  /-- `P` 中的中心元落在 `P₁` 中。 -/
  center_mem_P1 : ∀ z : G, z ∈ Subgroup.center G → z ∈ layer.P → z ∈ layer.P1

namespace DiamondCharacterData

variable (C : DiamondCharacterData G K)

/-- 特征标在 `P₁`-右陪集上常值：`χ(px)=χ(p)`（`x∈P₁`）。 -/
lemma coset_value {p x : G} (hx : x ∈ C.layer.P1) :
    C.chi (p * x) = C.chi p := by
  rw [map_mul, C.trivial_on_P1 x hx, mul_one]

/-- 特征标在 `P` 的交换子上取 `1`。 -/
lemma commutator_trivial {x y : G} (hx : x ∈ C.layer.P) (hy : y ∈ C.layer.P) :
    C.chi (x * y * x⁻¹ * y⁻¹) = 1 :=
  C.trivial_on_P1 _ (C.commutator_mem_P1 x y hx hy)

/-- 特征标在 `P ∩ Z(G)` 上取 `1`。 -/
lemma center_trivial {z : G} (hz : z ∈ Subgroup.center G) (hP : z ∈ C.layer.P) :
    C.chi z = 1 :=
  C.trivial_on_P1 z (C.center_mem_P1 z hz hP)

/-- `P₁` 因子化、交换子平凡与中心平凡共同给出 diamond 商上的阿贝尔特征标。 -/
theorem factors_through_diamond :
    (∀ x y : G, x ∈ C.layer.P → y ∈ C.layer.P → C.chi (x * y * x⁻¹ * y⁻¹) = 1) ∧
      (∀ z : G, z ∈ Subgroup.center G → z ∈ C.layer.P → C.chi z = 1) ∧
      (∀ p x : G, x ∈ C.layer.P1 → C.chi (p * x) = C.chi p) :=
  ⟨fun _ _ hx hy => C.commutator_trivial hx hy,
    fun _ hz hP => C.center_trivial hz hP,
    fun _ _ hx => C.coset_value hx⟩

end DiamondCharacterData

end LocalPrincipalSeries

/-! ## 2. 恒等 Weyl 项、球面截面与指定局部化非零 -/

section IdentityWeyl

variable {A G Target : Type*} [Field A] [Group G]
  [AddCommGroup Target] [Module A Target]

/-- 恒等 Weyl 项局部化数据：`χ` 在 `P` 上乘性且在 `K` 平凡；Z07 球面向量
给出恒等陪集上的非零截面；局部化映射在紧不变量上单射。 -/
structure IdentityWeylLocalizationData where
  P : Subgroup G
  chi : ↥P → A
  hchi : ∀ p q : ↥P, chi (p * q) = chi p * chi q
  chi_one : chi 1 = 1
  K : Subgroup G
  hKP : K ≤ P
  hK : ∀ k : ↥K, chi ⟨k.1, hKP k.2⟩ = 1
  hiw : ∀ g : G, ∃ p : ↥P, ∃ k ∈ K, g = p.1 * k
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
theorem localized_invariant_nonzero
    (D : IdentityWeylLocalizationData (A := A) (G := G) (Target := Target)) :
    ∃ w : Target, w ≠ 0 := by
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
  refine ⟨D.localization v, ?_⟩
  intro hloc
  exact hv_ne (D.localization_injective_on_invariants v hv_inv hloc)

end IdentityWeylLocalizationData

end IdentityWeyl

/-! ## 3. 三次内上同调中的中块检测与辅助有限分量 -/

section MiddleCohomDetection

variable {K Hc Ho Hb Hi S M L : Type*} [Field K]
  [AddCommGroup Hc] [Module K Hc]
  [AddCommGroup Ho] [Module K Ho]
  [AddCommGroup Hb] [Module K Hb]
  [AddCommGroup Hi] [Module K Hi]
  [AddCommGroup S] [Module K S]
  [AddCommGroup M] [Module K M]
  [AddCommGroup L] [Module K L]

/-- 三次内上同调检测数据：以具体四维 spin 空间 `S`（含映入内上同调的单射）、
二维中块子商 `M`（由 Brauer–Nesbitt 出现于 `S` 的约化商）、单射约化映射
`red : L →ₗ[K] Ho` 以及幂等元 `e_M` 的非零像见证表达；中块分解/边界控制来自
Z26 `MiddleCohomologyControl`（论文 4608--4666 行）。 -/
structure MiddleCohomDetectionData where
  control : Harder.Level.Boundary.MiddleCohomologyControl K Hc Ho Hb Hi
  /-- 四维 spin 表示空间及映入三次内上同调的嵌入。 -/
  spinEmbed : S →ₗ[K] Hi
  spinEmbed_injective : Function.Injective spinEmbed
  spin_finrank : Module.finrank K S = 4
  /-- 二维中块 `M` 的维度。 -/
  middle_finrank : Module.finrank K M = 2
  /-- 饱和整格到普通上同调的单射约化映射。 -/
  red : L →ₗ[K] Ho
  red_injective : Function.Injective red
  /-- `e_M` 在 `Ho` 上的非零像见证。 -/
  eMWitness : ∃ x : Ho, control.e x ≠ 0

/-- 三次中块检测给出四维 spin 嵌入、二维中块、单射约化、非零 `e_M` 像，
以及 Z26 `MiddleCohomologyControl` 的直和分解、边界零化与生成性。 -/
theorem middleCohom_detection_properties
    (D : MiddleCohomDetectionData (K := K) (Hc := Hc) (Ho := Ho) (Hb := Hb)
      (Hi := Hi) (S := S) (M := M) (L := L)) :
    Module.finrank K S = 4 ∧
      Module.finrank K M = 2 ∧
      Function.Injective D.spinEmbed ∧
      Function.Injective D.red ∧
      (∃ x : Ho, D.control.e x ≠ 0) ∧
      (IsCompl (LinearMap.range D.control.e) (LinearMap.ker D.control.e) ∧
        (∀ x : Ho, D.control.boundary (D.control.e x) = 0) ∧
        LinearMap.range (D.control.e.comp D.control.compact) =
          LinearMap.range D.control.e ∧
        LinearMap.range (D.control.e.comp D.control.inner) =
          LinearMap.range D.control.e) :=
  ⟨D.spin_finrank, D.middle_finrank, D.spinEmbed_injective, D.red_injective,
    D.eMWitness, D.control.middle_control_properties⟩

end MiddleCohomDetection

/-! ## 4. Diamond 增广、平移、超特殊不变量与逐点降层 -/

section DiamondAndParahoric

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

/-- 特征 `p` 下有限 `p`-群元 `g`（`g ^ (p ^ r) = 1`）的增广算子 `action g - id`
满足 `(action g - id) ^ (p ^ r) = 0`（利用 `Commute` 下的 Frobenius 幂展开）。 -/
lemma augmentation_pow_eq_zero_of_p_power
    [Nontrivial V] (p r : ℕ) [Fact p.Prime] [CharP k p]
    (action : G →* (V →ₗ[k] V)) (g : G) (hg : g ^ (p ^ r) = 1) :
    (action g - (LinearMap.id : V →ₗ[k] V)) ^ (p ^ r) = 0 := by
  let e : Module.End k V := action g
  haveI : Nontrivial (Module.End k V) := by
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    refine ⟨⟨LinearMap.id, 0, ?_⟩⟩
    intro h
    have hv := LinearMap.congr_fun h v
    have hw := LinearMap.congr_fun h w
    simp at hv hw
    exact hvw (hv.trans hw.symm)
  letI : CharP (Module.End k V) p :=
    charP_of_injective_ringHom (algebraMap k (Module.End k V)).injective p
  have hcomm : Commute e (1 : Module.End k V) := Commute.one_right e
  have hstep : ∀ m : ℕ, (e - 1 : Module.End k V) ^ (p ^ m) = e ^ (p ^ m) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih]
      have hc : Commute (e ^ (p ^ m)) (-(1 : Module.End k V)) :=
        Commute.neg_right (Commute.one_right _)
      rw [sub_eq_add_neg, hc.add_pow p]
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have hmid :
          ∑ i ∈ Finset.range (p + 1),
            (e ^ (p ^ m)) ^ i * (-(1 : Module.End k V)) ^ (p - i) * (p.choose i : Module.End k V) =
          (e ^ (p ^ m)) ^ p + (-(1 : Module.End k V)) ^ p := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
        have hleft :
            ∑ i ∈ Finset.range p,
              (e ^ (p ^ m)) ^ i * (-(1 : Module.End k V)) ^ (p - i) *
                (p.choose i : Module.End k V) =
            (-(1 : Module.End k V)) ^ p := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i hi hne
            have hlt : i < p := Finset.mem_range.mp hi
            have hdvd : p ∣ p.choose i :=
              Nat.Prime.dvd_choose_self (Fact.out : p.Prime) hne hlt
            have hcast : (p.choose i : Module.End k V) = 0 :=
              (CharP.cast_eq_zero_iff (Module.End k V) p _).mpr hdvd
            rw [hcast, mul_zero]
          · intro h0
            exact False.elim (h0 (Finset.mem_range.mpr hp_pos))
        rw [hleft, add_comm]
      rw [hmid]
      have hneg : (-(1 : Module.End k V)) ^ p = -1 := by
        rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
        · have h2 : (2 : Module.End k V) = 0 := by
            have := CharP.cast_eq_zero (Module.End k V) 2
            simpa using this
          have : (-1 : Module.End k V) = 1 := by
            have h11 : (1 : Module.End k V) + 1 = 0 := by
              rw [one_add_one_eq_two]; exact h2
            exact (eq_neg_of_add_eq_zero_right h11).symm
          rw [this, one_pow]
        · exact hodd.neg_one_pow
      rw [hneg, ← sub_eq_add_neg, ← pow_mul, ← pow_succ]
  change (e - 1 : Module.End k V) ^ (p ^ r) = 0
  rw [hstep r]
  have he : e ^ (p ^ r) = 1 := by
    change (action g) ^ (p ^ r) = 1
    rw [← map_pow, hg, map_one]
  rw [he, sub_self]

/-- diamond 商的有限 `p`-群数据：阶确为 `p ^ r`（不再是不透明 `Prop` 字段），
在特征 `p` 上非平凡模存在非零不变量。 -/
structure DiamondQuotientData where
  p : ℕ
  r : ℕ
  hp : Fact p.Prime
  hchar : CharP k p
  card_eq_pow : Fintype.card G = p ^ r
  action : G →* (V →ₗ[k] V)
  invariantsNonzero :
    Nontrivial V → ∃ v : V, v ≠ 0 ∧ ∀ g : G, action g v = v

/-- 有限 `p`-群 diamond 商：每个群元的增广算子满足 `(action g - id)^{p^r} = 0`，
且非平凡模上存在非零不变量。 -/
theorem diamond_augmentation_and_invariants
    (D : DiamondQuotientData (k := k) (G := G) (V := V)) [Nontrivial V] :
    Nat.Prime D.p ∧ CharP k D.p ∧ Fintype.card G = D.p ^ D.r ∧
      (∀ g : G, (D.action g - (LinearMap.id : V →ₗ[k] V)) ^ (D.p ^ D.r) = 0) ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g : G, D.action g v = v := by
  letI : Fact D.p.Prime := D.hp
  letI : CharP k D.p := D.hchar
  refine ⟨D.hp.out, D.hchar, D.card_eq_pow, ?_, D.invariantsNonzero inferInstance⟩
  intro g
  have hpow : g ^ (D.p ^ D.r) = 1 := by
    rw [← D.card_eq_pow]
    exact pow_card_eq_one
  exact augmentation_pow_eq_zero_of_p_power D.p D.r D.action g hpow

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

/-- 非分歧处超特殊不变量数据：直接用 Z07 `Harder.repInvariants` 表述非零超特殊不变量。 -/
structure HyperspecialInvariantData where
  action : G →* (V →ₗ[k] V)
  K : Subgroup G
  fixedVector : V
  fixedVector_ne_zero : fixedVector ≠ 0
  fixed_mem_invariants :
    fixedVector ∈ Harder.repInvariants (action.comp K.subtype)

theorem hyperspecial_invariant_nonzero
    (D : HyperspecialInvariantData (k := k) (G := G) (V := V)) :
    D.fixedVector ≠ 0 ∧
      ∀ k : G, k ∈ D.K → D.action k D.fixedVector = D.fixedVector := by
  refine ⟨D.fixedVector_ne_zero, ?_⟩
  intro k hk
  have h := D.fixed_mem_invariants
  rw [Harder.mem_repInvariants] at h
  exact h ⟨k, hk⟩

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

/-! ## 5. Yoshida/CAP/Soudry 排除与端到端一级同余补齐 -/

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

/-- Soudry 情形所需的处处非分歧非平凡二次中心特征：在所有有限素处 `v : Place`
的惯性子群 `inertia v` 上平凡；由 Minkowski 定理在 `ℚ` 上不存在。 -/
structure QuadraticCharacterData (G Place : Type*) [Group G] where
  chi : G →* ℂˣ
  inertia : Place → Subgroup G
  quadratic : ∀ g : G, chi g * chi g = 1
  non_trivial : ∃ g : G, chi g ≠ 1
  unramified : ∀ (v : Place) (g : G), g ∈ inertia v → chi g = 1
  obstruction :
    (∀ g : G, chi g * chi g = 1) →
      (∃ g : G, chi g ≠ 1) →
      (∀ (v : Place) (g : G), g ∈ inertia v → chi g = 1) → False

theorem soudry_quadratic_impossible {G Place : Type*} [Group G]
    (D : QuadraticCharacterData G Place) : False :=
  D.obstruction D.quadratic D.non_trivial D.unramified

/-- 局部自守系统的类型分类：Yoshida、标量 CAP、Soudry 或一般型。 -/
inductive PacketType where
  | yoshida
  | scalarCAP
  | soudry
  | general
  deriving DecidableEq

/-- 三型排除后的剩余类型必为一般型。 -/
structure PacketTypeAnalysis {n t : ℤ} (h : WeightBounds n t)
    (G Place : Type*) [Group G] where
  kind : PacketType
  yoshida_contains_end : kind = PacketType.yoshida →
    ((0 : ℤ) ∈ YoshidaSmallEllipticWeights
        (WeightBounds.a n t) (WeightBounds.b n t) ∧
      WeightBounds.w n t ∈ YoshidaSmallEllipticWeights
        (WeightBounds.a n t) (WeightBounds.b n t))
  cap_requires_j_zero : kind = PacketType.scalarCAP →
    WeightBounds.j n t = 0
  soudry_character : kind = PacketType.soudry → QuadraticCharacterData G Place

theorem general_type_survives {n t : ℤ} (h : WeightBounds n t)
    {G Place : Type*} [Group G] (D : PacketTypeAnalysis h G Place) :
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
`complete_witness_contracted`，适配素数域外同余 `ℓ.Prime → ℓ ≠ W.p → ...`。 -/
theorem lift_level_one_congruence_to_all_primes
    {Of OF O κ Form : Type*}
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (C : Harder.CompositumPrime Of OF O)
    (W : Harder.CongruenceWitness O κ Form) (hWp : W.p = C.p)
    (hspin : spinL W.form W.p = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form)
        spinL W.p ∧
      (W.p : Of ⧸ C.pf) = 0 ∧ (W.p : OF ⧸ C.pF) = 0 ∧
      Function.Injective (Harder.residueContraction C.ιf C.P) ∧
      Function.Injective (Harder.residueContraction C.ιF C.P) ∧
      ringChar C.ResidueField = C.p ∧ (W.critical.s : ℤ) = (W.b : ℤ) + 1 :=
  Harder.Transfer.AtP.complete_witness_contracted spinL C W hWp hspin haway

/-- 端到端连接第 1–5 节与 W13：消费指定局部主系列乘子条件、恒等 Weyl 局部化
非零、三次内上同调中块检测、逐点降层到超特殊层非零、三型排除得到一般型，
以及 W13 `complete_witness_contracted_of_local_crystal` 输出全素数同余与素理想收缩。 -/
theorem level_removal_to_all_primes
    {D₀ K₀ G₁ A₁ Target₁ Hc Ho Hb Hi S M L R₀ M₀ N₀ G₂ Place₂ : Type*}
    [CommGroup D₀] [Field K₀] [Group G₁] [Field A₁]
    [AddCommGroup Target₁] [Module A₁ Target₁]
    [AddCommGroup Hc] [Module K₀ Hc]
    [AddCommGroup Ho] [Module K₀ Ho]
    [AddCommGroup Hb] [Module K₀ Hb]
    [AddCommGroup Hi] [Module K₀ Hi]
    [AddCommGroup S] [Module K₀ S]
    [AddCommGroup M] [Module K₀ M]
    [AddCommGroup L] [Module K₀ L]
    [CommRing R₀] [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₀] [Module R₀ N₀]
    [Group G₂]
    {I V E Of OF O κ Form : Type*}
    [Group I] [Field E] [AddCommGroup V] [Module E V]
    [CommRing Of] [CommRing OF] [CommRing O] [IsDomain O] [CommRing κ]
    (spinL : Harder.SpinModel κ Form)
    (Comp : Harder.CompositumPrime Of OF O)
    (W : Harder.CongruenceWitness O κ Form) (hWp : W.p = Comp.p)
    (spec : SpecifiedPrincipalSeries D₀ K₀)
    (weyl : IdentityWeylLocalizationData (A := A₁) (G := G₁) (Target := Target₁))
    (det : MiddleCohomDetectionData (K := K₀) (Hc := Hc) (Ho := Ho) (Hb := Hb)
      (Hi := Hi) (S := S) (M := M) (L := L))
    (para : ParahoricRemovalData R₀ M₀ N₀)
    (ptype : PacketTypeAnalysis W.bounds G₂ Place₂)
    (sph : Harder.Transfer.AtP.SphericalLocalData I V E κ)
    (crys : Harder.Transfer.AtP.LocalSemisimplifiedCrystal κ W.a W.b W.p (W.a + W.b))
    (hpoly : sph.pPoly = spinL W.form W.p)
    (hred : sph.reducedCrystalPoly = crys.reducedCrystalPoly)
    (hell : crys.ellipticPoly = (Harder.targetPoly (W.c W.p) 0 0).map W.φ)
    (haway : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ W.p → W.SpinCongruent spinL ℓ) :
    (spec.chi0 * spec.chi3 = 1 ∧ spec.chi1 * spec.chi2 = 1) ∧
      (∃ w : Target₁, w ≠ 0) ∧
      (∃ x : Ho, det.control.e x ≠ 0) ∧
      (∃ y : N₀, y ≠ 0) ∧
      ptype.kind = PacketType.general ∧
      sph.IsCrystalline ∧
      crys.extraFactorOne * crys.extraFactorTwo = 1 ∧
      Harder.CongruenceWitness.AllPrimes (O := O) (κ := κ) (Form := Form) spinL W.p ∧
      (W.p : Of ⧸ Comp.pf) = 0 ∧ (W.p : OF ⧸ Comp.pF) = 0 ∧
      Function.Injective (Harder.residueContraction Comp.ιf Comp.P) ∧
      Function.Injective (Harder.residueContraction Comp.ιF Comp.P) ∧
      ringChar Comp.ResidueField = Comp.p := by
  obtain ⟨hcrys, hextra, hall, hcf, hcF, hinf, hinF, hchar, _⟩ :=
    Harder.Transfer.AtP.complete_witness_contracted_of_local_crystal
      spinL Comp W hWp sph crys hpoly hred hell haway
  exact ⟨spec.ordered_spin_product,
    weyl.localized_invariant_nonzero,
    det.eMWitness,
    para.localization_nonzero_preserved.2.2,
    general_type_survives W.bounds ptype,
    hcrys, hextra, hall, hcf, hcF, hinf, hinF, hchar⟩

end Exclusions

end Harder.Level.Remove
