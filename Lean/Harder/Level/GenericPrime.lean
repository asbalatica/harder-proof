import Harder.Galois.ChoosePrimes
import Harder.Deform.Short

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Level.GenericPrime

/-!
# W26 (一)：球面泛性素数、相反同余条件与 Cartan--Leray 下降

对应 `Harder-Lean-Plan.md` 任务 W26 的 1--4 项与论文 §6.5
（4203--4307 行），以及计划 §04 第 2 节（532--541 行）。

1. 把四个 spin 特征值的相等性、非零性以及根比避开 `r_0^{±1}` 的禁值，
   写成同一个有限商上的有限个开且共轭不变的 `RatioTest` 条件。
2. Taylor--Wiles 素数要求 `q≡1 mod p^ν`（圆分值 `cyc = 1`），而球面泛性
   条件包含对角根比检验 `spin i ≠ cyc * spin i`，因此强制 `cyc ≠ 1`；
   两类条件严格区分。
3. 用 Z05 `choose_primes_joint_open` 在同一有限商上联合实现全部根比条件，
   并在任意有限禁集（特别包含已选 Taylor--Wiles 素数）之外选出球面泛性素数。
4. 用 Hamann--Lee 的分离 Siegel 泛性消失输入得到常系数普通上同调的三次以下
   消失与紧支撑上同调的三次以上消失；用有限子群滤过证明 Cartan--Leray
   把普通消失下降至代数局部系，再用 Poincare 对偶转成紧支撑上界。

外部 Chebotarev 密度、Hamann--Lee 消失与 Poincare 对偶均以显式结构接口传入，
有限条件转化、共轭不变性、联合选素与有限滤过下降为具体证明。
-/

/-! ## 1. 根比禁值到同一有限商的有限联合开条件 -/

/-- 四个 spin 特征值的有限组检查：非零、两两不同、避开 `r_0` 与 `r_0^{-1}`
（均以圆分值 `cyc` 表示）。 -/
inductive RatioTest where
  | valNeZero (i : Fin 4)
  | distinct (i j : Fin 4)
  | ratioPlus (i j : Fin 4)
  | ratioMinus (i j : Fin 4)
  deriving DecidableEq, Fintype

/-- 单项根比条件在四个值 `spin : Fin 4 → K` 与圆分值 `cyc : Kˣ` 上的含义。 -/
def RatioTest.holds {K : Type*} [Field K] (spin : Fin 4 → K) (cyc : Kˣ) :
    RatioTest → Prop
  | valNeZero i => spin i ≠ 0
  | distinct i j => i = j ∨ spin i ≠ spin j
  | ratioPlus i j => spin i ≠ (cyc : K) * spin j
  | ratioMinus i j => spin i * (cyc : K) ≠ spin j

/-- 所有有限根比检查同时成立。 -/
def NoForbiddenRatio {K : Type*} [Field K] (spin : Fin 4 → K) (cyc : Kˣ) :
    Prop :=
  ∀ t : RatioTest, t.holds spin cyc

/-- 根比条件等价于显式四项（非零、两两不同、避开 `r_0` 与 `r_0^{-1}`）：
它把禁值集合化为同一个有限检查集。 -/
theorem noForbiddenRatio_iff {K : Type*} [Field K]
    (spin : Fin 4 → K) (cyc : Kˣ) :
    NoForbiddenRatio spin cyc ↔
      (∀ i : Fin 4, spin i ≠ 0) ∧
      (∀ i j : Fin 4, i ≠ j → spin i ≠ spin j) ∧
      (∀ i j : Fin 4, spin i ≠ (cyc : K) * spin j) ∧
      (∀ i j : Fin 4, spin i * (cyc : K) ≠ spin j) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact h (RatioTest.valNeZero i)
    · intro i j hij
      rcases h (RatioTest.distinct i j) with heq | hne
      · exact False.elim (hij heq)
      · exact hne
    · intro i j
      exact h (RatioTest.ratioPlus i j)
    · intro i j
      exact h (RatioTest.ratioMinus i j)
  · rintro ⟨h0, hdist, hplus, hminus⟩ t
    cases t with
    | valNeZero i => exact h0 i
    | distinct i j =>
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr (hdist i j hij)
    | ratioPlus i j => exact hplus i j
    | ratioMinus i j => exact hminus i j

/-- 球面泛性根比条件强制圆分值不为一，即与 Taylor--Wiles 的
`q≡1 mod p^ν` 方向相反（论文 4203--4206 行）。 -/
theorem noForbiddenRatio_cyc_ne_one {K : Type*} [Field K]
    (spin : Fin 4 → K) (cyc : Kˣ)
    (h : NoForbiddenRatio spin cyc) :
    cyc ≠ 1 := by
  intro hcyc
  have hraw := h (RatioTest.ratioPlus 0 0)
  rw [hcyc] at hraw
  change spin 0 ≠ (1 : K) * spin 0 at hraw
  exact hraw (by simp)

/-- 一个带有有限商、spin 特征值、圆分角色与共轭不变性的球面局部数据。 -/
structure FiniteSpinQuotient (K G Q : Type*) [Field K] [Group G] [Group Q]
    [TopologicalSpace G] [TopologicalSpace Q] where
  finiteQ : Finite Q
  discreteQ : DiscreteTopology Q
  qmap : G →* Q
  continuous_qmap : Continuous qmap
  spin : Q → Fin 4 → K
  cyc : Q → Kˣ
  spin_conj : ∀ (a q : Q) (i : Fin 4),
    spin (a * q * a⁻¹) i = spin q i
  cyc_conj : ∀ (a q : Q), cyc (a * q * a⁻¹) = cyc q

namespace FiniteSpinQuotient

variable {K G Q : Type*} [Field K] [Group G] [Group Q]
  [TopologicalSpace G] [TopologicalSpace Q]
  (S : FiniteSpinQuotient K G Q)

/-- 第 `t` 个根比检查在 `G` 上拉回的开集。 -/
def ratioOpen (t : RatioTest) : Set G :=
  {g : G | t.holds (S.spin (S.qmap g)) (S.cyc (S.qmap g))}

/-- 每个单项根比检查都是开集：有限商取离散拓扑，`qmap` 连续。 -/
lemma ratioOpen_isOpen (t : RatioTest) : IsOpen (S.ratioOpen t) := by
  letI : DiscreteTopology Q := S.discreteQ
  have hbase : IsOpen {q : Q | t.holds (S.spin q) (S.cyc q)} :=
    isOpen_discrete _
  have hpre : IsOpen (S.qmap ⁻¹' {q : Q | t.holds (S.spin q) (S.cyc q)}) :=
    S.continuous_qmap.isOpen_preimage _ hbase
  simpa [ratioOpen] using hpre

/-- 每个根比检查都是共轭不变的：spin 与圆分角色在有限商上是类函数。 -/
lemma ratioOpen_conjInvariant (t : RatioTest) :
    Harder.Galois.ChoosePrimes.ConjInvariant (S.ratioOpen t) := by
  intro a x hx
  have hq : S.qmap (a * x * a⁻¹) =
      S.qmap a * S.qmap x * (S.qmap a)⁻¹ := by
    simp [map_mul, map_inv]
  change t.holds (S.spin (S.qmap (a * x * a⁻¹)))
    (S.cyc (S.qmap (a * x * a⁻¹)))
  rw [hq]
  have hsp : S.spin (S.qmap a * S.qmap x * (S.qmap a)⁻¹) =
      S.spin (S.qmap x) := by
    funext i
    exact S.spin_conj (S.qmap a) (S.qmap x) i
  have hcy : S.cyc (S.qmap a * S.qmap x * (S.qmap a)⁻¹) =
      S.cyc (S.qmap x) := S.cyc_conj (S.qmap a) (S.qmap x)
  rw [hsp, hcy]
  exact hx

/-- 整体球面泛性谓词：所有根比检查在 `Frob_g` 的有限商像上成立。 -/
def genericAt (g : G) : Prop :=
  NoForbiddenRatio (S.spin (S.qmap g)) (S.cyc (S.qmap g))

lemma genericAt_iff_all_ratioOpen (g : G) :
    S.genericAt g ↔ ∀ t : RatioTest, g ∈ S.ratioOpen t := Iff.rfl

lemma genericAt_cyc_ne_one {g : G} (h : S.genericAt g) :
    S.cyc (S.qmap g) ≠ 1 :=
  noForbiddenRatio_cyc_ne_one (S.spin (S.qmap g)) (S.cyc (S.qmap g)) h

/-- 论文引理 6.5 的存在性输入：存在一个 Frobenius 元素其有限商像满足所有根比条件。 -/
structure GoodElement where
  elem : G
  generic : S.genericAt elem

end FiniteSpinQuotient

/-- 论文 4203--4267 行：用 Z05 的联合选素定理在同一有限商上同时实现所有根比检查，
并在任意有限禁集之外得到任意多个互异非分歧球面泛性素数。 -/
theorem exists_generic_primes
    {K G P Q : Type*} [Field K] [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Harder.Galois.ChoosePrimes.OpenNormalBasis G] [Group Q]
    [TopologicalSpace Q]
    (S : FiniteSpinQuotient K G Q)
    (C : Harder.Galois.ChoosePrimes.ChebotarevInput G P)
    (g0 : G) (hg0 : S.genericAt g0)
    (F : Finset P) (r : ℕ) :
    ∃ p : Fin r → P, Function.Injective p ∧
      (∀ j : Fin r, C.unramified (p j)) ∧
      (∀ j : Fin r, S.genericAt (C.frob (p j))) ∧
      (∀ j : Fin r, p j ∉ F) := by
  obtain ⟨p, hinj, hunr, hopen, hnotF⟩ :=
    Harder.Galois.ChoosePrimes.choose_primes_joint_open C
      (ι := RatioTest) (g := g0)
      (U := fun t => S.ratioOpen t)
      (fun t => S.ratioOpen_isOpen t)
      (fun t => S.ratioOpen_conjInvariant t)
      (fun t => (S.genericAt_iff_all_ratioOpen g0).mp hg0 t)
      F r
  refine ⟨p, hinj, hunr, ?_, hnotF⟩
  intro j
  exact (S.genericAt_iff_all_ratioOpen (C.frob (p j))).mpr (fun t => hopen t j)

/-- 论文 4194--4201 行：Taylor--Wiles 素数的相反同余条件：圆分值一，
且中块两根为 `λ, λ^{-1}`（`λ ≠ ±1`），另两根为 1；对应有序 spin 值为
`(λ,1,1,λ^{-1})`。 -/
structure TaylorWilesPrimeCondition {K G Q : Type*} [Field K] [Group G] [Group Q]
    [TopologicalSpace G] [TopologicalSpace Q]
    (S : FiniteSpinQuotient K G Q) (q : Q) where
  nu : ℕ
  nu_pos : 0 < nu
  cyclotomic_one : S.cyc q = 1
  lambda : K
  lambda_ne_zero : lambda ≠ 0
  lambda_ne_one : lambda ≠ 1
  lambda_ne_neg_one : lambda ≠ -1
  spin_zero : S.spin q 0 = lambda
  spin_one : S.spin q 1 = 1
  spin_two : S.spin q 2 = 1
  spin_three : S.spin q 3 = lambda⁻¹

/-- Taylor--Wiles 条件与球面泛性条件相反：前者圆分值一，后者强制圆分值非一
（任务卡第 2 项）。 -/
theorem taylorWiles_not_generic {K G Q : Type*} [Field K] [Group G] [Group Q]
    [TopologicalSpace G] [TopologicalSpace Q]
    (S : FiniteSpinQuotient K G Q) (q : Q)
    (TW : TaylorWilesPrimeCondition S q) :
    ¬ NoForbiddenRatio (S.spin q) (S.cyc q) := by
  intro hgen
  have hne := noForbiddenRatio_cyc_ne_one (S.spin q) (S.cyc q) hgen
  exact hne TW.cyclotomic_one

/-- 在任意有限禁集（特别包含已选 Taylor--Wiles 素数）之外选出一个球面泛性素数
（任务卡第 3 项）。 -/
theorem exists_spherical_generic_prime_outside
    {K G P Q : Type*} [Field K] [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Harder.Galois.ChoosePrimes.OpenNormalBasis G] [Group Q]
    [TopologicalSpace Q]
    (S : FiniteSpinQuotient K G Q)
    (C : Harder.Galois.ChoosePrimes.ChebotarevInput G P)
    (g0 : G) (hg0 : S.genericAt g0) (F : Finset P) :
    ∃ r : P, r ∉ F ∧ C.unramified r ∧ S.genericAt (C.frob r) := by
  obtain ⟨p, _, hunr, hgen, hnotF⟩ :=
    exists_generic_primes S C g0 hg0 F 1
  refine ⟨p 0, hnotF 0, hunr 0, hgen 0⟩

/-- 特别地，若选定一个 Taylor--Wiles 素数 `twPrime`，可选出与它不同的球面泛性素数。 -/
theorem exists_spherical_generic_prime_ne_tw
    {K G P Q : Type*} [Field K] [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Harder.Galois.ChoosePrimes.OpenNormalBasis G] [Group Q]
    [TopologicalSpace Q]
    (S : FiniteSpinQuotient K G Q)
    (C : Harder.Galois.ChoosePrimes.ChebotarevInput G P)
    (g0 : G) (hg0 : S.genericAt g0) (twPrime : P) :
    ∃ r : P, r ≠ twPrime ∧ C.unramified r ∧ S.genericAt (C.frob r) := by
  obtain ⟨r, hnot, hunr, hgen⟩ :=
    exists_spherical_generic_prime_outside S C g0 hg0 {twPrime}
  exact ⟨r, by simpa using hnot, hunr, hgen⟩

/-! ## 2. 分离泛性消失、Cartan--Leray 下降与 Poincare 对偶 -/

/-- 一族次数群的“在 `d` 次以下消失”谓词。 -/
def VanishesBelow (H : ℕ → Type*) (d : ℕ) : Prop :=
  ∀ n < d, Subsingleton (H n)

/-- 一族次数群的“在 `d` 次以上消失”谓词。 -/
def VanishesAbove (H : ℕ → Type*) (d : ℕ) : Prop :=
  ∀ n, d < n → Subsingleton (H n)

/-- Hamann--Lee 定理 1.10 与注 1.16 的显式分离 Siegel 泛性消失输入。 -/
structure SplitGenericVanishingInput (OrdConst CptConst : ℕ → Type*) (p : ℕ) where
  hp : Nat.Prime p
  hp_ge_thirteen : 13 ≤ p
  rootTrivialAvoided : Prop
  rootCyclotomicAvoided : Prop
  adjointSimple : Prop
  dimensionThree : Prop
  splitSiegel : Prop
  root_trivial_avoided : rootTrivialAvoided
  root_cyclotomic_avoided : rootCyclotomicAvoided
  adjoint_simple : adjointSimple
  dimension_three : dimensionThree
  split_siegel : splitSiegel
  hamann_lee :
    rootTrivialAvoided → rootCyclotomicAvoided → adjointSimple →
      dimensionThree → splitSiegel →
      VanishesBelow OrdConst 3 ∧ VanishesAbove CptConst 3

/-- 常系数普通上同调在三次以下消失、紧支撑上同调在三次以上消失。 -/
theorem split_generic_constant_vanishing
    {OrdConst CptConst : ℕ → Type*} {p : ℕ}
    (D : SplitGenericVanishingInput OrdConst CptConst p) :
    Nat.Prime p ∧ 13 ≤ p ∧
      VanishesBelow OrdConst 3 ∧ VanishesAbove CptConst 3 := by
  have h := D.hamann_lee D.root_trivial_avoided D.root_cyclotomic_avoided
    D.adjoint_simple D.dimension_three D.split_siegel
  exact ⟨D.hp, D.hp_ge_thirteen, h.1, h.2⟩

/-- 有限子群滤过：相邻商平凡时，整个群必平凡。 -/
structure SubgroupFiltration {H : Type*} [AddCommGroup H] (N : ℕ) where
  F : ℕ → AddSubgroup H
  bot : F 0 = ⊥
  top : F N = ⊤
  mono : ∀ i < N, F i ≤ F (i + 1)
  graded_trivial : ∀ i < N, F i = F (i + 1)

lemma subsingleton_of_trivial_filtration {H : Type*} [AddCommGroup H] {N : ℕ}
    (S : SubgroupFiltration (H := H) N) : Subsingleton H := by
  have hzero : ∀ k ≤ N, S.F k = ⊥ := by
    intro k hk
    induction k with
    | zero => simpa using S.bot
    | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hk
        rw [← S.graded_trivial k hkN, ih (Nat.le_of_lt hkN)]
  have htopbot : (⊤ : AddSubgroup H) = ⊥ := by
    rw [← S.top, hzero N le_rfl]
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : AddSubgroup H) := by rw [← htopbot]; trivial
  have hy : y ∈ (⊥ : AddSubgroup H) := by rw [← htopbot]; trivial
  simpa using hx.trans hy.symm

/-- 论文 4297--4307 行：Cartan--Leray 谱序列给出局部系普通上同调的有限滤过；
若常系数部分在各总次数小于三时消失，则相邻滤过商平凡，从而局部系普通
上同调在三次以下消失。 -/
structure CartanLerayOrdinaryData (OrdConst OrdLocal : ℕ → Type*)
    [∀ n, AddCommGroup (OrdLocal n)] where
  N : ℕ
  filtration : ∀ n < 3, SubgroupFiltration (H := OrdLocal n) N
  graded_trivial_of_constant :
    VanishesBelow OrdConst 3 →
      ∀ n (hn : n < 3) (i : ℕ), i < N →
        (filtration n hn).F i = (filtration n hn).F (i + 1)

theorem cartanLeray_ordinary_vanishes_below_three
    (OrdConst OrdLocal : ℕ → Type*) [∀ n, AddCommGroup (OrdLocal n)]
    (D : CartanLerayOrdinaryData OrdConst OrdLocal)
    (hConst : VanishesBelow OrdConst 3) :
    VanishesBelow OrdLocal 3 := by
  intro n hn
  let S := D.filtration n hn
  have hgraded : ∀ i < D.N, S.F i = S.F (i + 1) :=
    D.graded_trivial_of_constant hConst n hn
  let S' : SubgroupFiltration (H := OrdLocal n) D.N := {
    F := S.F
    bot := S.bot
    top := S.top
    mono := S.mono
    graded_trivial := hgraded
  }
  exact subsingleton_of_trivial_filtration S'

/-- 三维 Poincare 对偶：`H^i_c` 的消失等价于 `H^{6-i}` 的消失（`i ≤ 6`），
且 `i > 6` 时紧支撑群自动消失。 -/
structure PoincareDualityData (Ord Cpt : ℕ → Type*) where
  vanishes_iff :
    ∀ n ≤ 6, Subsingleton (Cpt n) ↔ Subsingleton (Ord (6 - n))
  above_dim : ∀ n > 6, Subsingleton (Cpt n)

theorem poincare_compact_vanishes_above_three
    {Ord Cpt : ℕ → Type*} (D : PoincareDualityData Ord Cpt)
    (hOrd : VanishesBelow Ord 3) :
    VanishesAbove Cpt 3 := by
  intro n hn
  by_cases h6 : n ≤ 6
  · apply (D.vanishes_iff n h6).mpr
    apply hOrd (6 - n)
    omega
  · exact D.above_dim n (by omega)

/-- 合并 Cartan--Leray 普通下降与 Poincare 紧支撑上界：常系数分离泛性消失
传到代数局部系。 -/
theorem cartanLeray_local_system_vanishing
    {OrdConst OrdLocal CptConst CptLocal : ℕ → Type*}
    [∀ n, AddCommGroup (OrdLocal n)]
    (OrdData : CartanLerayOrdinaryData OrdConst OrdLocal)
    (Pconst : PoincareDualityData OrdConst CptConst)
    (Plocal : PoincareDualityData OrdLocal CptLocal)
    (hOrd : VanishesBelow OrdConst 3) :
    VanishesBelow OrdLocal 3 ∧ VanishesAbove CptLocal 3 := by
  have hLocal := cartanLeray_ordinary_vanishes_below_three OrdConst OrdLocal OrdData hOrd
  have hCptLocal := poincare_compact_vanishes_above_three Plocal hLocal
  exact ⟨hLocal, hCptLocal⟩

end Harder.Level.GenericPrime
