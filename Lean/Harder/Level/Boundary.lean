import Harder.Deform.Short

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace Harder.Level.Boundary

/-!
# W26 (二)：Pink 边界限制、小权滤过、Levi 权与中块幂等元

对应 `Harder-Lean-Plan.md` 任务 W26 的 5--8 项与论文 §6.5
（4320--4527 行），以及计划 §04 第 2 节（541--551 行）。

1. 在主层共同水平 `N`（`3 ∣ N`、`p ∤ N`）与有限系数环上，把 Pink 定理 4.2.1
   的边界限制写成逐分支线性映射 `branchRestriction` 的直和；记录
   `U_N ⋊ Γ_ℓ`、`Γ_ℓ` 为同余核、`K_h(N)` 中心化与 Hochschild--Serre
   先 `U_N` 后 `Γ_ℓ` 的结构字段。
2. 用 Z06 的短权区间和小权滤过证明无扭结：若滤过各相邻商的扭结均为零，
   则全空间无扭结；并保留紧 Levi `D(ℤ_p)`-稳定的连续格及其 p-局部化到
   Lie 代数上同调的等变比较。
3. 计算 Klingen 层带符号 Levi 权 `(v,u)` 的 `d_0=(w-v-u)/2` 与低属权，
   证明 `d_0∈{0,w-u}` 且边界权对属于
   `{0,a},{0,b},{a,w},{b,w}`；零维层指数属于 `{0,a,b,w}`，故没有边界简单
   因子同时含短权 `0,w`。
4. 记录有限完备群环像中的幂等元提升 `e_M`，以及其上的中次上同调控制：
   idempotent 把上同调分解为像与核的直和，边界限制在 M-部分为零，紧支撑
   与特征零内上同调分别生成 M-部分。

外部有限系数 Pink、Polo--Tilouine 滤过、Taibi 等变比较与完备幂等元提升
按计划 §5 作为显式结构/蕴涵传入；线性代数分解、权算术与滤过无扭结结论
为具体证明。
-/

/-! ## 1. 主层分支上的有限系数 Pink 边界限制 -/

/-- 主层共同数据：`3 ∣ N` 消去稳定子，`p ∤ N`，且剩余表示限制在
`coverSubgroup`（对应 `E=ℚ(μ_N)`）上仍绝对单、覆盖域不交（论文 4327--4346 行）。 -/
structure PrincipalTameLevel (G E V : Type*) [Group G] [Field E]
    [AddCommGroup V] [Module E V] where
  p : ℕ
  N : ℕ
  hp : Nat.Prime p
  h3 : 3 ∣ N
  hpN : ¬ p ∣ N
  coverSubgroup : Subgroup G
  kernelSubgroup : Subgroup G
  rho : G →* (V →ₗ[E] V)
  residual_simple_on_cover :
    ∀ W : Submodule E V,
      (∀ g ∈ coverSubgroup, ∀ v ∈ W, rho g v ∈ W) → W = ⊥ ∨ W = ⊤
  cover_disjoint : coverSubgroup ⊔ kernelSubgroup = ⊤

lemma PrincipalTameLevel.coprime_p_N {G E V : Type*} [Group G] [Field E]
    [AddCommGroup V] [Module E V] (D : PrincipalTameLevel G E V) :
    Nat.Coprime D.p D.N :=
  D.hp.coprime_iff_not_dvd.mpr D.hpN

/-- 一个边界 Levi 分支：`D = GL_r × D_h`，其中 `gammaL` 是同余核 `modN.ker`，
`kh` 中心化 `gammaL`，且 `unipotent` 是正规子群（先取 `U_N` 再取 `Γ_ℓ`）。 -/
structure BoundaryLeviBranch (G Hmod : Type*) [Group G] [Group Hmod] where
  linearRank : ℕ
  lowerGenus : ℕ
  gammaL : Subgroup G
  kh : Subgroup G
  unipotent : Subgroup G
  modN : G →* Hmod
  gammaL_eq_ker : gammaL = modN.ker
  kh_centralises_gammaL : ∀ k ∈ kh, ∀ γ ∈ gammaL, k * γ = γ * k
  unipotent_normal : unipotent.Normal

/-- 有限系数环 `A` 上的 Pink 边界限制：限制映射到各分支系数模的直和，
且在未局部化的有限系数环 `[Finite A]` 上等于逐分支限制的乘积。 -/
structure PinkBoundaryRestriction
    (A H C Stratum G Hmod : Type*) [CommRing A] [Finite A]
    [AddCommGroup H] [Module A H]
    [AddCommGroup C] [Module A C]
    [Fintype Stratum] [Group G] [Group Hmod]
    {Gl E V : Type*} [Group Gl] [Field E] [AddCommGroup V] [Module E V]
    (D : PrincipalTameLevel Gl E V) where
  branch : Stratum → BoundaryLeviBranch G Hmod
  restriction : H →ₗ[A] (Stratum → C)
  branchRestriction : Stratum → H →ₗ[A] C
  pink_formula : ∀ (x : H) (s : Stratum),
    restriction x s = branchRestriction s x

namespace PinkBoundaryRestriction

variable {A H C Stratum G Hmod Gl E V : Type*} [CommRing A] [Finite A]
  [AddCommGroup H] [Module A H] [AddCommGroup C] [Module A C]
  [Fintype Stratum] [Group G] [Group Hmod]
  [Group Gl] [Field E] [AddCommGroup V] [Module E V]
  {D : PrincipalTameLevel Gl E V}
  (P : PinkBoundaryRestriction A H C Stratum G Hmod D)

/-- Pink 公式在单个分支上的显式取值。 -/
@[simp] lemma restriction_apply (x : H) (s : Stratum) :
    P.restriction x s = P.branchRestriction s x :=
  P.pink_formula x s

/-- 限制为零当且仅当它在所有分支上的分量均为零。 -/
lemma restriction_eq_zero_iff (x : H) :
    P.restriction x = 0 ↔ ∀ s : Stratum, P.branchRestriction s x = 0 := by
  constructor
  · intro h s
    have hs := congrFun h s
    simpa using hs
  · intro h
    funext s
    simpa using h s

/-- 若所有分支限制为零，则整体 Pink 边界限制为零。 -/
lemma restriction_eq_zero_of_branches {x : H}
    (h : ∀ s : Stratum, P.branchRestriction s x = 0) :
    P.restriction x = 0 :=
  (P.restriction_eq_zero_iff x).mpr h

/-- 边界分支的具体群论性质：同余核、中心化与幂零正规子群。 -/
lemma branch_properties (s : Stratum) :
    (P.branch s).gammaL = (P.branch s).modN.ker ∧
      (∀ k ∈ (P.branch s).kh, ∀ γ ∈ (P.branch s).gammaL, k * γ = γ * k) ∧
      (P.branch s).unipotent.Normal :=
  ⟨(P.branch s).gammaL_eq_ker,
    (P.branch s).kh_centralises_gammaL,
    (P.branch s).unipotent_normal⟩

end PinkBoundaryRestriction

/-! ## 2. 小权滤过无扭结与紧 Levi 等变连续格 -/

section TorsionFree

/-- 加法群的扭结自由：正整数倍为零蕴含元素为零。 -/
def TorsionFree (G : Type*) [AddCommGroup G] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : G, n • x = 0 → x = 0

/-- 两步短正合列的无扭结延拓引理。 -/
lemma torsionFree_of_exact {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C)
    (hinj : Function.Injective f)
    (hexact : ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b)
    (hA : TorsionFree A) (hC : TorsionFree C) :
    TorsionFree B := by
  intro n hn x hx
  have hg : g (n • x) = 0 := by rw [hx, map_zero]
  rw [map_nsmul] at hg
  have hgx : g x = 0 := hC n hn (g x) hg
  obtain ⟨a, ha⟩ := (hexact x).mp hgx
  have hnx : n • f a = 0 := by simpa [ha] using hx
  have hfa : f (n • a) = 0 := by simpa [map_nsmul] using hnx
  have hna : n • a = 0 := by
    apply hinj
    rw [hfa, map_zero]
  have ha0 : a = 0 := hA n hn a hna
  rw [← ha, ha0, map_zero]

/-- 子群及其商均无扭结时，全群无扭结。 -/
lemma torsionFree_subgroup_quotient {G : Type*} [AddCommGroup G] (F : AddSubgroup G)
    (hF : TorsionFree F) (hQ : TorsionFree (G ⧸ F)) :
    TorsionFree G := by
  let f : F →+ G := F.subtype
  let g : G →+ G ⧸ F :=
    { toFun := QuotientAddGroup.mk
      map_zero' := rfl
      map_add' := by intro x y; rfl }
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext hxy
  have hexact : ∀ b : G, g b = 0 ↔ ∃ a : F, f a = b := by
    intro b
    constructor
    · intro hb
      have hmem : b ∈ F := by
        have hb' : (QuotientAddGroup.mk b : G ⧸ F) = 0 := hb
        exact (QuotientAddGroup.eq_zero_iff b).mp hb'
      exact ⟨⟨b, hmem⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff (a : G)).mpr a.2
  exact torsionFree_of_exact f g hinj hexact hF hQ

/-- 小权滤过：有限子群滤过 `0=F_0 ≤ … ≤ F_N=G`，每层商均无扭结。 -/
structure TorsionFreeFiltration (G : Type*) [AddCommGroup G] (N : ℕ) where
  F : ℕ → AddSubgroup G
  bot : F 0 = ⊥
  top : F N = ⊤
  mono : ∀ i < N, F i ≤ F (i + 1)
  graded_torsionfree : ∀ i < N,
    TorsionFree (↥(F (i + 1)) ⧸ (F i).comap (F (i + 1)).subtype)

lemma tf_of_comap {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hA : TorsionFree A) :
    TorsionFree (↥(A.comap B.subtype)) := by
  let f : ↥(A.comap B.subtype) →+ ↥A :=
    { toFun := fun x => ⟨((x : ↥B) : G), x.2⟩
      map_zero' := rfl
      map_add' := by intro x y; rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥A => (z : G)) hxy
  intro n hn x hx
  apply hf
  have hfx : n • f x = f 0 := by
    apply Subtype.ext
    change n • ((x : ↥B) : G) = 0
    have hxB : n • (x : ↥B) = 0 := by
      have h : ((n • x : ↥(A.comap B.subtype)) : ↥B) = 0 :=
        congrArg Subtype.val hx
      change n • (x : ↥B) = 0 at h
      exact h
    have hval := congrArg (fun y : ↥B => (y : G)) hxB
    simpa using hval
  have hzero := hA n hn (f x) hfx
  exact Subtype.ext (congrArg Subtype.val hzero)

/-- 小权滤过各层无扭结，故全空间无扭结（论文 4383--4391 行）。 -/
lemma torsionFree_filtration_top {G : Type*} [AddCommGroup G] {N : ℕ}
    (S : TorsionFreeFiltration G N) : TorsionFree G := by
  have hF : ∀ k ≤ N, TorsionFree (S.F k) := by
    intro k hk
    induction k with
    | zero =>
        intro n hn x hx
        have hxbot : (x : G) ∈ (⊥ : AddSubgroup G) := S.bot ▸ x.2
        have hx0 : (x : G) = 0 := by simpa using hxbot
        exact Subtype.ext hx0
    | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hk
        have hGraded : TorsionFree (↥(S.F (k + 1)) ⧸
            (S.F k).comap (S.F (k + 1)).subtype) :=
          S.graded_torsionfree k hkN
        have hK : TorsionFree (↥((S.F k).comap (S.F (k + 1)).subtype)) :=
          tf_of_comap (ih (Nat.le_of_lt hkN))
        exact torsionFree_subgroup_quotient
          ((S.F k).comap (S.F (k + 1)).subtype) hK hGraded
  have hTop : TorsionFree (S.F N) := hF N le_rfl
  intro n hn x hx
  have hxTop : n • (⟨x, by rw [S.top]; trivial⟩ : ↥(S.F N)) = 0 := by
    apply Subtype.ext
    simpa using hx
  have hzero := hTop n hn _ hxTop
  exact congrArg Subtype.val hzero

/-- 小权滤过数据连同 Z06 短权区间条件：`w<p-1`，权重跳跃落在
`WeightInterval w` 内。 -/
structure SmallWeightFiltrationData (G : Type*) [AddCommGroup G]
    (w p : ℕ) where
  hp : Nat.Prime p
  hwp : w < p - 1
  N : ℕ
  filtration : TorsionFreeFiltration G N
  jumps : Finset ℕ
  jumps_mem : ∀ i ∈ jumps, i ∈ Harder.Deform.Short.WeightInterval w

/-- 论文 4383--4391 行：最大余根配对 `w<p-1` 的小权滤过使整上同调无扭结；
Z06 短权区间同时保证权重跳跃范围。 -/
theorem smallWeight_torsionFree
    {G : Type*} [AddCommGroup G] {w p : ℕ}
    (D : SmallWeightFiltrationData G w p) :
    TorsionFree G ∧ Nat.Prime p ∧ w < p - 1 ∧
      ∀ i ∈ D.jumps, i ∈ Harder.Deform.Short.WeightInterval w :=
  ⟨torsionFree_filtration_top D.filtration, D.hp, D.hwp, D.jumps_mem⟩

/-- 紧 Levi 等变的连续格：`D` 作用在整格 `T` 与 Lie 代数上同调 `V` 上，
局部化映射 `T → V` 单射且等变；`p^n • V` 落入 `T` 像中，对应 Taibi
引理 4.1(2) 与定理 11.1 的反演 `p` 比较（论文 4393--4406 行）。 -/
structure CompactLeviContinuousLattice (D T V : Type*) [Group D]
    [AddCommGroup T] [AddCommGroup V] (p : ℕ) where
  actionT : D → (T →+ T)
  actionT_one : ∀ x : T, actionT 1 x = x
  actionT_mul : ∀ (d e : D) (x : T), actionT (d * e) x = actionT d (actionT e x)
  actionV : D → (V →+ V)
  actionV_one : ∀ v : V, actionV 1 v = v
  actionV_mul : ∀ (d e : D) (v : V), actionV (d * e) v = actionV d (actionV e v)
  localize : T →+ V
  injective_localize : Function.Injective localize
  equivariant : ∀ (d : D) (x : T),
    localize (actionT d x) = actionV d (localize x)
  p_dense : ∀ v : V, ∃ n : ℕ, ∃ x : T, (p ^ n) • v = localize x

namespace CompactLeviContinuousLattice

variable {D T V : Type*} [Group D] [AddCommGroup T] [AddCommGroup V]
  {p : ℕ} (L : CompactLeviContinuousLattice D T V p)

lemma localize_injective : Function.Injective L.localize :=
  L.injective_localize

lemma localize_equivariant (d : D) (x : T) :
    L.localize (L.actionT d x) = L.actionV d (L.localize x) :=
  L.equivariant d x

/-- 局部化的等变性与 `p`-稠密性相容：若 `p^n v` 来自 `x`，则作用后
`p^n (d·v)` 来自 `d·x`。 -/
lemma localized_action_of_pow_eq_mul
    (d : D) (v : V) (n : ℕ) (x : T)
    (hv : (p ^ n) • v = L.localize x) :
    (p ^ n) • L.actionV d v = L.localize (L.actionT d x) := by
  calc (p ^ n) • L.actionV d v
      = L.actionV d ((p ^ n) • v) := by
          rw [map_nsmul]
    _ = L.actionV d (L.localize x) := by rw [hv]
    _ = L.localize (L.actionT d x) := (L.equivariant d x).symm

end CompactLeviContinuousLattice

end TorsionFree

/-! ## 3. Klingen/零维 Levi 权计算与边界简单因子 -/

section LeviWeights

/-- Klingen 层的带符号 Levi 权对：`u>0` 位于属一因子，`v` 为另一分量的
带符号值（论文 4447--4450 行）。 -/
def SignedKlingenPair (a b v u : ℤ) : Prop :=
  (u = a ∧ (v = b ∨ v = -b)) ∨ (u = b ∧ (v = a ∨ v = -a))

/-- 零维层的带符号排列：`(v,u)` 为 `(b,a)` 的符号排列（不强制 `u>0`）。 -/
def SignedZeroDimPair (a b v u : ℤ) : Prop :=
  ((v = b ∨ v = -b) ∧ (u = a ∨ u = -a)) ∨
  ((v = a ∨ v = -a) ∧ (u = b ∨ u = -b))

/-- `d_0 = (w-v-u)/2`（论文 4457--4459 行）。 -/
def leviTwist (w v u : ℤ) : ℤ := (w - v - u) / 2

/-- 边界权对 `{w-d_0-u, w-d_0}`（论文 4479--4485 行）。 -/
def boundaryWeightPair (w v u : ℤ) : Finset ℤ :=
  {w - leviTwist w v u - u, w - leviTwist w v u}

lemma div_two_of_eq_two_mul {x z : ℤ} (h : x = 2 * z) : x / 2 = z := by
  rw [h]
  omega

/-- Klingen 层：`d_0 ∈ {0, w-u}`。 -/
lemma klingen_d0_values {a b w v u : ℤ}
    (hw : w = a + b) (hpair : SignedKlingenPair a b v u) :
    leviTwist w v u = 0 ∨ leviTwist w v u = w - u := by
  rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu]
    rcases hv with hvb | hvnb
    · left
      unfold leviTwist
      rw [hvb, hw]
      apply div_two_of_eq_two_mul
      ring
    · right
      unfold leviTwist
      rw [hvnb, hw]
      apply div_two_of_eq_two_mul
      ring
  · rw [hu]
    rcases hv with hvb | hvnb
    · left
      unfold leviTwist
      rw [hvb, hw]
      apply div_two_of_eq_two_mul
      ring
    · right
      unfold leviTwist
      rw [hvnb, hw]
      apply div_two_of_eq_two_mul
      ring

/-- 带符号排列下 `d_0` 的具体取值。 -/
lemma signed_le_sign_case {a b w v u : ℤ}
    (hw : w = a + b) (hpair : SignedKlingenPair a b v u) :
    boundaryWeightPair w v u = {0, a} ∨
      boundaryWeightPair w v u = {0, b} ∨
      boundaryWeightPair w v u = {a, w} ∨
      boundaryWeightPair w v u = {b, w} := by
  rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu]
    rcases hv with hvb | hvnb
    · -- v=b,u=a: d0=0, pair {b,w}
      right; right; right
      rw [hvb, hw]
      have hd : leviTwist (a + b) b a = 0 := by
        unfold leviTwist
        apply div_two_of_eq_two_mul
        ring
      have h1 : (a + b) - a = b := by ring
      have h2 : (a + b) - 0 = a + b := by ring
      simp only [boundaryWeightPair, hd, h2, h1]
    · -- v=-b,u=a: d0=b, pair {0,a}
      left
      rw [hvnb, hw]
      have hd : leviTwist (a + b) (-b) a = b := by
        unfold leviTwist
        apply div_two_of_eq_two_mul
        ring
      have h1 : a - a = 0 := by ring
      have h2 : (a + b) - b = a := by ring
      simp only [boundaryWeightPair, hd, h2, h1]
  · rw [hu]
    rcases hv with hvb | hvnb
    · -- v=a,u=b: d0=0, pair {a,w}
      right; right; left
      rw [hvb, hw]
      have hd : leviTwist (a + b) a b = 0 := by
        unfold leviTwist
        apply div_two_of_eq_two_mul
        ring
      have h1 : (a + b) - b = a := by ring
      have h2 : (a + b) - 0 = a + b := by ring
      simp only [boundaryWeightPair, hd, h2, h1]
    · -- v=-a,u=b: d0=a, pair {0,b}
      right; left
      rw [hvnb, hw]
      have hd : leviTwist (a + b) (-a) b = a := by
        unfold leviTwist
        apply div_two_of_eq_two_mul
        ring
      have h1 : b - b = 0 := by ring
      have h2 : (a + b) - a = b := by ring
      simp only [boundaryWeightPair, hd, h2, h1]

/-- 零维层：指数 `(w-v-u)/2` 属于 `{0,a,b,w}`（论文 4486--4489 行）。 -/
lemma zeroDim_exponent_mem {a b w v u : ℤ}
    (hw : w = a + b) (hpair : SignedZeroDimPair a b v u) :
    leviTwist w v u ∈ ({0, a, b, w} : Finset ℤ) := by
  rcases hpair with ⟨hv, hu⟩ | ⟨hv, hu⟩
  · rcases hv with hvb | hvnb <;> rcases hu with hua | huna
    · -- v=b,u=a -> 0
      rw [hvb, hua, hw]
      have h0 : leviTwist (a + b) b a = 0 := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp
    · -- v=b,u=-a -> a
      rw [hvb, huna, hw]
      have h0 : leviTwist (a + b) b (-a) = a := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp
    · -- v=-b,u=a -> b
      rw [hvnb, hua, hw]
      have h0 : leviTwist (a + b) (-b) a = b := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp
    · -- v=-b,u=-a -> w
      rw [hvnb, huna, hw]
      have h0 : leviTwist (a + b) (-b) (-a) = a + b := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp
  · rcases hv with hva | hvna <;> rcases hu with hub | hunb
    · -- v=a,u=b -> 0
      rw [hva, hub, hw]
      have h0 : leviTwist (a + b) a b = 0 := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp
    · -- v=a,u=-b -> b
      rw [hva, hunb, hw]
      have h0 : leviTwist (a + b) a (-b) = b := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp
    · -- v=-a,u=b -> a
      rw [hvna, hub, hw]
      have h0 : leviTwist (a + b) (-a) b = a := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp
    · -- v=-a,u=-b -> w
      rw [hvna, hunb, hw]
      have h0 : leviTwist (a + b) (-a) (-b) = a + b := by
        unfold leviTwist; apply div_two_of_eq_two_mul; ring
      rw [h0]; simp

/-- 结合 `WeightBounds`：两类边界权对都不含同时出现的 `0,w`，因此短权
`{0,w}` 的不可约单模 `M` 不可能出现在边界简单因子中（论文 4479--4495 行）。 -/
theorem boundary_weights_do_not_contain_both_ends
    {n t : ℤ} (h : WeightBounds n t) {v u : ℤ}
    (hpair : SignedKlingenPair
      (WeightBounds.a n t) (WeightBounds.b n t) v u) :
    ¬ ((0 : ℤ) ∈ boundaryWeightPair (WeightBounds.w n t) v u ∧
      WeightBounds.w n t ∈ boundaryWeightPair (WeightBounds.w n t) v u) := by
  have hw : WeightBounds.w n t = WeightBounds.a n t + WeightBounds.b n t := rfl
  have ha := h.a_pos
  have hb := h.b_pos
  have hlt := h.a_lt_b
  have hsub := WeightBounds.w_eq_n_sub_one n t
  have hw_gt_b : WeightBounds.b n t < WeightBounds.w n t := by
    unfold WeightBounds.w
    omega
  have hpair_cases := signed_le_sign_case hw hpair
  intro hboth
  rcases hpair_cases with hp | hp | hp | hp
  · have hmem : WeightBounds.w n t ∈
        ({0, WeightBounds.a n t} : Finset ℤ) := by
      rw [← hp]; exact hboth.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | ha
    · omega
    · omega
  · have hmem : WeightBounds.w n t ∈
        ({0, WeightBounds.b n t} : Finset ℤ) := by
      rw [← hp]; exact hboth.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | hb
    · omega
    · omega
  · have hmem : (0 : ℤ) ∈
        ({WeightBounds.a n t, WeightBounds.w n t} : Finset ℤ) := by
      rw [← hp]; exact hboth.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ha | hw0
    · omega
    · omega
  · have hmem : (0 : ℤ) ∈
        ({WeightBounds.b n t, WeightBounds.w n t} : Finset ℤ) := by
      rw [← hp]; exact hboth.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hb | hw0
    · omega
    · omega

end LeviWeights

/-! ## 4. 中块幂等元提升与边界排除 -/

section IdempotentMiddle

/-- 完备群环像中的幂等元提升数据：剩余商中的本原幂等元 `eBar` 提升为
`e`，提升在层映射与 Hecke 算子作用下保持不变（论文 4504--4514 行）。 -/
structure IdempotentLiftingData (R B ιL ιH : Type*) [CommRing R] [CommRing B] where
  pi : R →+* B
  eBar : B
  eBar_idem : eBar * eBar = eBar
  e : R
  e_idem : e * e = e
  lift_e : pi e = eBar
  levelHom : ιL → (R →+* R)
  heckeHom : ιH → (R →+* R)
  commutes_level_maps : ∀ i : ιL, levelHom i e = e
  commutes_hecke : ∀ j : ιH, heckeHom j e = e

theorem idempotent_lifting_properties
    {R B ιL ιH : Type*} [CommRing R] [CommRing B]
    (D : IdempotentLiftingData R B ιL ιH) :
    D.e * D.e = D.e ∧ D.pi D.e = D.eBar ∧
      D.eBar * D.eBar = D.eBar ∧
      (∀ i : ιL, D.levelHom i D.e = D.e) ∧
      (∀ j : ιH, D.heckeHom j D.e = D.e) :=
  ⟨D.e_idem, D.lift_e, D.eBar_idem, D.commutes_level_maps, D.commutes_hecke⟩

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- 幂等线性自同态把 `V` 分解为像与核的直和。 -/
lemma linearMap_isCompl_range_ker_of_idem (e : V →ₗ[k] V)
    (he : e.comp e = e) :
    IsCompl (LinearMap.range e) (LinearMap.ker e) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · apply le_antisymm
    · intro x hx
      rw [Submodule.mem_inf] at hx
      rcases hx with ⟨hrange, hker⟩
      rcases LinearMap.mem_range.mp hrange with ⟨y, rfl⟩
      have hfix : e (e y) = e y := by
        have h := LinearMap.congr_fun he y
        simpa [LinearMap.comp_apply] using h
      have hzero : e (e y) = 0 := LinearMap.mem_ker.mp hker
      rw [← hfix]
      exact hzero
    · exact bot_le
  · rw [Submodule.eq_top_iff']
    intro x
    refine Submodule.mem_sup.mpr ⟨e x, LinearMap.mem_range_self e x,
      x - e x, LinearMap.mem_ker.mpr ?_, by abel⟩
    rw [map_sub]
    have hfix : e (e x) = e x := by
      have h := LinearMap.congr_fun he x
      simpa [LinearMap.comp_apply] using h
    rw [hfix, sub_self]

/-- 中次上同调控制数据：`e` 是 M-部分幂等元，边界限制在其像上为零；
紧支撑与特征零内上同调均生成该 M-部分（论文 4516--4527 行）。 -/
structure MiddleCohomologyControl
    (k Hc Ho Hb Hi : Type*) [Field k]
    [AddCommGroup Hc] [Module k Hc]
    [AddCommGroup Ho] [Module k Ho]
    [AddCommGroup Hb] [Module k Hb]
    [AddCommGroup Hi] [Module k Hi] where
  e : Ho →ₗ[k] Ho
  e_idem : e.comp e = e
  compact : Hc →ₗ[k] Ho
  boundary : Ho →ₗ[k] Hb
  inner : Hi →ₗ[k] Ho
  boundary_e_zero : ∀ x : Ho, boundary (e x) = 0
  compact_generates_e : LinearMap.range e ≤ LinearMap.range (e.comp compact)
  inner_generates_e : LinearMap.range e ≤ LinearMap.range (e.comp inner)

namespace MiddleCohomologyControl

variable {Hc Ho Hb Hi : Type*}
  [AddCommGroup Hc] [Module k Hc]
  [AddCommGroup Ho] [Module k Ho]
  [AddCommGroup Hb] [Module k Hb]
  [AddCommGroup Hi] [Module k Hi]
  (C : MiddleCohomologyControl k Hc Ho Hb Hi)

/-- 幂等元把普通上同调分解为 M-部分与正交补。 -/
lemma m_part_isCompl :
    IsCompl (LinearMap.range C.e) (LinearMap.ker C.e) :=
  linearMap_isCompl_range_ker_of_idem C.e C.e_idem

/-- 紧支撑上同调生成中块的 M-部分。 -/
lemma compact_range_eq_m_part :
    LinearMap.range (C.e.comp C.compact) = LinearMap.range C.e := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    exact LinearMap.mem_range_self C.e (C.compact x)
  · exact C.compact_generates_e

/-- 特征零内上同调生成中块的 M-部分。 -/
lemma inner_range_eq_m_part :
    LinearMap.range (C.e.comp C.inner) = LinearMap.range C.e := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    exact LinearMap.mem_range_self C.e (C.inner x)
  · exact C.inner_generates_e

/-- 边界限制在 M-部分上为零。 -/
lemma boundary_vanishes_on_m_part (x : Ho) :
    C.boundary (C.e x) = 0 :=
  C.boundary_e_zero x

/-- 中次上同调控制：像与核直和分解、边界在 M-部分为零，且紧支撑与内上同调
都分别生成同一 M-部分。 -/
theorem middle_control_properties :
    IsCompl (LinearMap.range C.e) (LinearMap.ker C.e) ∧
      (∀ x : Ho, C.boundary (C.e x) = 0) ∧
      LinearMap.range (C.e.comp C.compact) = LinearMap.range C.e ∧
      LinearMap.range (C.e.comp C.inner) = LinearMap.range C.e :=
  ⟨C.m_part_isCompl, C.boundary_vanishes_on_m_part,
    C.compact_range_eq_m_part, C.inner_range_eq_m_part⟩

end MiddleCohomologyControl

end IdempotentMiddle

end Harder.Level.Boundary
