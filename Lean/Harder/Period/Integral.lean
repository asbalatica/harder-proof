import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

import Harder.Core.Weights
import Harder.Core.Target
import Harder.Deform.Short

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

open scoped BigOperators

/-!
# W09 整周期的交格、像格与顶层滤过

对应 `Harder-Lean-Plan.md` 任务 W09（§02 算术、§11 修正）与论文 §10.2：

1. 辅助层四整 Kuga–Sato 模型：`P ⊆ I_KS ⊆ U ∩ P[1/p]`，由 `P` 的饱和性得
   `I_KS = P`；投影分母 `2·4·m!` 对 `p` 可逆。
2. 完美交替格上自伴有理正交投影的像格等于交格的对偶：`eL = Jᵛ`；
   二维交替配对矩阵 `[[0,u],[-u,0]]` 给出共同标量 `c = u⁻¹`。
3. 强可除格的像滤过与饱和滤过：由 `A' = B'` 推出
   `G^i = F^i + G^{i+1} + pG^i`，再用降归纳与 Nakayama 得 `F^i = G^i`。
4. 顶形式与 q 展开本原性：归一化 `a(1;f)=1` 与整 q 展开识别整交线。
5. 同一标量 `c` 作用于 Betti 两符号线与 de Rham 顶线，周期中约去。

算术与几何上游输入（光滑真 Kuga–Sato 模型、强可除性、Kodaira–Spencer、
q 展开原理）按计划 §5 作为显式结构数据与假设给出；格论、对偶、Nakayama、
本原性与标量消项均为具体证明。
-/

namespace Harder.Period.Integral

/-! ## 1. 辅助层四整 Kuga–Sato 模型、投影与对偶 -/

section LevelFour

variable {O : Type*} [CommRing O] [IsDomain O]

/-- 饱和子格的局部化判别：若 `P ≤ I` 且 `I` 中每个元素被 `ϖ` 的某次幂送入 `P`，
而 `P` 在环境中对非零标量饱和，则 `I = P`。这是论文 §10.2 中
`P ⊆ I_KS ⊆ U ∩ P[1/p]` 与 `P` 饱和（无 `ϖ` 扭结）推出 `I_KS = P` 的格论核心。 -/
theorem saturated_localized_eq {U : Type*} [AddCommGroup U] [Module O U]
    (P I : Submodule O U) (ϖ : O) (hϖ : ϖ ≠ 0)
    (hPI : P ≤ I)
    (hlocal : ∀ x : U, x ∈ I → ∃ n : ℕ, ϖ ^ n • x ∈ P)
    (hsat : ∀ (c : O) (x : U), c ≠ 0 → c • x ∈ P → x ∈ P) :
    I = P := by
  have hpow_sat : ∀ (n : ℕ) (x : U), ϖ ^ n • x ∈ P → x ∈ P := by
    intro n
    induction n with
    | zero =>
        intro x hx
        simpa using hx
    | succ n ih =>
        intro x hx
        have hmem : ϖ ^ n • x ∈ P := by
          apply hsat ϖ (ϖ ^ n • x) hϖ
          simpa [pow_succ', mul_smul] using hx
        exact ih x hmem
  refine le_antisymm ?_ hPI
  intro x hx
  rcases hlocal x hx with ⟨n, hn⟩
  exact hpow_sat n x hn

/-- 层四整模型的数据：投影分母的 `p` 可逆性、紧支像格 `P`、Kuga–Sato 像格
`I_KS`、局部化包含以及 `P` 的饱和性。 -/
structure LevelFourKS (O U : Type*) [CommRing O] [IsDomain O]
    [AddCommGroup U] [Module O U] where
  /-- 论文 §10.2 的 `m = n - 2`，其中 `n` 是权（8512、8759、8853 行）。 -/
  n : ℕ
  hn12 : 12 ≤ n
  m : ℕ
  hm : m = n - 2
  /-- 剩余特征的有理素数 `pNat`，满足 `pNat > n`，故 `pNat ≥ 13`。 -/
  pNat : ℕ
  hpNat : pNat.Prime
  hpn : n < pNat
  p : O
  hp0 : p ≠ 0
  /-- 投影分母 `2 · 4 · m!` 为可逆元（对应 `pNat ∤ 2·4·m!`）。 -/
  hdenom : IsUnit (2 * 4 * m.factorial : O)
  P : Submodule O U
  Iks : Submodule O U
  hPI : P ≤ Iks
  /-- `I_KS ⊆ U ∩ P[1/p]`：每个 Kuga–Sato 类在有限次除以 `p` 后落入 `P`。 -/
  hlocal : ∀ x : U, x ∈ Iks → ∃ n : ℕ, p ^ n • x ∈ P
  /-- `P` 饱和，即 `U / P` 无 `p` 扭结。 -/
  hsat : ∀ (c : O) (x : U), c ≠ 0 → c • x ∈ P → x ∈ P

namespace LevelFourKS

variable {O U : Type*} [CommRing O] [IsDomain O] [AddCommGroup U] [Module O U]
  (D : LevelFourKS O U)
include D

/-- 投影分母的各个因子均为单位。 -/
lemma two_isUnit : IsUnit (2 : O) := by
  have h24 : IsUnit (2 * 4 : O) := (IsUnit.mul_iff.mp D.hdenom).1
  exact (IsUnit.mul_iff.mp h24).1

lemma projector_denominator_unit : IsUnit (2 * 4 * D.m.factorial : O) := D.hdenom

/-- `m = n - 2 < pNat`：由权上界推出阶乘小于剩余特征素数（论文 8853 行
    `p ∤ 4n!` 的关键整数事实）。 -/
lemma m_lt_pNat : D.m < D.pNat := by
  calc
    D.m = D.n - 2 := D.hm
    _ ≤ D.n := Nat.sub_le _ _
    _ < D.pNat := D.hpn

/-- `pNat ∤ 2·4·m!`：由 `pNat > n ≥ 12` 与 `pNat ∣ m! ⇒ pNat ≤ m`
    实际推出，不再是与素数无关的孤立假设。 -/
lemma prime_not_dvd_denominator : ¬ D.pNat ∣ 2 * 4 * D.m.factorial := by
  intro h
  have hmlt := D.m_lt_pNat
  have hn12 := D.hn12
  have hpn := D.hpn
  have hge13 : 13 ≤ D.pNat := by omega
  have hfact : ¬ D.pNat ∣ D.m.factorial := by
    intro hf
    have hle : D.pNat ≤ D.m := D.hpNat.dvd_factorial.mp hf
    omega
  rcases (D.hpNat.dvd_mul.mp h) with h24 | hf
  · rcases (D.hpNat.dvd_mul.mp h24) with h2 | h4
    · have hle : D.pNat ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      omega
    · have hle : D.pNat ≤ 4 := Nat.le_of_dvd (by norm_num) h4
      omega
  · exact hfact hf

/-- 可逆分母给出的单位。 -/
noncomputable def projectorUnit : Oˣ := D.hdenom.unit

@[simp] lemma projectorUnit_val :
    (D.projectorUnit : O) = (2 * 4 * D.m.factorial : O) :=
  IsUnit.unit_spec D.hdenom

/-- 投影子归一化标量：`u⁻¹ · (2·4·m!) = 1`。这是 `hdenom` 在
    Kodaira–Spencer / Hecke 投影子归一化中的实际消费点。 -/
theorem projectorUnit_inv_mul_denominator :
    (↑D.projectorUnit⁻¹ : O) * (2 * 4 * D.m.factorial : O) = 1 := by
  rw [← D.projectorUnit_val, Units.inv_mul]

/-- 分母为单位时，除以 `2·4·m!` 是 `O` 上的可逆操作。 -/
theorem denominator_div_cancel (x : O) :
    (↑D.projectorUnit⁻¹ : O) * ((2 * 4 * D.m.factorial : O) * x) = x := by
  rw [← mul_assoc, D.projectorUnit_inv_mul_denominator, one_mul]

/-- 由饱和性与纯净性得到 `I_KS = P`，无需整 Hecke 投影子。 -/
theorem ks_image_eq_compact : D.Iks = D.P :=
  saturated_localized_eq D.P D.Iks D.p D.hp0 D.hPI D.hlocal D.hsat

/-- `P` 在 `U` 中饱和等价于商 `U ⧸ P` 无非零 `c` 扭结。 -/
theorem quotient_torsionfree (c : O) (hc : c ≠ 0) (x : U ⧸ D.P) (hx : c • x = 0) :
    x = 0 := by
  obtain ⟨y, rfl⟩ := (Submodule.mkQ_surjective (p := D.P) x)
  have hcy : c • y ∈ D.P := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa using hx
  exact (Submodule.Quotient.mk_eq_zero D.P).2 (D.hsat c y hc hcy)

end LevelFourKS

end LevelFour

/-! ## 2. 完美格上自伴投影：像格等于交格的对偶 -/

section SelfAdjoint

variable {O K V : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
  [FaithfulSMul O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- 整交替完美配对与有理自伴正交投影的数据。
`L` 为环境整格，`W` 为有理 `f`-和项，`e` 为有理正交投影，`J = L ∩ W` 为交格。
配对在 `L` 上整且完美，在 `V` 上非退化交替；`J` 为 `L` 的直和项（DVR 上商无扭）。 -/
structure SelfAdjointLattice where
  L : Submodule O V
  W : Submodule K V
  e : V →ₗ[K] V
  e_idem : ∀ x, e (e x) = e x
  e_range : LinearMap.range e = W
  pair : V →ₗ[K] Module.Dual K V
  pair_alt : ∀ x, pair x x = 0
  pair_injective : Function.Injective pair
  e_selfAdjoint : ∀ x y, pair (e x) y = pair x (e y)
  pairO : L →ₗ[O] Module.Dual O L
  pairO_apply : ∀ x y : L, algebraMap O K (pairO x y) = pair x y
  pairO_surjective : Function.Surjective pairO
  J : Submodule O L
  J_eq : ∀ x : L, x ∈ J ↔ (x : V) ∈ W
  J_compl : ∃ J' : Submodule O L, IsCompl J J'
  J_span : Submodule.span K {v : V | ∃ x : J, (x : V) = v} = W

namespace SelfAdjointLattice

variable (D : SelfAdjointLattice (O := O) (K := K) (V := V))

/-- 交替性推出斜对称性。 -/
lemma pair_skew (x y : V) : D.pair x y = -D.pair y x := by
  have h := D.pair_alt (x + y)
  simp only [map_add, LinearMap.add_apply] at h
  rw [D.pair_alt x, D.pair_alt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- 正交投影的像落在 `W`。 -/
lemma e_mem_W (x : V) : D.e x ∈ D.W := by
  rw [← D.e_range]
  exact ⟨x, rfl⟩

/-- `W` 上的向量被 `e` 固定。 -/
lemma e_fix_of_mem_W {x : V} (hx : x ∈ D.W) : D.e x = x := by
  rw [← D.e_range] at hx
  rcases hx with ⟨u, rfl⟩
  exact D.e_idem u

/-- 交格元素落在 `W`。 -/
lemma J_mem_W (x : D.J) : (x.1 : V) ∈ D.W :=
  (D.J_eq x.1).mp x.2

/-- 交格在 `W` 中张满。 -/
lemma J_span_mem_W {w : D.W} : (w : V) ∈ Submodule.span K {v : V | ∃ x : D.J, (x : V) = v} := by
  rw [D.J_span]
  exact w.2

/-- 交格上的整线性泛函：以配对实现。 -/
lemma pair_mem_integral (x : D.L) (z : D.J) :
    D.pair (z.1 : V) (x : V) ∈ O ∙ (1 : K) := by
  refine Submodule.mem_span_singleton.mpr ⟨-D.pairO x z.1, ?_⟩
  rw [Algebra.smul_def, map_neg, D.pairO_apply, D.pair_skew]
  ring

/-- 交格的对偶格：在 `W` 中与 `J` 配对取整值的向量。 -/
def integralDual : Submodule O D.W where
  carrier := {y | ∀ z : D.J, D.pair (z.1 : V) (y : V) ∈ O ∙ (1 : K)}
  zero_mem' := by
    intro z
    simp
  add_mem' := by
    intro y₁ y₂ hy₁ hy₂ z
    simpa only [Submodule.coe_add, map_add, LinearMap.add_apply] using
      Submodule.add_mem _ (hy₁ z) (hy₂ z)
  smul_mem' := by
    intro c y hy z
    have hc : (algebraMap O K c) ∈ O ∙ (1 : K) := by
      simpa [Algebra.smul_def] using
        (Submodule.smul_mem (O ∙ (1 : K)) c
          (Submodule.subset_span (by simp : (1 : K) ∈ ({(1 : K)} : Set K))))
    have hmul : D.pair (z.1 : V) ((c • y : D.W) : V) =
        (algebraMap O K c) * D.pair (z.1 : V) (y : V) := by
      change D.pair (z.1 : V) ((c : O) • (y : V)) =
        (algebraMap O K c) * D.pair (z.1 : V) (y : V)
      rw [← IsScalarTower.algebraMap_smul K c (y : V), map_smulₛₗ, RingHom.id_apply, smul_eq_mul]
    rw [hmul, ← Algebra.smul_def c (D.pair (z.1 : V) (y : V))]
    exact Submodule.smul_mem _ c (hy z)

/-- 投影像格：`eL` 在 `W` 中的整格。 -/
def imageLattice : Submodule O D.W where
  carrier := {y | ∃ x : D.L, D.e (x : V) = (y : V)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    intro y₁ y₂ hy₁ hy₂
    rcases hy₁ with ⟨x₁, hx₁⟩
    rcases hy₂ with ⟨x₂, hx₂⟩
    refine ⟨x₁ + x₂, ?_⟩
    simp only [Submodule.coe_add, map_add, hx₁, hx₂]
  smul_mem' := by
    intro c y hy
    rcases hy with ⟨x, hx⟩
    refine ⟨c • x, ?_⟩
    change D.e ((c : O) • (x : V)) = (c : O) • (y : V)
    rw [← IsScalarTower.algebraMap_smul K c (x : V), map_smulₛₗ, RingHom.id_apply,
        ← IsScalarTower.algebraMap_smul K c (y : V), hx]

/-- 主定理：完美格上自伴投影的像格等于交格的对偶，`eL = Jᵛ`。 -/
theorem imageLattice_eq_integralDual : D.imageLattice = D.integralDual := by
  ext y
  constructor
  · rintro ⟨x, hx⟩ z
    refine Submodule.mem_span_singleton.mpr ⟨-D.pairO x z.1, ?_⟩
    rw [Algebra.smul_def, map_neg, D.pairO_apply, mul_one]
    have h1 : D.pair (z.1 : V) (D.e (x : V)) = -D.pair (x : V) (z.1 : V) := by
      calc
        D.pair (z.1 : V) (D.e (x : V)) = -D.pair (D.e (x : V)) (z.1 : V) :=
          D.pair_skew _ _
        _ = -D.pair (x : V) (D.e (z.1 : V)) := by rw [D.e_selfAdjoint]
        _ = -D.pair (x : V) (z.1 : V) := by
          rw [D.e_fix_of_mem_W (D.J_mem_W z)]
    rw [hx] at h1
    exact h1.symm
  · intro hy
    change ∀ z : D.J, D.pair (z.1 : V) (y : V) ∈ O ∙ (1 : K) at hy
    -- 构造 `J` 上的整线性泛函并利用直和项延拓到 `L`。
    let φJ : D.J →ₗ[O] O :=
      { toFun := fun z => Classical.choose (Submodule.mem_span_singleton.mp (hy z))
        map_add' := by
          intro z₁ z₂
          apply FaithfulSMul.algebraMap_injective O K
          have hz₁ : algebraMap O K (Classical.choose (Submodule.mem_span_singleton.mp (hy z₁))) =
              D.pair (z₁.1 : V) (y : V) := by
            simpa [Algebra.smul_def] using
              Classical.choose_spec (Submodule.mem_span_singleton.mp (hy z₁))
          have hz₂ : algebraMap O K (Classical.choose (Submodule.mem_span_singleton.mp (hy z₂))) =
              D.pair (z₂.1 : V) (y : V) := by
            simpa [Algebra.smul_def] using
              Classical.choose_spec (Submodule.mem_span_singleton.mp (hy z₂))
          have hz₁₂ : algebraMap O K
              (Classical.choose (Submodule.mem_span_singleton.mp (hy (z₁ + z₂)))) =
              D.pair ((z₁ + z₂).1 : V) (y : V) := by
            simpa [Algebra.smul_def] using
              Classical.choose_spec (Submodule.mem_span_singleton.mp (hy (z₁ + z₂)))
          rw [map_add, hz₁₂, hz₁, hz₂]
          simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
        map_smul' := by
          intro c z
          apply FaithfulSMul.algebraMap_injective O K
          have hz : algebraMap O K (Classical.choose (Submodule.mem_span_singleton.mp (hy z))) =
              D.pair (z.1 : V) (y : V) := by
            simpa [Algebra.smul_def] using
              Classical.choose_spec (Submodule.mem_span_singleton.mp (hy z))
          have hcz : algebraMap O K
              (Classical.choose (Submodule.mem_span_singleton.mp (hy (c • z)))) =
              D.pair ((c • z).1 : V) (y : V) := by
            simpa [Algebra.smul_def] using
              Classical.choose_spec (Submodule.mem_span_singleton.mp (hy (c • z)))
          have hczv : (((c • z : D.J).1 : D.L) : V) =
              (algebraMap O K c) • ((z.1 : D.L) : V) := by
            change ((c • z.1 : D.L) : V) = (algebraMap O K c) • ((z.1 : D.L) : V)
            simp only [Submodule.coe_smul, ← IsScalarTower.algebraMap_smul K c]
          change algebraMap O K
              (Classical.choose (Submodule.mem_span_singleton.mp (hy (c • z)))) =
            algebraMap O K (c * Classical.choose (Submodule.mem_span_singleton.mp (hy z)))
          rw [map_mul, hcz, hz]
          rw [hczv, map_smulₛₗ, RingHom.id_apply]
          simp [Algebra.smul_def] }
    rcases D.J_compl with ⟨J', hcompl⟩
    let φL : D.L →ₗ[O] O := LinearMap.ofIsCompl hcompl φJ 0
    have hpairO'_surj : Function.Surjective (-D.pairO) := by
      intro ψ
      rcases D.pairO_surjective (-ψ) with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      ext z
      simpa using congrArg (fun f : Module.Dual O D.L => -f z) hx
    rcases hpairO'_surj φL with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hφJ (z : D.J) : algebraMap O K (φJ z) = D.pair (z.1 : V) (y : V) :=
      by simpa [φJ, Algebra.smul_def] using
        Classical.choose_spec (Submodule.mem_span_singleton.mp (hy z))
    have hpairJ : ∀ z : D.J, D.pair (z.1 : V) ((y : V) - D.e (x : V)) = 0 := by
      intro z
      have hφ : φJ z = φL z.1 := by
        simp [φL, LinearMap.ofIsCompl_apply_left]
      have hzx : algebraMap O K (φJ z) = D.pair (z.1 : V) (x : V) := by
        have hneg : algebraMap O K (-(D.pairO x z.1)) = D.pair (z.1 : V) (x : V) := by
          rw [map_neg, D.pairO_apply, D.pair_skew]
          simp
        rw [hφ, ← hx]
        exact hneg
      have hz_e : D.pair (z.1 : V) (D.e (x : V)) = D.pair (z.1 : V) (x : V) := by
        calc
          D.pair (z.1 : V) (D.e (x : V)) = -D.pair (D.e (x : V)) (z.1 : V) :=
            D.pair_skew _ _
          _ = -D.pair (x : V) (D.e (z.1 : V)) := by rw [D.e_selfAdjoint]
          _ = -D.pair (x : V) (z.1 : V) := by
            rw [D.e_fix_of_mem_W (D.J_mem_W z)]
          _ = D.pair (z.1 : V) (x : V) := (D.pair_skew _ _).symm
      rw [map_sub, ← hφJ z, hz_e, ← hzx, sub_self]
    let φ : V →ₗ[K] K :=
      { toFun := fun v => D.pair v ((y : V) - D.e (x : V))
        map_add' := by intro a b; simp [map_add, LinearMap.add_apply]
        map_smul' := by intro c a; simp [RingHom.id_apply, smul_eq_mul] }
    have hspan : ∀ v : V, D.pair v ((y : V) - D.e (x : V)) = 0 := by
      intro v
      have hle : Submodule.span K {u : V | ∃ z : D.J, (z : V) = u} ≤ LinearMap.ker φ := by
        apply Submodule.span_le.mpr
        rintro u ⟨z, rfl⟩
        exact hpairJ z
      have hev : D.e v ∈ Submodule.span K {u : V | ∃ z : D.J, (z : V) = u} := by
        rw [D.J_span]
        exact D.e_mem_W v
      have h0 : φ (D.e v) = 0 := hle hev
      have hwy : (y : V) - D.e (x : V) ∈ D.W :=
        D.W.sub_mem y.2 (D.e_mem_W (x : V))
      have hyfix : D.e ((y : V) - D.e (x : V)) = (y : V) - D.e (x : V) :=
        D.e_fix_of_mem_W hwy
      change D.pair (D.e v) ((y : V) - D.e (x : V)) = 0 at h0
      rwa [D.e_selfAdjoint, hyfix] at h0
    have hzero : (y : V) - D.e (x : V) = 0 := by
      apply D.pair_injective
      ext v
      rw [D.pair_skew, hspan v, neg_zero]
      simp
    exact (sub_eq_zero.mp hzero).symm

/-- 二维交替基下的共同标量：`J` 的配对矩阵为 `[[0,u],[-u,0]]` 时，
对偶格为 `u⁻¹` 倍的 `J`，即 `eL = cJ` 且 `c = u⁻¹`。 -/
theorem integralDual_eq_scalar_of_alt_basis
    (u : O) (hu : u ≠ 0) (b : Module.Basis (Fin 2) K D.W)
    (hb00 : D.pair ((b 0 : D.W) : V) ((b 0 : D.W) : V) = 0)
    (hb11 : D.pair ((b 1 : D.W) : V) ((b 1 : D.W) : V) = 0)
    (hb01 : D.pair ((b 0 : D.W) : V) ((b 1 : D.W) : V) = algebraMap O K u)
    (hbJ : ∀ i : Fin 2, ∃ z : D.J, (z.1 : V) = ((b i : D.W) : V))
    (hJ_span : ∀ z : D.J, ∃ A₀ A₁ : O,
      (z.1 : V) = ((A₀ • b 0 + A₁ • b 1 : D.W) : V)) :
    D.integralDual = Submodule.span O {((algebraMap O K u)⁻¹) • b 0,
      ((algebraMap O K u)⁻¹) • b 1} := by
  let U : K := algebraMap O K u
  let c : K := U⁻¹
  have hU0 : U ≠ 0 := by
    simpa [U] using (FaithfulSMul.algebraMap_injective O K).ne hu
  have hcu : c * U = 1 := inv_mul_cancel₀ hU0
  have huc : U * c = 1 := mul_inv_cancel₀ hU0
  have h10 : D.pair ((b 1 : D.W) : V) ((b 0 : D.W) : V) = -U := by
    rw [D.pair_skew, hb01]
  have hpair_b0 (A₀ A₁ : O) :
      D.pair ((A₀ • b 0 + A₁ • b 1 : D.W) : V) ((b 0 : D.W) : V) =
        -algebraMap O K A₁ * U := by
    have hvec : ((A₀ • b 0 + A₁ • b 1 : D.W) : V) =
        (algebraMap O K A₀) • ((b 0 : D.W) : V) +
        (algebraMap O K A₁) • ((b 1 : D.W) : V) := by
      simp only [Submodule.coe_add, ← IsScalarTower.algebraMap_smul K A₀,
        ← IsScalarTower.algebraMap_smul K A₁, Submodule.coe_smul_of_tower]
    rw [hvec]
    simp [map_add, Algebra.smul_def, hb00, h10, mul_neg, neg_mul]
  have hpair_b1 (A₀ A₁ : O) :
      D.pair ((A₀ • b 0 + A₁ • b 1 : D.W) : V) ((b 1 : D.W) : V) =
        algebraMap O K A₀ * U := by
    have hvec : ((A₀ • b 0 + A₁ • b 1 : D.W) : V) =
        (algebraMap O K A₀) • ((b 0 : D.W) : V) +
        (algebraMap O K A₁) • ((b 1 : D.W) : V) := by
      simp only [Submodule.coe_add, ← IsScalarTower.algebraMap_smul K A₀,
        ← IsScalarTower.algebraMap_smul K A₁, Submodule.coe_smul_of_tower]
    rw [hvec]
    simp [map_add, Algebra.smul_def, hb01, hb11, U]
  ext y
  constructor
  · intro hy
    change ∀ z : D.J, D.pair (z.1 : V) (y : V) ∈ O ∙ (1 : K) at hy
    have hy0 := Submodule.mem_span_singleton.mp (hy (Classical.choose (hbJ 0)))
    have hy1 := Submodule.mem_span_singleton.mp (hy (Classical.choose (hbJ 1)))
    let x₀ : K := b.repr y 0
    let x₁ : K := b.repr y 1
    have hy_decomp : y = x₀ • b 0 + x₁ • b 1 := by
      rw [← b.sum_repr y, Fin.sum_univ_two]
    have hpair0 : D.pair ((b 0 : D.W) : V) (y : V) = x₁ * U := by
      rw [show (y : V) = x₀ • ((b 0 : D.W) : V) + x₁ • ((b 1 : D.W) : V) by
        simp [hy_decomp]]
      simp [hb00, hb01, mul_comm, U]
    have hpair1 : D.pair ((b 1 : D.W) : V) (y : V) = -x₀ * U := by
      rw [show (y : V) = x₀ • ((b 0 : D.W) : V) + x₁ • ((b 1 : D.W) : V) by
        simp [hy_decomp]]
      simp [h10, hb11, mul_comm]
    rcases hy0 with ⟨a₀, ha₀⟩
    rcases hy1 with ⟨a₁, ha₁⟩
    have ha₀' : algebraMap O K a₀ = x₁ * U := by
      simpa [Algebra.smul_def] using ha₀.trans
        (by rw [Classical.choose_spec (hbJ 0), hpair0])
    have ha₁' : algebraMap O K a₁ = -(x₀ * U) := by
      have h := ha₁.trans (by rw [Classical.choose_spec (hbJ 1), hpair1])
      rw [Algebra.smul_def, mul_one] at h
      rw [h]
      ring
    have hx₁ : x₁ = algebraMap O K a₀ * c := by
      rw [ha₀', mul_assoc, huc, mul_one]
    have hx₀ : x₀ = -(algebraMap O K a₁) * c := by
      rw [ha₁', neg_neg, mul_assoc, huc, mul_one]
    rw [hy_decomp, hx₀, hx₁]
    apply Submodule.add_mem
    · have heq : (-(algebraMap O K a₁) * c) • b 0 = (-a₁) • (c • b 0) := by
        rw [← IsScalarTower.algebraMap_smul K (-a₁) (c • b 0), map_neg, smul_smul]
      rw [heq]
      exact Submodule.smul_mem _ (-a₁) (Submodule.subset_span (by simp [c, U]))
    · have heq : (algebraMap O K a₀ * c) • b 1 = a₀ • (c • b 1) := by
        rw [← IsScalarTower.algebraMap_smul K a₀ (c • b 1), smul_smul]
      rw [heq]
      exact Submodule.smul_mem _ a₀ (Submodule.subset_span (by simp [c, U]))
  · intro hy z
    rcases hJ_span z with ⟨A₀, A₁, hz⟩
    have hmem : y ∈ Submodule.span O ({c • b 0, c • b 1} : Set D.W) := by
      simpa [c, U] using hy
    let ψ : D.W →ₗ[O] K := (D.pair (z.1 : V)).comp D.W.subtype
    have hgen0 : ψ (c • b 0) ∈ O ∙ (1 : K) := by
      change D.pair (z.1 : V) (c • ((b 0 : D.W) : V)) ∈ O ∙ (1 : K)
      rw [hz, map_smulₛₗ, RingHom.id_apply, hpair_b0]
      refine Submodule.mem_span_singleton.mpr ⟨-A₁, ?_⟩
      rw [Algebra.smul_def, map_neg, mul_one]
      calc
        -algebraMap O K A₁ = -algebraMap O K A₁ * (c * U) := by rw [hcu, mul_one]
        _ = c * (-algebraMap O K A₁ * U) := by ring
    have hgen1 : ψ (c • b 1) ∈ O ∙ (1 : K) := by
      change D.pair (z.1 : V) (c • ((b 1 : D.W) : V)) ∈ O ∙ (1 : K)
      rw [hz, map_smulₛₗ, RingHom.id_apply, hpair_b1]
      refine Submodule.mem_span_singleton.mpr ⟨A₀, ?_⟩
      rw [Algebra.smul_def, mul_one]
      calc
        algebraMap O K A₀ = algebraMap O K A₀ * (c * U) := by rw [hcu, mul_one]
        _ = c * (algebraMap O K A₀ * U) := by ring
    have hle : Submodule.span O ({c • b 0, c • b 1} : Set D.W) ≤
        (O ∙ (1 : K)).comap ψ := by
      apply Submodule.span_le.mpr
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hgen0
      · exact hgen1
    exact hle hmem

end SelfAdjointLattice

end SelfAdjoint

/-! ## 3. 强可除性、缩放格与 Nakayama：像滤过 = 饱和滤过 -/

section StronglyDivisible

variable {R K V : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [FaithfulSMul R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  (ϖ : R)

/-- 由 `K` 中可逆标量 `c` 给出的 `R`-线性缩放映射。 -/
def scaleMap (c : K) : V →ₗ[R] V where
  toFun := fun x => c • x
  map_add' := by intro x y; exact smul_add c x y
  map_smul' := by
    intro r x
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul K r x,
        ← IsScalarTower.algebraMap_smul K r (c • x)]
    rw [smul_smul, smul_smul, mul_comm]

lemma scaleMap_mul (c d : K) (x : V) :
    scaleMap (R := R) (c * d) x = scaleMap (R := R) c (scaleMap (R := R) d x) := by
  change (c * d) • x = c • (d • x)
  exact (smul_smul c d x).symm

lemma scaleMap_pow_nat (p : Kˣ) (hp : (p : K) = algebraMap R K ϖ) (n : ℕ) (x : V) :
    (p : K) ^ (n : ℤ) • x = ϖ ^ n • x := by
  rw [zpow_natCast, hp, ← map_pow]
  exact IsScalarTower.algebraMap_smul K (ϖ ^ n) x

/-- `G` 单调递减时 `G j ≤ G i`（`i ≤ j`）。 -/
lemma hGmono_le (G : ℕ → Submodule R V) (hGmono : ∀ k, G (k + 1) ≤ G k)
    {i j : ℕ} (hij : i ≤ j) : G j ≤ G i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact le_trans (hGmono j) ih

/-- 第 `i` 层滤过的 `p^{-i}` 缩放格。 -/
def scaledLattice (p : Kˣ) (F : Submodule R V) (i : ℕ) : Submodule R V :=
  F.map (scaleMap (R := R) ((p : K) ^ (-(i : ℤ))))

/-- 有限截断的缩放格之和 `A' = ∑_i p^{-i} F^i`。 -/
def scaledSup (p : Kˣ) (F : ℕ → Submodule R V) (N : ℕ) : Submodule R V :=
  (Finset.range (N + 1)).sup (fun i => scaledLattice p (F i) i)

/-- 有限上确界中元素的逐项分解。 -/
lemma mem_finset_sup_exists_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Submodule R V) :
    ∀ {x : V}, x ∈ s.sup f →
      ∃ g : ι → V, (∀ i ∈ s, g i ∈ f i) ∧ (∀ i ∉ s, g i = 0) ∧ ∑ i ∈ s, g i = x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x hx
      simp only [Finset.sup_empty, Submodule.mem_bot] at hx
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp [hx]
  | @insert a s ha ih =>
      intro x hx
      rw [Finset.sup_insert, Submodule.mem_sup] at hx
      rcases hx with ⟨y, hy, z, hz, rfl⟩
      rcases ih hz with ⟨g, hg, hg0, hgsum⟩
      refine ⟨fun i => if i = a then y else g i, ?_, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · simp [hy]
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [hia, hg i hi]
      · intro i hi
        have hia : i ≠ a := by
          intro h
          exact hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simp [hia, hg0 i his]
      · have hsum_s : (∑ i ∈ s, (if i = a then y else g i)) = ∑ i ∈ s, g i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [hia]
        rw [Finset.sum_insert ha, hsum_s, hgsum]
        simp

/-- 整环境格 `L` 内的饱和性：`y` 只遍历整格元素，不遍历整个有理空间 `V`。
    论文中的 `G^i = D' ∩ Fil^i(D'[1/p])` 在 `D'` 中饱和；对整个 `V` 量化会
    要求每个 `G^i` 对除以 `p` 封闭，连 `D'=R ⊂ K` 都不满足
    （`y=p⁻¹` 满足 `p y∈R` 而 `y∉R`，见原审查 #13）。 -/
def SaturatedInLattice (p : Kˣ) (L : Submodule R V) (G : ℕ → Submodule R V) : Prop :=
  ∀ i (y : L) (n : ℕ), (p : K) ^ n • (y : V) ∈ G i → (y : V) ∈ G i

/-- 由 `A' = B'`（强可除性与弱可容性给出 determinant 估值相等 `t_N = t_H` 之后）
推出逐级递推 `G^i = F^i + G^{i+1} + pG^i`。`L` 是整环境格 `D'`：
每个 `F^i ≤ G^i ≤ L`，有限生成与饱和性都只在 `L` 内使用。
论文中「高指标项之和由相减得整」对应下面的 `hhigh_L`；饱和性只作用于
这个组合项与低指标组合项，不对每个可能不整的有理项单独使用。 -/
theorem saturated_step_of_scaled_sup_eq (p : Kˣ) (hp : (p : K) = algebraMap R K ϖ)
    (F G : ℕ → Submodule R V) (L : Submodule R V) (N : ℕ)
    (hFG : ∀ i, F i ≤ G i)
    (hGmono : ∀ i, G (i + 1) ≤ G i)
    (hGleL : ∀ i, G i ≤ L)
    (hGsat : SaturatedInLattice p L G)
    (hAB : scaledSup p F N = scaledSup p G N) :
    ∀ i < N, G i ≤ F i ⊔ G (i + 1) ⊔ (Ideal.span {ϖ} : Ideal R) • G i := by
  intro i hi x hx
  have hxi : (p : K) ^ (-(i : ℤ)) • x ∈ scaledSup p G N :=
    (Finset.le_sup (s := Finset.range (N + 1))
      (f := fun j => scaledLattice p (G j) j)
      (Finset.mem_range.mpr (Nat.lt_trans hi (Nat.lt_succ_self N)))) ⟨x, hx, rfl⟩
  rw [← hAB] at hxi
  rcases mem_finset_sup_exists_sum (Finset.range (N + 1))
      (fun j => scaledLattice p (F j) j) hxi with ⟨g, hg, hg0, hgsum⟩
  -- 把每一项写成 `p^{-j} • f_j`，`f_j ∈ F j`。
  have hex : ∀ j ∈ Finset.range (N + 1), ∃ f : V, f ∈ F j ∧
      (p : K) ^ (-(j : ℤ)) • f = g j := by
    intro j hj
    exact hg j hj
  classical
  let f : ℕ → V := fun j => if hj : j ∈ Finset.range (N + 1) then
    (p : K) ^ (j : ℤ) • g j else 0
  have hf_mem : ∀ j ∈ Finset.range (N + 1), f j ∈ F j := by
    intro j hj
    rcases hex j hj with ⟨f₀, hf₀, hgj⟩
    have hfj : f j = f₀ := by
      simp only [f, dite_eq_left hj, ← hgj, smul_smul]
      rw [← zpow_add₀ (Units.ne_zero p)]
      have : (j : ℤ) + -(j : ℤ) = 0 := add_neg_cancel _
      rw [this, zpow_zero, one_smul]
    rw [hfj]
    exact hf₀
  -- 每个 `f_j ∈ F j ≤ G j ≤ L`；注意 `g_j = p^{-j} f_j` 一般不整，
  -- 我们不要求 `g_j ∈ L`（论文中 `A' ⊆ D'[1/p]`）。
  have hf_in_L : ∀ j ∈ Finset.range (N + 1), f j ∈ L := by
    intro j hj
    exact hGleL j (hFG j (hf_mem j hj))
  have hg_eq : ∀ j ∈ Finset.range (N + 1), g j = (p : K) ^ (-(j : ℤ)) • f j := by
    intro j hj
    simp only [f, dite_eq_left hj, smul_smul]
    rw [← zpow_add₀ (Units.ne_zero p)]
    have : -(j : ℤ) + (j : ℤ) = 0 := neg_add_cancel _
    rw [this, zpow_zero, one_smul]
  -- 两边同乘 `p^i` 得 `x = ∑_j p^{i-j} f_j`。
  have hxsum : x = ∑ j ∈ Finset.range (N + 1),
      (p : K) ^ ((i : ℤ) - (j : ℤ)) • f j := by
    have h := congrArg (fun y : V => (p : K) ^ (i : ℤ) • y) hgsum
    rw [Finset.smul_sum] at h
    have hleft : (p : K) ^ (i : ℤ) • ((p : K) ^ (-(i : ℤ)) • x) = x := by
      rw [smul_smul, ← zpow_add₀ (Units.ne_zero p), add_neg_cancel, zpow_zero, one_smul]
    rw [hleft] at h
    refine h.symm.trans ?_
    apply Finset.sum_congr rfl
    intro j hj
    rw [hg_eq j hj, smul_smul, ← zpow_add₀ (Units.ne_zero p)]
    congr 1
  -- 把和拆成低指标 `j < i`、中心项 `j = i` 与高指标 `j > i` 三部分。
  let s : Finset ℕ := Finset.range (N + 1)
  let term : ℕ → V := fun j => (p : K) ^ ((i : ℤ) - (j : ℤ)) • f j
  have hi_mem : i ∈ s := Finset.mem_range.mpr (Nat.lt_trans hi (Nat.lt_succ_self N))
  have hterm_i : term i ∈ F i := by
    dsimp [term]
    simpa using (hf_mem i hi_mem)
  let s' : Finset ℕ := s.erase i
  let low : Finset ℕ := s'.filter (fun j => j < i)
  let high : Finset ℕ := s'.filter (fun j => ¬ j < i)
  have hsplit_s' : (∑ j ∈ s', term j) =
      (∑ j ∈ low, term j) + (∑ j ∈ high, term j) := by
    have h := Finset.sum_filter_add_sum_filter_not s' (fun j => j < i) term
    simpa [low, high] using h.symm
  have hsplit : (∑ j ∈ s, term j) =
      term i + (∑ j ∈ low, term j) + (∑ j ∈ high, term j) := by
    have h := Finset.sum_erase_add s term hi_mem
    have h' : (∑ j ∈ s, term j) = (∑ j ∈ s', term j) + term i := by
      simpa [s'] using h.symm
    rw [h', hsplit_s']
    abel
  have hterm_i_G : term i ∈ G i := hFG i hterm_i
  let lowY : V := ∑ j ∈ low, (p : K) ^ ((i : ℤ) - (j : ℤ) - 1) • f j
  have hlow_eq_p : (∑ j ∈ low, term j) = (p : K) • lowY := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < i := (Finset.mem_filter.mp hj).2
    dsimp [term, lowY]
    calc
      (p : K) ^ ((i : ℤ) - (j : ℤ)) • f j
          = ((p : K) ^ (1 : ℤ) * (p : K) ^ ((i : ℤ) - (j : ℤ) - 1)) • f j := by
              rw [← zpow_add₀ (Units.ne_zero p)]
              have hExp : (i : ℤ) - (j : ℤ) = 1 + ((i : ℤ) - (j : ℤ) - 1) := by omega
              exact congrArg (fun e : ℤ => (p : K) ^ e • f j) hExp
      _ = (p : K) • ((p : K) ^ ((i : ℤ) - (j : ℤ) - 1) • f j) := by
              rw [zpow_one, smul_smul]
  have hlow_eq : (∑ j ∈ low, term j) = ϖ • lowY := by
    rw [hlow_eq_p, hp, IsScalarTower.algebraMap_smul]
  have hx_eq : x = term i + (∑ j ∈ low, term j) + (∑ j ∈ high, term j) := by
    rw [show x = ∑ j ∈ s, term j by simpa [s, term] using hxsum, hsplit]
  -- 低指标组合项 `lowY` 整：每项 `p^{i-j-1} f_j = ϖ^{i-j-1} f_j`，
  -- 而 `f_j ∈ F j ≤ G j ≤ L`。不要求有理项 `g_j = p^{-j} f_j` 落格。
  have hlowY_L : lowY ∈ L := by
    dsimp [lowY]
    apply Submodule.sum_mem
    intro j hj
    have hj_s' : j ∈ s' := (Finset.mem_filter.mp hj).1
    have hj_s : j ∈ s := (Finset.mem_erase.mp hj_s').2
    have hjlt : j < i := (Finset.mem_filter.mp hj).2
    have hj_range : j ∈ Finset.range (N + 1) := by simpa [s] using hj_s
    have hcast : ((i - j - 1 : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) - 1 := by omega
    rw [← hcast, scaleMap_pow_nat ϖ p hp (i - j - 1) (f j)]
    exact L.smul_mem (ϖ ^ (i - j - 1)) (hf_in_L j hj_range)
  have hlow_in_L : (∑ j ∈ low, term j) ∈ L := by
    rw [hlow_eq]
    exact L.smul_mem ϖ hlowY_L
  -- 高指标项之和由 `x ∈ G^i ⊆ L`、中心项与低项作差得整（论文 §10.2）。
  have hhigh_L : (∑ j ∈ high, term j) ∈ L := by
    have : (∑ j ∈ high, term j) = x - term i - (∑ j ∈ low, term j) := by
      rw [hx_eq]
      abel
    rw [this]
    exact L.sub_mem (L.sub_mem (hGleL i hx) (hGleL i hterm_i_G)) hlow_in_L
  -- 只对这个组合项使用格内饱和性：`p^{N-i}` 把每个 `p^{i-j} f_j`
  -- 变为 `ϖ^{N-j} f_j ∈ G j ≤ G^{i+1}`。
  have hhigh_mem : (∑ j ∈ high, term j) ∈ G (i + 1) := by
    have hmem : ((⟨∑ j ∈ high, term j, hhigh_L⟩ : L) : V) ∈ G (i + 1) := by
      apply hGsat (i + 1) ⟨∑ j ∈ high, term j, hhigh_L⟩ (N - i)
      rw [Finset.smul_sum]
      apply Submodule.sum_mem
      intro j hj
      have hj_s' : j ∈ s' := (Finset.mem_filter.mp hj).1
      have hj_ne : j ≠ i := (Finset.mem_erase.mp hj_s').1
      have hj_not : ¬ j < i := (Finset.mem_filter.mp hj).2
      have hj_s : j ∈ s := (Finset.mem_erase.mp hj_s').2
      have hji : i < j := by omega
      have hj_range : j ∈ Finset.range (N + 1) := by simpa [s] using hj_s
      have hjN : j ≤ N := by
        have := Finset.mem_range.mp hj_range
        omega
      have hfjG : f j ∈ G (i + 1) :=
        (hGmono_le G hGmono (by omega : i + 1 ≤ j)) (hFG j (hf_mem j hj_range))
      have hcalc : (p : K) ^ (N - i) • term j = ϖ ^ (N - j) • f j := by
        dsimp [term]
        rw [smul_smul, ← zpow_natCast (p : K) (N - i), ← zpow_add₀ (Units.ne_zero p)]
        have hExp : ((N - i : ℕ) : ℤ) + ((i : ℤ) - (j : ℤ)) =
            ((N - j : ℕ) : ℤ) := by omega
        rw [hExp, scaleMap_pow_nat ϖ p hp (N - j) (f j)]
      rw [hcalc]
      exact (G (i + 1)).smul_mem (ϖ ^ (N - j)) hfjG
    simpa using hmem
  have hhigh_mem_G : (∑ j ∈ high, term j) ∈ G i := hGmono i hhigh_mem
  have hlow_mem_G : (∑ j ∈ low, term j) ∈ G i := by
    have : (∑ j ∈ low, term j) = x - term i - (∑ j ∈ high, term j) := by
      rw [hx_eq]
      abel
    rw [this]
    exact (G i).sub_mem ((G i).sub_mem hx hterm_i_G) hhigh_mem_G
  have hlowY_mem : lowY ∈ G i := by
    have hmem : ((⟨lowY, hlowY_L⟩ : L) : V) ∈ G i := by
      apply hGsat i ⟨lowY, hlowY_L⟩ 1
      simpa [pow_one, ← hlow_eq_p] using hlow_mem_G
    simpa using hmem
  have hlow_mem_smul : (∑ j ∈ low, term j) ∈
      (Ideal.span {ϖ} : Ideal R) • G i := by
    rw [hlow_eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton ϖ)) hlowY_mem
  let Fi : Submodule R V := F i
  let Gi1 : Submodule R V := G (i + 1)
  let IGi : Submodule R V := (Ideal.span {ϖ} : Ideal R) • G i
  let T : Submodule R V := Fi ⊔ Gi1 ⊔ IGi
  have hFi_le : Fi ≤ T := by
    exact le_trans (le_sup_left : Fi ≤ Fi ⊔ Gi1) (le_sup_left : Fi ⊔ Gi1 ≤ T)
  have hGi1_le : Gi1 ≤ T := by
    exact le_trans (le_sup_right : Gi1 ≤ Fi ⊔ Gi1) (le_sup_left : Fi ⊔ Gi1 ≤ T)
  have hIGi_le : IGi ≤ T := le_sup_right
  change x ∈ T
  rw [hx_eq]
  exact T.add_mem (T.add_mem (hFi_le hterm_i) (hIGi_le hlow_mem_smul)) (hGi1_le hhigh_mem)

/-- 降归纳与 Nakayama：若逐级 `G^i = F^i + G^{i+1} + pG^i`，
则整滤过相等 `F^i = G^i`（`0 ≤ i ≤ N`）。 -/
theorem filtration_eq_of_step {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M]
    (ϖ : R) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal R)
    (F G : ℕ → Submodule R M) (N : ℕ)
    (hFG : ∀ i, F i ≤ G i)
    (hFmono : ∀ i, F (i + 1) ≤ F i)
    (hGfg : ∀ i, (G i).FG)
    (hstep : ∀ i < N, G i ≤ F i ⊔ G (i + 1) ⊔ (Ideal.span {ϖ} : Ideal R) • G i)
    (hzero : G N = ⊥) :
    ∀ i ≤ N, F i = G i := by
  have hIjac : (Ideal.span {ϖ} : Ideal R) ≤ Ideal.jacobson (⊥ : Ideal R) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖ)
  have hdesc : ∀ k ≤ N, F (N - k) = G (N - k) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [Nat.sub_zero, hzero]
        exact bot_unique (by simpa [hzero] using hFG N)
    | succ k ih =>
        intro hk
        have hk' : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
        have ih' : F (N - k) = G (N - k) := ih hk'
        have hi_lt : N - (k + 1) < N := by omega
        have hsucc : N - k = (N - (k + 1)) + 1 := by omega
        have hg_le : G ((N - (k + 1)) + 1) ≤ F (N - (k + 1)) := by
          rw [← hsucc, ← ih']
          simpa [hsucc] using hFmono (N - (k + 1))
        have hNN : G (N - (k + 1)) ≤
            F (N - (k + 1)) ⊔ (Ideal.span {ϖ} : Ideal R) • G (N - (k + 1)) := by
          refine le_trans (hstep _ hi_lt) ?_
          exact sup_le (sup_le le_sup_left (le_trans hg_le le_sup_left)) le_sup_right
        have hle : G (N - (k + 1)) ≤ F (N - (k + 1)) :=
          Submodule.le_of_le_smul_of_le_jacobson_bot
            (hGfg (N - (k + 1))) hIjac hNN
        apply le_antisymm
        · exact hFG _
        · exact hle
  intro i hi
  have := hdesc (N - i) (Nat.sub_le N i)
  rwa [Nat.sub_sub_self hi] at this

/-- 把强可除缩放等式与 Nakayama 串起来：像滤过与饱和滤过一致。
    有限生成只施加于整环境格 `L`（`hLfg`），由此得到每个滤过子模的 `FG`；
    绝不要求有理空间 `V` 是 Noetherian —— 一致化元在 `V` 上可逆时这会迫使
    `V=0`（见 `noetherian_rational_ambient_forces_zero`）。 -/
theorem image_filtration_eq_saturated
    [IsLocalRing R] [IsNoetherianRing R]
    (p : Kˣ) (hp : (p : K) = algebraMap R K ϖ)
    (hϖ_max : ϖ ∈ IsLocalRing.maximalIdeal R)
    (F G : ℕ → Submodule R V) (L : Submodule R V) (N : ℕ)
    (hFG : ∀ i, F i ≤ G i) (hFmono : ∀ i, F (i + 1) ≤ F i)
    (hGmono : ∀ i, G (i + 1) ≤ G i)
    (hGleL : ∀ i, G i ≤ L)
    (hLfg : L.FG)
    (hGsat : SaturatedInLattice p L G)
    (hAB : scaledSup p F N = scaledSup p G N)
    (hzero : G N = ⊥) :
    ∀ i ≤ N, F i = G i := by
  have hGfg : ∀ i, (G i).FG := fun i => Submodule.FG.of_le hLfg (hGleL i)
  exact filtration_eq_of_step ϖ hϖ_max F G N hFG hFmono hGfg
    (saturated_step_of_scaled_sup_eq ϖ p hp F G L N hFG hGmono hGleL hGsat hAB) hzero

end StronglyDivisible

/-! ### 原审查 #13 的回归检查

旧版 `image_filtration_eq_saturated` 要求 `[IsNoetherian R V]` 且饱和性遍历
整个有理空间 `V`。下面三条声明把该审查意见变成可编译的回归检查：
(1) 一致化元在 `V` 上可逆时，旧有限生成条件经 Nakayama 迫使 `V = 0`；
(2) 新的 `SaturatedInLattice` 在真正的非零整格 `ℤ ⊂ ℚ` 上可满足；
(3) 同一个格上，全空间饱和性被 `y = ϖ⁻¹ = 1/2` 直接否证
（`ϖ y = 1 ∈ ℤ` 但 `y ∉ ℤ`）。因此去掉 `L` 的限制不是弱化，而是
把假设放到论文 §10.2 中 `Gⁱ = D' ∩ Filⁱ(D'[1/p])` 真正成立的范围。 -/

/-- 回归 (1)：若对整个有理空间 `V` 要求 `IsNoetherian R V`，且
    `p = algebraMap R K ϖ` 是 `K` 的单位（因而 `ϖ` 在 `V` 上可逆），
    则 Nakayama 迫使 `V` 是零空间。 -/
theorem noetherian_rational_ambient_forces_zero
    {R K V : Type*} [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] [IsNoetherian R V]
    (ϖ : R) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal R)
    (p : Kˣ) (hp : (p : K) = algebraMap R K ϖ) : Subsingleton V := by
  have hle : (⊤ : Submodule R V) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R V) := by
    intro x _
    let y := ((p : K)⁻¹) • x
    have hxy : ϖ • y = x := by
      rw [← IsScalarTower.algebraMap_smul K ϖ y, ← hp]
      exact smul_inv_smul₀ p.ne_zero x
    rw [← hxy]
    exact Submodule.smul_mem_smul hϖ (Submodule.mem_top : y ∈ (⊤ : Submodule R V))
  have ht : (⊤ : Submodule R V) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (I := IsLocalRing.maximalIdeal R) (N := (⊤ : Submodule R V))
      (IsNoetherian.noetherian _) hle
      (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R))
  have hz (x : V) : x = 0 := by
    apply (Submodule.mem_bot R).mp
    rw [← ht]
    exact Submodule.mem_top
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- 回归 (2)：整格 `ℤ ⊂ ℚ` 中的饱和性确实可满足（`Gⁱ = L` 时由子类型自身的
    成员性给出），不要求 `ℚ` 作为 `ℤ`-模有限生成。 -/
theorem saturatedInLattice_nonzero_example :
    SaturatedInLattice (R := ℤ) (K := ℚ) (V := ℚ)
      (Units.mk0 (2 : ℚ) (by norm_num)) (ℤ ∙ (1 : ℚ))
      (fun _ => ℤ ∙ (1 : ℚ)) := by
  intro i y n hy
  exact y.2

/-- 回归 (3)：全空间饱和性在同一非零整格上不成立；`y = 1/2` 被 `2` 乘回格中。 -/
theorem global_saturation_counterexample :
    ¬ (∀ (_i : ℕ) (y : ℚ) (n : ℕ),
      ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) ^ n • y ∈
        (ℤ ∙ (1 : ℚ) : Submodule ℤ ℚ) →
      y ∈ (ℤ ∙ (1 : ℚ) : Submodule ℤ ℚ)) := by
  intro h
  have hm : (1 / 2 : ℚ) ∈ (ℤ ∙ (1 : ℚ) : Submodule ℤ ℚ) := by
    apply h 0 (1 / 2 : ℚ) 1
    simp [pow_one, Submodule.mem_span_singleton_self (1 : ℚ)]
  rw [Submodule.mem_span_singleton] at hm
  rcases hm with ⟨a, ha⟩
  have ha' : (a : ℚ) = 1 / 2 := by simpa using ha
  have ha2 : (2 * a : ℚ) = 1 := by
    calc
      (2 * a : ℚ) = 2 * (a : ℚ) := by norm_num
      _ = 2 * (1 / 2 : ℚ) := by rw [ha']
      _ = 1 := by norm_num
  have ha2z : 2 * a = (1 : ℤ) := by exact_mod_cast ha2
  omega

/-! ## 4. 顶形式与 q 展开本原性识别整交线 -/

section TopForms

variable {R K M : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [FaithfulSMul R K] [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M]

/-- q 展开原理与归一化尖形式 `a(1;f) = 1`。 -/
structure QExpansionPrimitive (R K M : Type*) [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M] where
  q : M →ₗ[K] (ℕ → K)
  f : M
  a_one : q f 1 = 1

/-- 归一化首项一与整 q 展开识别整交线：`J = R ∙ f`。
这对应 §10.2 用 HII 命题 A.3 与 q 展开本原性辨认交格整生成元。 -/
theorem intersection_eq_span_of_primitive
    (Q : QExpansionPrimitive R K M)
    (J : Submodule R M) (hfJ : Q.f ∈ J)
    (hJline : ∀ x ∈ J, ∃ c : K, x = c • Q.f)
    (hJint : ∀ x ∈ J, ∀ n : ℕ, Q.q x n ∈ R ∙ (1 : K)) :
    J = R ∙ Q.f := by
  apply le_antisymm
  · intro x hx
    rcases hJline x hx with ⟨c, rfl⟩
    have hc := Submodule.mem_span_singleton.mp (hJint (c • Q.f) hx 1)
    rcases hc with ⟨a, ha⟩
    have hca : c = algebraMap R K a := by
      simpa [Algebra.smul_def, Q.a_one, Pi.smul_apply, smul_eq_mul] using ha.symm
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [hca, IsScalarTower.algebraMap_smul K a (Q.f)]
  · exact Submodule.span_le.mpr (by simpa using hfJ)

/-- 单位缩放不改变整生成线（系数域局部单位轨道的共同线）。 -/
theorem unit_smul_span_eq (u : Rˣ) (x : M) : R ∙ ((u : R) • x) = R ∙ x := by
  apply le_antisymm
  · intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨a, ha⟩
    refine Submodule.mem_span_singleton.mpr ⟨a * (u : R), ?_⟩
    rw [← smul_smul, ha]
  · intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨a, ha⟩
    refine Submodule.mem_span_singleton.mpr ⟨a * ↑u⁻¹, ?_⟩
    calc
      (a * ↑u⁻¹) • ((u : R) • x) = (a * ↑u⁻¹ * (u : R)) • x := by rw [smul_smul]
      _ = a • x := by simp [mul_assoc]
      _ = y := ha

/-- 顶像线由 `c • f` 生成，且该线与 `K ∙ f` 同一。 -/
theorem top_image_line_eq_scalar (f : M) (c : K) (hc : c ≠ 0) :
    K ∙ (c • f) = K ∙ f := by
  apply le_antisymm <;> intro y hy
  · rcases Submodule.mem_span_singleton.mp hy with ⟨a, ha⟩
    exact Submodule.mem_span_singleton.mpr ⟨a * c, by rw [← smul_smul, ha]⟩
  · rcases Submodule.mem_span_singleton.mp hy with ⟨a, ha⟩
    exact Submodule.mem_span_singleton.mpr ⟨a * c⁻¹, by
      calc
        (a * c⁻¹) • (c • f) = (a * c⁻¹ * c) • f := by rw [smul_smul]
        _ = a • f := by simp [hc]
        _ = y := ha⟩

end TopForms

/-! ## 5. 同一格因子带到 Betti 两符号及 de Rham 顶线 -/

section BettiDeRham

variable {K : Type*} [Field K]

/-- 共同标量 `c` 同时缩放 Betti 两符号与 de Rham 顶线。 -/
structure CommonLatticeScalar (K B M : Type*) [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M] where
  c : K
  hc : c ≠ 0
  γp : B
  γp' : B
  γm : B
  γm' : B
  ω : M
  ω' : M
  hγp : γp' = c • γp
  hγm : γm' = c • γm
  hω : ω' = c • ω

/-- 周期配对在共同标量下按比例缩放。 -/
theorem period_scale_right {B : Type*} [AddCommGroup B] [Module K B]
    (F : B →ₗ[K] K) (γ : B) (c : K) : F (c • γ) = c * F γ := by
  simp [smul_eq_mul]

theorem period_scale_left {M B : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup B] [Module K B]
    (P : M →ₗ[K] B →ₗ[K] K) (ω : M) (γ : B) (c : K) :
    P (c • ω) γ = c * P ω γ := by
  simp [smul_eq_mul]

/-- 同一标量 `c` 在 Betti 两符号周期中约去。 -/
theorem period_ratio_cancel (Ωp Ωm c : K) (hc : c ≠ 0) :
    (c * Ωp) / (c * Ωm) = Ωp / Ωm := by
  field_simp [hc]

/-- 两条 Betti 符号线与 de Rham 顶线的周期比在共同标量下不变。 -/
theorem common_scalar_period_ratio {B M : Type*} [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    (P : M →ₗ[K] B →ₗ[K] K)
    (S : CommonLatticeScalar K B M) :
    P S.ω' S.γp' / P S.ω' S.γm' = P S.ω S.γp / P S.ω S.γm := by
  rw [S.hω, S.hγp, S.hγm]
  simp_rw [period_scale_left, period_scale_right]
  by_cases hB : P S.ω S.γm = 0
  · simp [hB]
  · field_simp [S.hc, hB]

end BettiDeRham

/-! ## 6. 与主定理见证及短权区间的接通

前五节的层四整模型只使用自身的数值字段（`n`、`m = n - 2`、`pNat > n`）与格论
输入。本节把这三个数值字段实际接到上游 Z02 的 `WeightBounds`、W03 的
`CongruenceWitness` 与 Z06 的 `WeightInterval`：于是 §10.2 的投影分母
`2·4·m!` 与推论 1.2 的四标号 `a+b = n-1`、`p > n` 使用同一组权与同一个
素数，而不是两套互不相干的整数；强可除滤过的指标集也正是短权区间。 -/

section WitnessCompatibility

variable {O κ Form U : Type*} [CommRing O] [IsDomain O] [CommRing κ]
  [AddCommGroup U] [Module O U]

/-- 若整模型与主定理见证取同一权 `W.n = D.n`，则推论 1.2 的四标号指数和
    `a + b = w = n - 1` 恰为 §10.2 投影分母阶乘指标加一：`w = m + 1`。
    消费 W03 `CongruenceWitness.exponent_sum`（其内部消费 Z02 `WeightBounds`）
    以及 W09 的 `hm` 与 `hn12`。 -/
theorem LevelFourKS.exponent_sum_eq_m_add_one
    (D : LevelFourKS O U) (W : Harder.CongruenceWitness O κ Form)
    (hn : W.n = (D.n : ℤ)) :
    ((W.a + W.b : ℕ) : ℤ) = (D.m : ℤ) + 1 := by
  rw [W.exponent_sum, hn]
  have hm := D.hm
  have hn12 := D.hn12
  omega

/-- 由见证的 `p > n` 与 Z02 的一级尖形式最低权下界得 `p ≥ 13`，由此实推
    `p ∤ 2·4·m!`：分母可逆性现在也可由主定理见证的数值前提给出，而不必
    只依赖整模型内部另一套素数界。消费 W03 的 `hp_prime`/`hpn` 与 Z02 的
    `prime_lower_bound_int`。 -/
theorem LevelFourKS.witness_prime_not_dvd_denominator
    (D : LevelFourKS O U) (W : Harder.CongruenceWitness O κ Form)
    (hn : W.n = (D.n : ℤ)) :
    ¬ W.p ∣ 2 * 4 * D.m.factorial := by
  intro h
  have hpprime : W.p.Prime := W.hp_prime
  have hpn : W.n < (W.p : ℤ) := W.hpn
  have hn12 : (12 : ℤ) ≤ (D.n : ℤ) := by exact_mod_cast D.hn12
  have hp13 : (13 : ℤ) ≤ (W.p : ℤ) :=
    Harder.prime_lower_bound_int (by simpa [hn] using hpn) hn12
  have hmlt : D.m < W.p := by
    have hm := D.hm
    omega
  have hfact : ¬ W.p ∣ D.m.factorial := by
    intro hf
    have hle : W.p ≤ D.m := hpprime.dvd_factorial.mp hf
    omega
  rcases (hpprime.dvd_mul.mp h) with h24 | hf
  · rcases (hpprime.dvd_mul.mp h24) with h2 | h4
    · have hle : W.p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      omega
    · have hle : W.p ≤ 4 := Nat.le_of_dvd (by norm_num) h4
      omega
  · exact hfact hf

/-- Z06 的短权区间 `WeightInterval N = {i | i ≤ N}` 正是 W09 强可除滤过的
    指标集；权反转 `i ↦ N - i` 保持该区间，故滤过相等在反转指标下仍成立。 -/
theorem filtration_eq_of_weight_interval
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (F G : ℕ → Submodule R V) (N : ℕ)
    (h : ∀ i ≤ N, F i = G i) (i : ℕ)
    (hi : i ∈ Harder.Deform.Short.WeightInterval N) :
    F (N - i) = G (N - i) :=
  h (N - i) (Harder.Deform.Short.weightInterval_reversal N hi)

/-- §3 的像滤过＝饱和滤过结论与 Z06 权反转区间的组合：在 `N - i` 处同样相等。 -/
theorem image_filtration_eq_saturated_at_reversal
    {R K V : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] [IsLocalRing R] [IsNoetherianRing R]
    (ϖ : R) (p : Kˣ) (hp : (p : K) = algebraMap R K ϖ)
    (hϖ_max : ϖ ∈ IsLocalRing.maximalIdeal R)
    (F G : ℕ → Submodule R V) (L : Submodule R V) (N : ℕ)
    (hFG : ∀ i, F i ≤ G i) (hFmono : ∀ i, F (i + 1) ≤ F i)
    (hGmono : ∀ i, G (i + 1) ≤ G i)
    (hGleL : ∀ i, G i ≤ L) (hLfg : L.FG)
    (hGsat : SaturatedInLattice p L G)
    (hAB : scaledSup p F N = scaledSup p G N)
    (hzero : G N = ⊥) (i : ℕ)
    (hi : i ∈ Harder.Deform.Short.WeightInterval N) :
    F (N - i) = G (N - i) :=
  filtration_eq_of_weight_interval F G N
    (image_filtration_eq_saturated ϖ p hp hϖ_max F G L N
      hFG hFmono hGmono hGleL hLfg hGsat hAB hzero) i hi

end WitnessCompatibility

end Harder.Period.Integral
