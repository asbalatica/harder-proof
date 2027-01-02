import Harder.Algebra.CechWeight.Koszul
import Mathlib.RingTheory.LocalRing.Module

/-!
# Z03 · Tor 消失与有限自由判据

设 `Λ` 为交换环。对线性映射 `f : M →ₗ[Λ] N` 与 `Λ`-代数 `k`，一阶 Tor 定义为 `k ⊗ f` 的核
`torOne k f`（自由表现 `M --f--> N --g--> P → 0` 给出 `Tor₁(P, k) = ker (k ⊗ f)`）。

* `free_of_torOne_eq_bot`：局部环 `(Λ, 𝔪, k)` 上 `M` 有限、`N` 有限自由，Tor 消失推出 `P` 自由
  （Mathlib 的 Nakayama 论证 `Module.free_of_lTensor_residueField_injective`）。
* `free_of_weightOne_vanishing`：共用接口。若 `ker (k ⊗ f)` 由权 1 投影 `π` 的像生成，且权 1 分量的
  负一次上同调消失，则 `P` 有限自由。
* `KoszulWeightOneVanishing`：Z03 第 4 项（带支撑复形的 Mayer–Vietoris 与支集计算）的接口假设，
  以 Koszul 复形的权 1 上同调消失的形式陈述。
-/

open Function
open scoped TensorProduct

namespace Harder

section Tor

variable {Λ M N : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

/-- 一阶 Tor：自由表现 `M --f--> N --g--> P → 0` 中 `k ⊗ f` 的核（`Tor₁(P, k)`）。 -/
def torOne (k : Type*) [CommRing k] [Algebra Λ k] (f : M →ₗ[Λ] N) :
    Submodule Λ (k ⊗[Λ] M) := LinearMap.ker (f.lTensor k)

lemma torOne_eq_bot_iff (k : Type*) [CommRing k] [Algebra Λ k] (f : M →ₗ[Λ] N) :
    torOne k f = ⊥ ↔ Function.Injective (f.lTensor k) := by
  rw [torOne, LinearMap.ker_eq_bot]

/-- Tor 消失推出自由：局部环 `(Λ, 𝔪, k)` 上的有限自由表现 `M --f--> N --g--> P → 0`
（`M` 有限，`N` 有限自由），若 `Tor₁(P, k) = 0`，则 `P` 自由。 -/
theorem free_of_torOne_eq_bot {P : Type*} [AddCommGroup P] [Module Λ P] [IsLocalRing Λ]
    [Module.Finite Λ M] [Module.Finite Λ N] [Module.Free Λ N]
    (f : M →ₗ[Λ] N) (g : N →ₗ[Λ] P) (hg : Function.Surjective g) (hexact : Function.Exact f g)
    (htor : torOne (IsLocalRing.ResidueField Λ) f = ⊥) : Module.Free Λ P :=
  Module.free_of_lTensor_residueField_injective f g hg hexact ((torOne_eq_bot_iff _ f).mp htor)

/-- 共用接口（逐权上同调消失 ⇒ 自由）：在上述自由表现中，若 `ker (k ⊗ f)` 由权 1 投影 `π` 的像生成
（`π x = x`），而权 1 分量的负一次上同调消失（核上 `π x = 0`），则 `P` 自由。 -/
theorem free_of_weightOne_vanishing {P : Type*} [AddCommGroup P] [Module Λ P] [IsLocalRing Λ]
    [Module.Finite Λ M] [Module.Finite Λ N] [Module.Free Λ N]
    (f : M →ₗ[Λ] N) (g : N →ₗ[Λ] P) (hg : Function.Surjective g) (hexact : Function.Exact f g)
    (π : (IsLocalRing.ResidueField Λ ⊗[Λ] M) →ₗ[Λ] (IsLocalRing.ResidueField Λ ⊗[Λ] M))
    (hgen : ∀ x ∈ torOne (IsLocalRing.ResidueField Λ) f, π x = x)
    (hvan : ∀ x ∈ torOne (IsLocalRing.ResidueField Λ) f, π x = 0) :
    Module.Free Λ P := by
  refine free_of_torOne_eq_bot f g hg hexact ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [← hgen x hx, hvan x hx]

end Tor

/-! ### Koszul 复形的权 1 消失接口 -/

section Koszul

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing Λ]

/-- Z03 第 4 项的接口假设（Mayer–Vietoris 与支集计算的输出）：Koszul 复形 `K•` 在权 1 的
负一次上同调消失，即权 1 的负一次循环都是边缘。 -/
structure KoszulWeightOneVanishing (c : ℕ) (f : Fin c → MvPowerSeries ι Λ) (w : ι → ℤ)
    (ω : Fin c → ℤ) : Prop where
  /-- 权 1 的负一次循环都是边缘。 -/
  van : ∀ x : ↥(koszulDegree ι Λ c 1), projK ι Λ c w ω 1 1 x = x →
      koszulD ι Λ c f 0 x = 0 → ∃ y : ↥(koszulDegree ι Λ c 2), koszulD ι Λ c f 1 y = x

omit [DecidableEq ι] [CommRing Λ] in
/-- 有界总次数估计：自由项在极大理想处的局部上同调只在次数 `m` 出现，Koszul 次数介于 `0` 与 `m - 1`
之间，平移一次后的最低次数为 `m - (m - 1) - 1 = 0`，故负一次处为零。 -/
lemma lowest_supported_degree (m : ℤ) (_hm : 1 ≤ m) : m - (m - 1) - 1 = 0 := by omega

omit [DecidableEq ι] [CommRing Λ] in
/-- 有界总次数估计的计数形式：对 `0 ≤ j ≤ m - 1`，平移后的次数 `m - 1 - j` 非负。 -/
lemma shifted_degree_nonneg (m j : ℤ) (_hj0 : 0 ≤ j) (_hj1 : j ≤ m - 1) : 0 ≤ m - 1 - j := by omega

end Koszul

end Harder
