import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.Separable

/-!
# Z08 · 等特征局部域上的欧拉导子 `s d/ds`

设 `k₀` 为域，`K = k₀⟦Xˣ⟧` 为等特征局部域（`X` 为单值化元）。

* `eulerFun`：欧拉导子 `s d/ds` 的底层函数 `f ↦ X * d/dX f`，它是 `k₀`-线性的导子
  （`eulerFun_add`、`eulerFun_smul`、`eulerFun_one`、`eulerFun_mul`），系数公式
  `(∂ f).coeff n = n • f.coeff n`。
* 不损失赋值（`eulerFun_valuation_le`）：`f` 落在格 `X^n O` 中则 `∂ f` 亦然。
* 特征 `p`：`∂ (g ^ p) = 0`，且 `∂ f = 0 ↔ f` 的支撑含于 `pℤ`（`eulerFun_eq_zero_iff`）。
* 任意 `k₀`-导子在 `X` 的整数幂上都是 `∂` 的倍（`derivation_X_pow_eq_mul_euler`）。
* 可分扩张上的唯一性：消去 `K` 的导子在可分元上为零（`derivation_eq_zero_of_isSeparable`），
  故 `∂` 在可分扩张上的延拓唯一。
-/

open scoped BigOperators

namespace Harder

section Euler

variable {k₀ : Type*} [Field k₀]

/-- 欧拉导子 `s d/ds` 的底层函数 `f ↦ X * d/dX f`。 -/
noncomputable def eulerFun (f : LaurentSeries k₀) : LaurentSeries k₀ :=
  HahnSeries.single 1 (1 : k₀) * LaurentSeries.derivative k₀ f

lemma eulerFun_coeff (f : LaurentSeries k₀) (n : ℤ) :
    (eulerFun f).coeff n = (n : ℤ) • f.coeff n := by
  simp only [eulerFun]
  rw [HahnSeries.coeff_single_mul, one_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right', pow_one, Nat.cast_one,
    Int.sub_add_cancel]

lemma support_eulerFun_subset (f : LaurentSeries k₀) : (eulerFun f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h0
  apply hn
  rw [eulerFun_coeff, h0, smul_zero]

lemma eulerFun_add (f g : LaurentSeries k₀) : eulerFun (f + g) = eulerFun f + eulerFun g := by
  simp only [eulerFun]
  rw [map_add, mul_add]

lemma eulerFun_smul (c : k₀) (f : LaurentSeries k₀) :
    eulerFun (HahnSeries.C c * f) = HahnSeries.C c * eulerFun f := by
  simp only [eulerFun]
  rw [HahnSeries.C_mul_eq_smul, map_smul, ← HahnSeries.C_mul_eq_smul]
  ring

lemma eulerFun_one : eulerFun (1 : LaurentSeries k₀) = 0 := by
  ext n
  rw [eulerFun_coeff, HahnSeries.coeff_one]
  by_cases h : n = 0
  · subst h
    simp
  · simp [h]

lemma eulerFun_mul (f g : LaurentSeries k₀) :
    eulerFun (f * g) = f * eulerFun g + eulerFun f * g := by
  ext n
  rw [HahnSeries.coeff_add, eulerFun_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_eulerFun_subset g),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_eulerFun_subset f),
    Finset.smul_sum, ← Finset.sum_add_distrib]
  simp only [eulerFun_coeff]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← (Finset.mem_antidiagonal.mp hij).2.2]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-! ### 单项式幂与 `∂` 在其上的作用 -/

/-- 单项式 `X^n`（`n : ℤ`）。 -/
noncomputable def Xp (k₀ : Type*) [Field k₀] (n : ℤ) : LaurentSeries k₀ :=
  HahnSeries.single n (1 : k₀)

lemma Xp_add (k₀ : Type*) [Field k₀] (a b : ℤ) :
    Xp k₀ (a + b) = Xp k₀ a * Xp k₀ b := by simp [Xp]

lemma X_pow_eq_Xp (n : ℤ) :
    (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n = Xp k₀ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, Xp, HahnSeries.single_pow]
    simp
  · rw [zpow_neg, zpow_natCast, Xp, HahnSeries.single_pow, HahnSeries.inv_single]
    simp

lemma eulerFun_X : eulerFun (HahnSeries.single 1 (1 : k₀)) = HahnSeries.single 1 (1 : k₀) := by
  ext n
  simp only [eulerFun_coeff, HahnSeries.coeff_single]
  by_cases h : n = 1 <;> simp [h]

lemma eulerFun_X_pow (n : ℤ) :
    eulerFun ((HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n)
      = (n : ℤ) • (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n := by
  rw [X_pow_eq_Xp]
  ext m
  rw [eulerFun_coeff, HahnSeries.coeff_smul, Xp, HahnSeries.coeff_single]
  by_cases h : m = n <;> simp [h]

/-- 不损失赋值：`∂` 把格 `X^n O` 映入自身。 -/
lemma eulerFun_valuation_le (f : LaurentSeries k₀) (n : ℤ)
    (h : Valued.v f ≤ WithZero.exp (-n)) : Valued.v (eulerFun f) ≤ WithZero.exp (-n) := by
  rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero] at h ⊢
  intro m hm
  rw [eulerFun_coeff, h m hm, smul_zero]

/-- `∂ (f^(n+1)) = (n+1) f^n ∂ f`。 -/
lemma eulerFun_pow_succ (f : LaurentSeries k₀) (n : ℕ) :
    eulerFun (f ^ (n + 1))
      = (((n + 1 : ℕ) : ℤ) : LaurentSeries k₀) * f ^ n * eulerFun f := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc eulerFun (f ^ (n + 1 + 1)) = eulerFun (f ^ (n + 1) * f) := by rw [pow_succ f (n + 1)]
      _ = f ^ (n + 1) * eulerFun f + eulerFun (f ^ (n + 1)) * f := eulerFun_mul _ _
      _ = f ^ (n + 1) * eulerFun f
          + ((((n + 1 : ℕ) : ℤ) : LaurentSeries k₀) * f ^ n * eulerFun f) * f := by rw [ih]
      _ = (((n + 1 + 1 : ℕ) : ℤ) : LaurentSeries k₀) * f ^ (n + 1) * eulerFun f := by
        have h3 : ((((n + 1 : ℕ) : ℤ) : LaurentSeries k₀) * f ^ n * eulerFun f) * f
            = (((n + 1 : ℕ) : ℤ) : LaurentSeries k₀) * (f ^ n * f) * eulerFun f := by ring
        rw [h3, pow_succ f n]
        push_cast
        ring

section CharP

variable {p : ℕ} [CharP k₀ p]

/-- 特征 `p` 下 `p` 次幂落在 `∂` 的核中。 -/
lemma eulerFun_pow_p (f : LaurentSeries k₀) (hp : 0 < p) : eulerFun (f ^ p) = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
  rw [Nat.succ_eq_add_one] at hm
  have h0 : (((m + 1 : ℕ) : ℤ) : LaurentSeries k₀) = 0 := by
    rw [← hm]
    rw [← map_intCast (algebraMap k₀ (LaurentSeries k₀)) p]
    rw [Int.cast_natCast, CharP.cast_eq_zero k₀ p, map_zero]
  rw [hm, eulerFun_pow_succ, h0]
  ring
/-- `∂ f = 0` 当且仅当 `f` 的支撑含于 `pℤ`（即 `f` 是 `X^p` 的洛朗级数）。 -/
lemma eulerFun_eq_zero_iff (f : LaurentSeries k₀) :
    eulerFun f = 0 ↔ ∀ n : ℤ, ¬ ((p : ℤ) ∣ n) → f.coeff n = 0 := by
  constructor
  · intro h n hn
    have h0 := eulerFun_coeff f n
    rw [h, HahnSeries.coeff_zero, zsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left
      fun h1 => hn ((CharP.intCast_eq_zero_iff k₀ p n).mp h1)
  · intro h
    ext n
    rw [HahnSeries.coeff_zero, eulerFun_coeff]
    by_cases hd : (p : ℤ) ∣ n
    · have h1 : (n : k₀) = 0 := (CharP.intCast_eq_zero_iff k₀ p n).mpr hd
      rw [zsmul_eq_mul, h1, zero_mul]
    · rw [h n hd, smul_zero]

end CharP

/-- 任意 `k₀`-导子在 `X` 的整数幂上是 `∂` 的倍，倍因子为 `D X / X`。 -/
lemma derivation_X_pow_eq_mul_euler (D : Derivation k₀ (LaurentSeries k₀) (LaurentSeries k₀))
    (n : ℤ) :
    D ((HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n)
      = D (HahnSeries.single 1 (1 : k₀)) / (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀)
        * eulerFun ((HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n) := by
  have hX : (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  rw [Derivation.leibniz_zpow, eulerFun_X_pow, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
  have hpow : (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀)⁻¹
        * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n
      = (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ (n - 1) := by
    obtain ⟨u, hu⟩ := (HahnSeries.isUnit_iff (R := k₀) (Γ := ℤ)).mpr
      (by show IsUnit (HahnSeries.leadingCoeff (HahnSeries.single 1 (1 : k₀))); simp)
    have h1 : ∀ m : ℤ, (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ m
        = ((u ^ m : (LaurentSeries k₀)ˣ) : LaurentSeries k₀) := fun m => by rw [← hu]; simp
    have hinv : (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀)⁻¹
        = ((u⁻¹ : (LaurentSeries k₀)ˣ) : LaurentSeries k₀) := by rw [← hu]; simp
    have hu1 : u⁻¹ * u ^ n = u ^ (n - 1) := by
      conv_lhs => rw [← zpow_neg_one]
      rw [← zpow_add, neg_add_eq_sub]
    calc (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀)⁻¹
          * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n
        = ((u⁻¹ : (LaurentSeries k₀)ˣ) : LaurentSeries k₀)
          * ((u ^ n : (LaurentSeries k₀)ˣ) : LaurentSeries k₀) := by rw [hinv, h1]
      _ = ((u⁻¹ * u ^ n : (LaurentSeries k₀)ˣ) : LaurentSeries k₀) := (Units.val_mul _ _).symm
      _ = ((u ^ (n - 1) : (LaurentSeries k₀)ˣ) : LaurentSeries k₀) := by rw [hu1]
      _ = (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ (n - 1) := (h1 _).symm
  have hprod : D (HahnSeries.single 1 (1 : k₀))
        * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀)⁻¹
        * (((n : ℤ) : LaurentSeries k₀) * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n)
      = ((n : ℤ) : LaurentSeries k₀) * (D (HahnSeries.single 1 (1 : k₀))
        * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ (n - 1)) := by
    calc D (HahnSeries.single 1 (1 : k₀))
        * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀)⁻¹
        * (((n : ℤ) : LaurentSeries k₀) * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n)
        = ((n : ℤ) : LaurentSeries k₀) * (D (HahnSeries.single 1 (1 : k₀))
          * ((HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀)⁻¹
            * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ n)) := by ring
      _ = ((n : ℤ) : LaurentSeries k₀) * (D (HahnSeries.single 1 (1 : k₀))
          * (HahnSeries.single 1 (1 : k₀) : LaurentSeries k₀) ^ (n - 1)) := by rw [hpow]
  rw [div_eq_mul_inv, hprod]
  ring

end Euler

section Separable

variable {k₀ K L : Type*} [Field k₀] [Field K] [Field L] [Algebra k₀ K] [Algebra k₀ L]
  [Algebra K L] [IsScalarTower k₀ K L]

omit [Algebra k₀ K] [IsScalarTower k₀ K L] in
/-- 可分代数元上导子的唯一性：消去 `K` 的 `k₀`-导子在 `K` 上的可分元处为零。 -/
lemma derivation_eq_zero_of_isSeparable (E : Derivation k₀ L L)
    (hE : ∀ x : K, E (algebraMap K L x) = 0) {y : L} (hy : IsSeparable K y) : E y = 0 := by
  let El : L →ₗ[K] L :=
    { toFun := (E : L → L)
      map_add' := E.map_add
      map_smul' := fun c x => by
        have h := Derivation.leibniz E (algebraMap K L c) x
        rw [hE c, smul_zero, add_zero] at h
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def, h]
        simp }
  let ED : Derivation K L L := Derivation.mk' El (fun a b => E.leibniz a b)
  have hED : ∀ x, (ED : L → L) x = E x := fun _ => rfl
  have hsep : (minpoly K y).Separable := hy
  have hunit := Polynomial.Separable.aeval_derivative_ne_zero (R := K) (S := L)
    (p := minpoly K y) hsep (minpoly.aeval K y)
  have h0 : Polynomial.aeval y (Polynomial.derivative (minpoly K y)) • E y = 0 := by
    have h := Derivation.map_aeval ED (minpoly K y) y
    rw [minpoly.aeval] at h
    rw [map_zero, hED] at h
    exact h.symm
  have h2 : IsUnit (Polynomial.aeval y (Polynomial.derivative (minpoly K y))) :=
    isUnit_iff_ne_zero.mpr hunit
  exact h2.smul_eq_zero.mp h0

end Separable

section Bounded

variable {k₀ K L : Type*} [Field k₀] [Field K] [Field L] [Algebra k₀ K] [Algebra k₀ L]
  [Algebra K L] [IsScalarTower k₀ K L]

/-! ### 可分延拓与有界损失 -/

omit [Algebra k₀ K] [IsScalarTower k₀ K L] in
/-- 导子在可分延拓上唯一：两个在 `K` 上相等的 `k₀`-导子在 `K` 的可分元上相等。 -/
lemma derivation_ext_unique (D₁ D₂ : Derivation k₀ L L)
    (h : ∀ x : K, D₁ (algebraMap K L x) = D₂ (algebraMap K L x)) {y : L} (hy : IsSeparable K y) :
    D₁ y = D₂ y := by
  have h0 : ∀ x : K, (D₁ - D₂) (algebraMap K L x) = 0 := fun x => by
    rw [Derivation.sub_apply, h x, sub_self]
  have h1 := derivation_eq_zero_of_isSeparable (D₁ - D₂) h0 hy
  rw [Derivation.sub_apply] at h1
  exact sub_eq_zero.mp h1

omit [Field K] [Algebra k₀ K] [Algebra K L] [IsScalarTower k₀ K L] in
/-- 有界损失：导子 `D` 把格 `X^n O` 映入 `X^(n - c) O`。欧拉导子 `eulerFun` 满足 `c = 0`
（`eulerFun_valuation_le`）；逐项作用在矩阵上保持此界。 -/
lemma Matrix.map_deriv_valuation {m n : Type*} [Fintype n] [DecidableEq n]
    (D : Derivation k₀ (LaurentSeries k₀) (LaurentSeries k₀)) (c : ℤ)
    (hD : ∀ (k : ℤ) (x : LaurentSeries k₀), Valued.v x ≤ WithZero.exp (-k) →
      Valued.v (D x) ≤ WithZero.exp (-(k - c)))
    (M : Matrix m n (LaurentSeries k₀)) (k : ℤ)
    (hk : ∀ i j, Valued.v (M i j) ≤ WithZero.exp (-k)) (i : m) (j : n) :
    Valued.v ((M.map D) i j) ≤ WithZero.exp (-(k - c)) := by
  rw [Matrix.map_apply]
  exact hD k (M i j) (hk i j)
end Bounded

end Harder
