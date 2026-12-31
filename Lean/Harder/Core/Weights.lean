import Mathlib.Tactic
import Mathlib.Algebra.Ring.Parity

open scoped BigOperators

namespace Harder

/-! # Z02 · 权范围、奇偶与参数逆变换

本文件把论文 §10 推论 1.2 中从原始整数对 `(n, t)` 到 Siegel 参数
`(k, j)` 与剩余四标号 `(0, a, b, w)` 的全部整数关系形式化，并给出
从一级非零尖形式最低权到有理素数下界的推导。所有上游维数结论以显式
命题参数传入，不作为公理或空字段。
-/

/-- 原始整数权范围：写 `n = 2m`（`n` 偶），要求 `m + 2 ≤ t ≤ 2m - 1`。
这里 `m = n / 2`；用 `∃ m, n = 2 * m` 避免偶数除法化简的额外前提。 -/
def WeightBounds (n t : ℤ) : Prop :=
  ∃ m : ℤ, n = 2 * m ∧ m + 2 ≤ t ∧ t ≤ 2 * m - 1

namespace WeightBounds

/-- 推论 1.2 的 `k = n - t + 2`。 -/
def k (n t : ℤ) : ℤ := n - t + 2

/-- 推论 1.2 的 `j = 2t - n - 2`。 -/
def j (n t : ℤ) : ℤ := 2 * t - n - 2

lemma even_n {n t : ℤ} (h : WeightBounds n t) : Even n := by
  rcases h with ⟨m, hn, _, _⟩
  refine ⟨m, ?_⟩
  omega

lemma half_le {n t : ℤ} (h : WeightBounds n t) : n / 2 + 2 ≤ t := by
  rcases h with ⟨m, hn, ht₁, _⟩
  have hdiv : (2 * m : ℤ) / 2 = m := by omega
  omega

lemma le_pred {n t : ℤ} (h : WeightBounds n t) : t ≤ n - 1 := by
  rcases h with ⟨m, hn, _, ht₂⟩
  omega

lemma k_ge_three {n t : ℤ} (h : WeightBounds n t) : 3 ≤ k n t := by
  rcases h with ⟨m, hn, _, ht₂⟩
  unfold k
  omega

lemma j_ge_two {n t : ℤ} (h : WeightBounds n t) : 2 ≤ j n t := by
  rcases h with ⟨m, hn, ht₁, _⟩
  unfold j
  omega

lemma j_even {n t : ℤ} (h : WeightBounds n t) : Even (j n t) := by
  rcases h with ⟨m, hn, _, _⟩
  unfold j
  refine ⟨t - m - 1, ?_⟩
  omega

lemma two_mul_k_add_j_sub_two (n t : ℤ) : 2 * k n t + j n t - 2 = n := by
  unfold k j
  ring

lemma k_add_j (n t : ℤ) : k n t + j n t = t := by
  unfold k j
  ring

/-- 最低权 `(b + 1, a + 2) = (j + k, k)` 所确定的剩余权差参数 `a = k - 2`。 -/
def a (n t : ℤ) : ℤ := k n t - 2

/-- 最低权所确定的剩余权差参数 `b = j + k - 1`。 -/
def b (n t : ℤ) : ℤ := j n t + k n t - 1

/-- 总权差 `w = a + b`。 -/
def w (n t : ℤ) : ℤ := a n t + b n t

lemma a_add_b (n t : ℤ) : a n t + b n t = w n t := rfl

lemma w_eq_n_sub_one (n t : ℤ) : w n t = n - 1 := by
  unfold w a b k j
  ring

lemma a_pos {n t : ℤ} (h : WeightBounds n t) : 1 ≤ a n t := by
  unfold a
  exact sub_le_sub_right h.k_ge_three 2

lemma b_pos {n t : ℤ} (h : WeightBounds n t) : 0 < b n t := by
  unfold b
  have hj := h.j_ge_two
  have hk := h.k_ge_three
  omega

lemma a_lt_b {n t : ℤ} (h : WeightBounds n t) : a n t < b n t := by
  rcases h with ⟨m, hn, ht₁, ht₂⟩
  unfold a b k j
  omega

lemma a_add_three_le_b {n t : ℤ} (h : WeightBounds n t) : a n t + 3 ≤ b n t := by
  rcases h with ⟨m, hn, ht₁, ht₂⟩
  unfold a b k j
  omega

lemma a_eq_two_mul_half_sub_t {n t : ℤ} (h : WeightBounds n t) :
    a n t = 2 * (n / 2) - t := by
  rcases h with ⟨m, hn, _, _⟩
  have hdiv : (2 * m : ℤ) / 2 = m := by omega
  unfold a k
  omega

lemma b_eq_t_sub_one {n t : ℤ} : b n t = t - 1 := by
  unfold b j k
  ring

lemma n_sub_t_eq_a {n t : ℤ} (_h : WeightBounds n t) : n - t = a n t := by
  unfold a k
  ring

lemma t_sub_one_eq_b {n t : ℤ} : t - 1 = b n t := (b_eq_t_sub_one (n := n) (t := t)).symm

/-- 推论 1.2 一次项的两个指数 `n - t` 与 `t - 1` 恰为 `a` 与 `b`。 -/
lemma linear_term_exponents {n t : ℤ} (_h : WeightBounds n t) :
    n - t = a n t ∧ t - 1 = b n t := by
  simp only [a, b, k, j]
  constructor <;> ring

lemma b_lt_w {n t : ℤ} (h : WeightBounds n t) : b n t < w n t := by
  unfold w
  have ha := h.a_pos
  omega

lemma w_odd {n t : ℤ} (h : WeightBounds n t) : Odd (w n t) := by
  rw [WeightBounds.w_eq_n_sub_one n t]
  rcases h.even_n with ⟨m, hm⟩
  refine ⟨m - 1, ?_⟩
  omega

lemma a_b_parity_opposite {n t : ℤ} (h : WeightBounds n t) :
    Odd (a n t + b n t) := by
  rw [WeightBounds.a_add_b n t]
  exact h.w_odd

lemma b_eq_k_sub_one_mod_two {n t : ℤ} (h : WeightBounds n t) :
    Even (b n t - a n t + 1) := by
  rcases h.j_even with ⟨r, hr⟩
  unfold a b
  refine ⟨r + 1, ?_⟩
  omega

/-- 由 `(k, j)` 恢复原始 `(n, t)`：参数逆变换。 -/
def fromParams (k j : ℤ) : ℤ × ℤ := (2 * k + j - 2, k + j)

/-- 参数空间：`k ≥ 3`、`j ≥ 2` 且 `j` 为偶数。 -/
def ParamsValid (k j : ℤ) : Prop := 3 ≤ k ∧ 2 ≤ j ∧ Even j

lemma fromParams_toParams {n t : ℤ} (_h : WeightBounds n t) :
    fromParams (k n t) (j n t) = (n, t) := by
  ext <;> simp [fromParams]
  · exact two_mul_k_add_j_sub_two n t
  · exact k_add_j n t

lemma params_valid {n t : ℤ} (h : WeightBounds n t) :
    ParamsValid (k n t) (j n t) :=
  ⟨h.k_ge_three, h.j_ge_two, h.j_even⟩

lemma toParams_fromParams {k j : ℤ} (hp : ParamsValid k j) :
    WeightBounds (fromParams k j).1 (fromParams k j).2 ∧
      WeightBounds.k (fromParams k j).1 (fromParams k j).2 = k ∧
      WeightBounds.j (fromParams k j).1 (fromParams k j).2 = j := by
  rcases hp with ⟨hk, hj, ⟨r, hr⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨k + r - 1, ?_, ?_, ?_⟩
    · simp [fromParams]
      omega
    · simp [fromParams]
      omega
    · simp [fromParams]
      omega
  · simp [WeightBounds.k, fromParams]
    ring
  · simp [WeightBounds.j, fromParams]
    ring

/-- 由最低权的剩余标号 `(a, b)` 恢复 Siegel 参数 `(k, j)`。 -/
def fromAb (a b : ℤ) : ℤ × ℤ := (a + 2, b - a - 1)

/-- 剩余标号的合法范围：`a ≥ 1`、`b - a ≥ 3` 且 `b - a + 1` 为偶数。 -/
def AbValid (a b : ℤ) : Prop := 1 ≤ a ∧ 3 ≤ b - a ∧ Even (b - a + 1)

lemma ab_valid {n t : ℤ} (h : WeightBounds n t) : AbValid (a n t) (b n t) :=
  ⟨h.a_pos, by
    have h3 := h.a_add_three_le_b
    omega, h.b_eq_k_sub_one_mod_two⟩

lemma fromAb_eq_fromParams {n t : ℤ} (_h : WeightBounds n t) :
    fromAb (a n t) (b n t) = (k n t, j n t) := by
  ext
  · simp [fromAb, a]
  · simp [fromAb, a, b]
    ring

lemma params_valid_iff_ab_valid (a b : ℤ) :
    ParamsValid (fromAb a b).1 (fromAb a b).2 ↔ AbValid a b := by
  unfold ParamsValid AbValid fromAb
  constructor
  · rintro ⟨hk, hj, hev⟩
    refine ⟨by omega, by omega, ?_⟩
    rcases hev with ⟨r, hr⟩
    refine ⟨r + 1, ?_⟩
    omega
  · rintro ⟨ha, hb, ⟨r, hr⟩⟩
    refine ⟨by omega, by omega, ?_⟩
    refine ⟨r - 1, ?_⟩
    omega

/-- 由 `(a, b)` 恢复原始权与指标 `n = a + b + 1`、`t = b + 1`。 -/
def fromAbToNT (a b : ℤ) : ℤ × ℤ := (a + b + 1, b + 1)

lemma fromAbToNT_eq {n t : ℤ} (_h : WeightBounds n t) :
    fromAbToNT (a n t) (b n t) = (n, t) := by
  ext <;> simp [fromAbToNT]
  · have hw := WeightBounds.w_eq_n_sub_one n t
    unfold w at hw
    omega
  · have hb1 := b_eq_t_sub_one (n := n) (t := t)
    omega

lemma toAb_fromAbToNT {a b : ℤ} (hv : AbValid a b) :
    WeightBounds (fromAbToNT a b).1 (fromAbToNT a b).2 ∧
      WeightBounds.a (fromAbToNT a b).1 (fromAbToNT a b).2 = a ∧
      WeightBounds.b (fromAbToNT a b).1 (fromAbToNT a b).2 = b := by
  rcases hv with ⟨ha, hb, ⟨r, hr⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨a + r, ?_, ?_, ?_⟩
    · simp [fromAbToNT]
      omega
    · simp [fromAbToNT]
      omega
    · simp [fromAbToNT]
      omega
  · simp [WeightBounds.a, WeightBounds.k, fromAbToNT]
  · simp [WeightBounds.b, WeightBounds.j, WeightBounds.k, fromAbToNT]
    ring

/-- 最低权 `(b + 1, a + 2) = (j + k, k)`。 -/
lemma lowest_weight {n t : ℤ} (_h : WeightBounds n t) :
    (b n t + 1, a n t + 2) = (j n t + k n t, k n t) := by
  ext <;> simp [b, j, k, a]

end WeightBounds

/-! ## 一级尖形式最低权与素数下界 -/

/-- AINTLIB `DimensionFormulas.lean` 第 86 行把 `Γ(1)` 尖形式空间的秩
化为零，从而对任意非零尖形式给出权 `≥ 12`。这里把该上游维数结论写成
显式命题参数，避免引入未核验的外部常量。 -/
def LevelOneCuspLowerBound (S : ℕ → Type*) (NonzeroCusp : ∀ {n : ℕ}, S n → Prop) :
    Prop :=
  ∀ {n : ℕ} (f : S n), NonzeroCusp f → 12 ≤ n

/-- 由 `p > n` 与一级非零尖形式最低权 `n ≥ 12` 推出有理素数下界。 -/
lemma prime_lower_bound {p n : ℕ} (hpn : n < p) (hn : 12 ≤ n) : 13 ≤ p := by
  omega

/-- 获取的整数下界：`p > 12`。 -/
lemma prime_lower_bound_int {p n : ℤ} (hpn : n < p) (hn : 12 ≤ n) : 13 ≤ p := by
  omega

/-- 由 `p ≥ 13` 推出 `m = (p - 1) / 2 ≥ 6`。 -/
lemma half_prime_lower_bound {p : ℕ} (hp : 13 ≤ p) : 6 ≤ (p - 1) / 2 := by
  omega

/-- 由非零尖形式最低权得到的权差界 `w = n - 1 ≥ 11`（对整数原始范围）。 -/
lemma weight_gap_lower_bound {n t : ℤ} (_h : WeightBounds n t) (hn : 12 ≤ n) :
    11 ≤ WeightBounds.w n t := by
  rw [WeightBounds.w_eq_n_sub_one n t]
  omega

/-- `p > n` 与 `w = n - 1` 给出的素数对权差界的严格不等式。 -/
lemma prime_gt_weight {p n t : ℤ} (_h : WeightBounds n t) (hpn : n < p) :
    WeightBounds.w n t + 1 < p := by
  rw [WeightBounds.w_eq_n_sub_one n t]
  omega

/-- 若存在权 `n` 的一级非零尖形式且 `n < p`，则由最低权 `12 ≤ n` 得有理素数下界 `13 ≤ p`。 -/
lemma prime_lower_bound_of_level_one {S : ℕ → Type*} {NonzeroCusp : ∀ {n : ℕ}, S n → Prop}
    (hbound : LevelOneCuspLowerBound S NonzeroCusp)
    {n p : ℕ} (f : S n) (hf : NonzeroCusp f) (hpn : n < p) :
    13 ≤ p :=
  prime_lower_bound hpn (hbound f hf)

/-- 素数 `p > 12` 时为奇素数。 -/
lemma prime_odd_of_large {p : ℕ} (hpprime : p.Prime) (hp : 13 ≤ p) : p % 2 = 1 :=
  hpprime.eq_two_or_odd.resolve_left (by omega)

/-- 由非零尖形式最低权与 `n < p` 得出的整权差界 `11 ≤ w` 与 `w + 2 ≤ p`。 -/
lemma prime_lower_bound_weights {n t p : ℤ} (_h : WeightBounds n t)
    (hn : 12 ≤ n) (hpn : n < p) :
    11 ≤ WeightBounds.w n t ∧ WeightBounds.w n t + 2 ≤ p := by
  rw [WeightBounds.w_eq_n_sub_one n t]
  omega

/-- 推论 1.2 一次项中 `ℓ^(n-t)` 与 `ℓ^(t-1)` 的自然指数换算为剩余标号 `a`、`b`。 -/
lemma corollary_one_two_exponents {n t : ℕ} (h : WeightBounds (n : ℤ) (t : ℤ)) :
    n - t = (WeightBounds.a (n : ℤ) (t : ℤ)).toNat ∧
      t - 1 = (WeightBounds.b (n : ℤ) (t : ℤ)).toNat := by
  have ht_le : t ≤ n := by
    have := h.le_pred
    omega
  have ht_pos : 1 ≤ t := by
    rcases h with ⟨m, hn, ht₁, ht₂⟩
    have ha := WeightBounds.a_pos (n := (n : ℤ)) (t := (t : ℤ)) ⟨m, hn, ht₁, ht₂⟩
    omega
  have hnt : ((n - t : ℕ) : ℤ) = (n : ℤ) - t := Nat.cast_sub ht_le
  have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Nat.cast_sub ht_pos
  have hna := WeightBounds.n_sub_t_eq_a h
  have htb := WeightBounds.t_sub_one_eq_b (n := (n : ℤ)) (t := (t : ℤ))
  constructor
  · rw [← hna, ← hnt]
    simp
  · rw [← htb, ← ht1]
    simp

end Harder
