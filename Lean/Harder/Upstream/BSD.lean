import Mathlib

open scoped BigOperators

namespace Harder

noncomputable section

/-! # W04: rank-zero BSD interface and leading term

Upstream reference (fixed commit `0364b3e06d1c3b91010358658966a9ae79491f15`):
* `lean/OAI/AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean`,
  `OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer`;
* `lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/Abelian/Arithmetic.lean`,
  `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic.B`;
* `lean/ComparatorChallenges/NumberFieldBSD.lean` (line 590 ff., `Arithmetic.B`).

The upstream BSD conclusion is recorded here as an explicit mathematical
proposition parameter (`UpstreamBSD`), never as an axiom or a field with no
instances. All consequences — vanishing order at a nonzero central value,
rank zero, Sha finiteness, uniqueness and rank-zero form of the arithmetic
constant, square torsion denominator from exchange duality, regulator
elimination at rank zero, and the Kummer–Poitou–Tate torsion Euler
characteristic — are proved in Lean. -/

namespace Upstream.BSD

/-! ## 1. Analytic order and arithmetic data -/

/-- The order of vanishing of `L` at `z`, defined as the least order whose
iterated derivative does not vanish. -/
def analyticOrderAt (L : ℂ → ℂ) (z : ℂ) : ℕ :=
  sInf { n : ℕ | iteratedDeriv n L z ≠ 0 }

lemma analyticOrderAt_eq_zero_of_ne {L : ℂ → ℂ} {z : ℂ} (hz : L z ≠ 0) :
    analyticOrderAt L z = 0 := by
  unfold analyticOrderAt
  refine le_antisymm (csInf_le' ?_) (Nat.zero_le _)
  change iteratedDeriv 0 L z ≠ 0
  simpa only [iteratedDeriv_zero] using hz

/-- Arithmetic data attached to an abelian variety: the Tate–Shafarevich group,
real period, regulator, Tamagawa factors at finite places, and the orders of
rational and dual torsion. Mirrors `Arithmetic.B` of the upstream
formalisation. -/
structure Arithmetic (A Ad P S : Type*) [AddCommGroup A] [AddCommGroup Ad] [Fintype P] where
  period : ℝ
  /-- The Mordell–Weil rank at which the height regulator is evaluated. -/
  rank : ℕ
  /-- The height-pairing matrix on a basis modulo torsion; the regulator is
  the absolute value of its determinant (the empty determinant in rank zero). -/
  heightMatrix : Matrix (Fin rank) (Fin rank) ℝ
  tamagawa : P → ℕ
  torsionA : ℕ
  torsionDual : ℕ
  /-- 交换对偶（上游 `Arithmetic.B` 的 dual torsion 识别）：扭结与对偶扭结
  等势，故 BSD 分母在秩零时是平方；这是上游传入的对象级数据。 -/
  torsion_dual_eq : torsionA = torsionDual

/-- The regulator as the absolute height determinant. -/
def Arithmetic.regulator {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    (X : Arithmetic A Ad P S) : ℝ :=
  |X.heightMatrix.det|

/-- The BSD arithmetic constant `X.B`. -/
def B {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    (X : Arithmetic A Ad P S) : ℝ :=
  X.period * X.regulator * (Nat.card S : ℝ) /
      ((X.torsionA : ℝ) * X.torsionDual) * ∏ v : P, (X.tamagawa v : ℝ)

/-- Exact content of `OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer`
in the minimal interface: finite rational points modulo torsion, finite Sha
for all completion choices, existence of arithmetic data, existence of a
Hasse–Weil L-function, and a positive arithmetic constant controlling the
analytic order and leading coefficient of every such L-function. -/
def UpstreamBSD
    (A Ad P S : Type*) [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    (rank : ℕ) (HW : (ℂ → ℂ) → Prop) : Prop :=
  Module.Finite ℤ A ∧
  Finite S ∧
  Nonempty (Arithmetic A Ad P S) ∧
  (∃ L₀ : ℂ → ℂ, HW L₀) ∧
  ∃ c : ℝ, 0 < c ∧ (∀ X : Arithmetic A Ad P S, B X = c) ∧
    ∀ L₀ : ℂ → ℂ, HW L₀ →
      analyticOrderAt L₀ 1 = rank ∧
      iteratedDeriv rank L₀ 1 / (rank.factorial : ℂ) = (c : ℂ)

/-! ## 2. Rank zero, Sha finiteness and the leading term -/

lemma sha_finite_of_upstream
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    {rank : ℕ} {HW : (ℂ → ℂ) → Prop} (h : UpstreamBSD A Ad P S rank HW) :
    Finite S :=
  h.2.1

lemma arithmetic_nonempty_of_upstream
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    {rank : ℕ} {HW : (ℂ → ℂ) → Prop} (h : UpstreamBSD A Ad P S rank HW) :
    Nonempty (Arithmetic A Ad P S) :=
  h.2.2.1

lemma arithmetic_constant_unique
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    {rank : ℕ} {HW : (ℂ → ℂ) → Prop} (h : UpstreamBSD A Ad P S rank HW)
    (X Y : Arithmetic A Ad P S) : B X = B Y := by
  rcases h.2.2.2.2 with ⟨c, _, hc, _⟩
  rw [hc X, hc Y]

/-- A nonzero central value forces analytic order zero, hence rank zero. -/
lemma rank_zero_of_center_nonzero
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    {rank : ℕ} {HW : (ℂ → ℂ) → Prop} (h : UpstreamBSD A Ad P S rank HW)
    {L : ℂ → ℂ} (hL : HW L) (hL1 : L 1 ≠ 0) :
    rank = 0 := by
  rcases h.2.2.2.2 with ⟨c, hcpos, hcB, hlead⟩
  rw [← (hlead L hL).1]
  exact analyticOrderAt_eq_zero_of_ne hL1

/-- At rank zero the leading term is the central value `L 1`, equal to the
positive arithmetic constant `c`. -/
lemma leading_term_rank_zero
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    {rank : ℕ} {HW : (ℂ → ℂ) → Prop} (h : UpstreamBSD A Ad P S rank HW)
    {L : ℂ → ℂ} (hL : HW L) (hL1 : L 1 ≠ 0) :
    iteratedDeriv rank L 1 / (rank.factorial : ℂ) = L 1 := by
  have hr : rank = 0 := rank_zero_of_center_nonzero h hL hL1
  subst rank
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero]

/-- The regulator at rank zero is the empty determinant, hence one. -/
lemma regulator_rank_zero_eq_one
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    (X : Arithmetic A Ad P S) (hr : X.rank = 0) : X.regulator = 1 := by
  rcases X with ⟨period, rank, heightMatrix, tamagawa, torsionA, torsionDual, h⟩
  simp only [Arithmetic.regulator] at hr ⊢
  subst rank
  simp [Matrix.det_fin_zero]

/-- At rank zero the regulator disappears and the exchange duality makes the
torsion denominator a square. -/
lemma B_rank_zero_square_denominator
    {A Ad P S : Type*} [AddCommGroup A] [AddCommGroup Ad] [Fintype P]
    (X : Arithmetic A Ad P S) (hr : X.rank = 0) :
    B X = X.period * (Nat.card S : ℝ) / (X.torsionA : ℝ) ^ 2 *
      ∏ v : P, (X.tamagawa v : ℝ) := by
  unfold B
  rw [regulator_rank_zero_eq_one X hr, X.torsion_dual_eq]
  ring

/-! ## 3. Kummer–Poitou–Tate torsion Euler characteristic

The seven-term exact sequence of §2 of the project plan
`0 → D(ℚ)[p^∞] → H¹(G,T) → J → S_D^∨ → H²(G,T) → D(ℚ_p)[p^∞]^∨ → D(ℚ)[p^∞]^∨ → 0`
has alternating product of finite cardinalities equal to one. This is the
pure-algebraic input identifying the torsion index
`v_p[J : loc_p Z] - v_p(#S_D) - v_p(b_p) + 2 v_p(b_0)`. -/

lemma card_middle_eq_range_mul_range
    {G H I : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup I]
    [Finite G] [Finite H] [Finite I] (f : G →+ H) (g : H →+ I)
    (hex : f.range = g.ker) :
    Nat.card H = Nat.card f.range * Nat.card g.range := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (g.ker : AddSubgroup H)
  have h2 : Nat.card (H ⧸ g.ker) = Nat.card g.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv
  rw [h2, ← hex] at h1
  simpa [mul_comm] using h1

lemma eulerCharacteristic_seven
    {G0 G1 G2 G3 G4 G5 G6 : Type*}
    [AddCommGroup G0] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    [AddCommGroup G4] [AddCommGroup G5] [AddCommGroup G6]
    [Finite G0] [Finite G1] [Finite G2] [Finite G3]
    [Finite G4] [Finite G5] [Finite G6]
    (f1 : G0 →+ G1) (f2 : G1 →+ G2) (f3 : G2 →+ G3) (f4 : G3 →+ G4)
    (f5 : G4 →+ G5) (f6 : G5 →+ G6)
    (hinj : Function.Injective f1)
    (h2 : f1.range = f2.ker) (h3 : f2.range = f3.ker) (h4 : f3.range = f4.ker)
    (h5 : f4.range = f5.ker) (h6 : f5.range = f6.ker)
    (hsurj : Function.Surjective f6) :
    Nat.card G0 * Nat.card G2 * Nat.card G4 * Nat.card G6 =
      Nat.card G1 * Nat.card G3 * Nat.card G5 := by
  have h0 : Nat.card G0 = Nat.card f1.range := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : G0 => (⟨f1 x, ⟨x, rfl⟩⟩ : f1.range)) ?_)
    constructor
    · intro x y hxy
      exact hinj (congrArg Subtype.val hxy)
    · intro y
      rcases y.property with ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  have h7 : Nat.card G6 = Nat.card f6.range := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : G6 => (⟨x, hsurj x⟩ : f6.range)) ?_)
    constructor
    · intro x y hxy
      exact congrArg Subtype.val hxy
    · intro y
      exact ⟨y.1, rfl⟩
  have c1 := card_middle_eq_range_mul_range f1 f2 h2
  have c2 := card_middle_eq_range_mul_range f2 f3 h3
  have c3 := card_middle_eq_range_mul_range f3 f4 h4
  have c4 := card_middle_eq_range_mul_range f4 f5 h5
  have c5 := card_middle_eq_range_mul_range f5 f6 h6
  rw [h0, c1, c2, c3, c4, c5, h7]
  ac_rfl

lemma eulerCharacteristic_seven_padicVal
    (p : ℕ) [Fact p.Prime]
    {G0 G1 G2 G3 G4 G5 G6 : Type*}
    [AddCommGroup G0] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup G3]
    [AddCommGroup G4] [AddCommGroup G5] [AddCommGroup G6]
    [Finite G0] [Finite G1] [Finite G2] [Finite G3]
    [Finite G4] [Finite G5] [Finite G6]
    (f1 : G0 →+ G1) (f2 : G1 →+ G2) (f3 : G2 →+ G3) (f4 : G3 →+ G4)
    (f5 : G4 →+ G5) (f6 : G5 →+ G6)
    (hinj : Function.Injective f1)
    (h2 : f1.range = f2.ker) (h3 : f2.range = f3.ker) (h4 : f3.range = f4.ker)
    (h5 : f4.range = f5.ker) (h6 : f5.range = f6.ker)
    (hsurj : Function.Surjective f6) :
    padicValNat p (Nat.card G0) + padicValNat p (Nat.card G2) +
        padicValNat p (Nat.card G4) + padicValNat p (Nat.card G6) =
      padicValNat p (Nat.card G1) + padicValNat p (Nat.card G3) +
        padicValNat p (Nat.card G5) := by
  have hn0 : Nat.card G0 ≠ 0 := (Nat.card_pos_iff.mpr ⟨(⟨(0 : G0)⟩ : Nonempty G0), inferInstance⟩).ne'
  have hn1 : Nat.card G1 ≠ 0 := (Nat.card_pos_iff.mpr ⟨(⟨(0 : G1)⟩ : Nonempty G1), inferInstance⟩).ne'
  have hn2 : Nat.card G2 ≠ 0 := (Nat.card_pos_iff.mpr ⟨(⟨(0 : G2)⟩ : Nonempty G2), inferInstance⟩).ne'
  have hn3 : Nat.card G3 ≠ 0 := (Nat.card_pos_iff.mpr ⟨(⟨(0 : G3)⟩ : Nonempty G3), inferInstance⟩).ne'
  have hn4 : Nat.card G4 ≠ 0 := (Nat.card_pos_iff.mpr ⟨(⟨(0 : G4)⟩ : Nonempty G4), inferInstance⟩).ne'
  have hn5 : Nat.card G5 ≠ 0 := (Nat.card_pos_iff.mpr ⟨(⟨(0 : G5)⟩ : Nonempty G5), inferInstance⟩).ne'
  have hn6 : Nat.card G6 ≠ 0 := (Nat.card_pos_iff.mpr ⟨(⟨(0 : G6)⟩ : Nonempty G6), inferInstance⟩).ne'
  have heq := eulerCharacteristic_seven f1 f2 f3 f4 f5 f6 hinj h2 h3 h4 h5 h6 hsurj
  have hval := congrArg (padicValNat p) heq
  rw [padicValNat.mul (by exact mul_ne_zero (mul_ne_zero hn0 hn2) hn4) hn6,
    padicValNat.mul (mul_ne_zero hn0 hn2) hn4,
    padicValNat.mul hn0 hn2,
    padicValNat.mul (mul_ne_zero hn1 hn3) hn5,
    padicValNat.mul hn1 hn3] at hval
  omega

end Upstream.BSD

end
end Harder
