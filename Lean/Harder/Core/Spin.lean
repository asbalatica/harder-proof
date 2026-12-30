import Mathlib

/-!
# W01: the spin local factor as an integral polynomial

Let `c = a(ℓ; f)`, `u = ℓ^a`, `v = ℓ^b` with `w = a + b`.  The congruence of
Theorem 1.1 asks for a degree-four spin polynomial which reduces, coefficient by
coefficient, to

  `(1 - c X + (u*v) X^2) (1 - u X) (1 - v X)`.

This file fixes that integral model, proves that polynomial maps commute with it,
expands all coefficients in an arbitrary commutative ring, and extracts the
linear coefficient `-(c + u + v)`.  No invertibility or distinctness of `u`, `v`
is assumed: at `ℓ = p` both vanish in the residue field, so degenerate roots
are explicitly covered.
-/

namespace Harder

open Polynomial

/-- Integral model of the target spin `L`-factor (degree ≤ 4). -/
noncomputable def targetPoly {R : Type*} [CommRing R] (c u v : R) : R[X] :=
  (1 - C c * X + C (u * v) * X ^ 2) * (1 - C u * X) * (1 - C v * X)

/-- Reduction to a residue ring is computed coefficientwise on the integral model. -/
theorem targetPoly_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c u v : R) :
    (targetPoly c u v).map φ = targetPoly (φ c) (φ u) (φ v) := by
  simp [targetPoly]

theorem targetPoly_coeff_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c u v : R) (n : ℕ) :
    ((targetPoly c u v).map φ).coeff n = φ ((targetPoly c u v).coeff n) := by
  simp

/-- The full expansion.  The roots are not required to be distinct or units. -/
theorem targetPoly_eq_expanded {R : Type*} [CommRing R] (c u v : R) :
    targetPoly c u v =
      1 - C (c + u + v) * X + C (2 * (u * v) + c * (u + v)) * X ^ 2
        - C ((u * v) * (c + u + v)) * X ^ 3 + C ((u * v) ^ 2) * X ^ 4 := by
  simp only [targetPoly, map_add, map_mul, map_pow, map_ofNat]
  ring

@[simp]
theorem targetPoly_coeff_zero {R : Type*} [CommRing R] (c u v : R) :
    (targetPoly c u v).coeff 0 = 1 := by
  rw [targetPoly_eq_expanded]
  simp

/-- The linear coefficient.  This is the trace congruence of Corollary 1.2
    after taking negatives on both sides. -/
@[simp]
theorem targetPoly_coeff_one {R : Type*} [CommRing R] (c u v : R) :
    (targetPoly c u v).coeff 1 = -(c + u + v) := by
  rw [targetPoly_eq_expanded]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

@[simp]
theorem targetPoly_coeff_two {R : Type*} [CommRing R] (c u v : R) :
    (targetPoly c u v).coeff 2 = 2 * (u * v) + c * (u + v) := by
  rw [targetPoly_eq_expanded]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

@[simp]
theorem targetPoly_coeff_three {R : Type*} [CommRing R] (c u v : R) :
    (targetPoly c u v).coeff 3 = -((u * v) * (c + u + v)) := by
  rw [targetPoly_eq_expanded]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

@[simp]
theorem targetPoly_coeff_four {R : Type*} [CommRing R] (c u v : R) :
    (targetPoly c u v).coeff 4 = (u * v) ^ 2 := by
  rw [targetPoly_eq_expanded]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

theorem targetPoly_degree_le {R : Type*} [CommRing R] (c u v : R) :
    (targetPoly c u v).degree ≤ 4 := by
  rw [targetPoly_eq_expanded]
  compute_degree!

theorem targetPoly_coeff_eq_zero_of_four_lt {R : Type*} [CommRing R]
    (c u v : R) {n : ℕ} (hn : 4 < n) :
    (targetPoly c u v).coeff n = 0 := by
  rw [targetPoly_eq_expanded]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  have hn3 : n ≠ 3 := by omega
  have hn4 : n ≠ 4 := by omega
  simp [hn0, hn1, hn2, hn3, hn4, eq_comm]

/-- `u * v = ℓ^(a+b) = ℓ^w`; this removes the difference between the
    quadratic coefficient and the exponent used in the spin factor. -/
theorem targetPoly_pow_add {R : Type*} [CommRing R] (ℓ c : R) (a b : ℕ) :
    targetPoly c (ℓ ^ a) (ℓ ^ b) =
      (1 - C c * X + C (ℓ ^ (a + b)) * X ^ 2) *
        (1 - C (ℓ ^ a) * X) * (1 - C (ℓ ^ b) * X) := by
  simp [targetPoly, pow_add]

/-- Degenerate roots at `ℓ = p`: `u = v = 0` in the residue field. -/
@[simp]
theorem targetPoly_zero_roots {R : Type*} [CommRing R] (c : R) :
    targetPoly c 0 0 = 1 - C c * X := by
  simp [targetPoly]

theorem targetPoly_zero_roots_degree_le {R : Type*} [CommRing R] (c : R) :
    (targetPoly c 0 0).degree ≤ 1 := by
  rw [targetPoly_zero_roots]
  compute_degree!

@[simp]
theorem targetPoly_zero_roots_coeff_one {R : Type*} [CommRing R] (c : R) :
    (targetPoly c 0 0).coeff 1 = -c := by
  rw [targetPoly_zero_roots]
  simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
  norm_num

/-- Repeated roots `u = v` need no semisimplicity hypothesis. -/
theorem targetPoly_repeated_roots {R : Type*} [CommRing R] (c u : R) :
    targetPoly c u u =
      (1 - C c * X + C (u ^ 2) * X ^ 2) * (1 - C u * X) ^ 2 := by
  simp [targetPoly, pow_two, mul_assoc]

/-- A spin local factor over the common residue field is the reduction of an
    integral model.  Keeping the lift explicit makes the congruence at `p` and
    at `ℓ ≠ p` use one and the same witness. -/
def IsSpinLift {O κ : Type*} [CommRing O] [CommRing κ]
    (φ : O →+* κ) (c u v : O) (P : κ[X]) : Prop :=
  P = (targetPoly c u v).map φ

theorem isSpinLift_model {O κ : Type*} [CommRing O] [CommRing κ]
    (φ : O →+* κ) (c u v : O) :
    IsSpinLift φ c u v (targetPoly (φ c) (φ u) (φ v)) := by
  rw [IsSpinLift, targetPoly_map]

/-- Coefficientwise integral preimages determine the reduced local factor. -/
theorem isSpinLift_of_coeff {O κ : Type*} [CommRing O] [CommRing κ]
    (φ : O →+* κ) (c u v : O) (P : κ[X])
    (h : ∀ n, P.coeff n = φ ((targetPoly c u v).coeff n)) :
    IsSpinLift φ c u v P := by
  rw [IsSpinLift]
  ext n
  rw [h n]
  simp

theorem isSpinLift_coeff {O κ : Type*} [CommRing O] [CommRing κ]
    (φ : O →+* κ) (c u v : O) (P : κ[X])
    (hP : IsSpinLift φ c u v P) (n : ℕ) :
    P.coeff n = φ ((targetPoly c u v).coeff n) := by
  rw [hP]
  simp

/-- The linear coefficient of the reduced spin factor is
    `-(a(ℓ;f) + ℓ^a + ℓ^b)` in the residue field, also when `ℓ = p`. -/
theorem isSpinLift_coeff_one {O κ : Type*} [CommRing O] [CommRing κ]
    (φ : O →+* κ) (c u v : O) (P : κ[X])
    (hP : IsSpinLift φ c u v P) :
    P.coeff 1 = -(φ c + φ u + φ v) := by
  rw [isSpinLift_coeff φ c u v P hP 1, targetPoly_coeff_one]
  simp

end Harder
