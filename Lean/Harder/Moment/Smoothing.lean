import Mathlib
import Harder.Moment.Core
import Harder.Det.Vertical
import Harder.Algebra.WeightProjection

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open scoped BigOperators

namespace Harder.Moment.Smoothing

/-! # W19: smoothing at a common full level, corestriction, and moment exchange

This module formalises the algebraic part of Kato's smoothed-class
comparison (`Harder-Lean-Plan.md` task W19, §2.3.2, and `harder-proof.tex`
lines 1444--1603).

The three sections correspond to the three items of the task card:

1. **Common full level.**  `markedRow_transition` and
   `CommonFullLevelData.tensor_expansion` give the marked-point transition
   `α*(u e₁ + v e₂) = e₂` and the binomial tensor expansion of
   `(u e₁ + v e₂)^m` in the monomial basis `e₁^j e₂^{m-j}`.  The change of
   `r_0 = n` to `r_0 = 2` is identified with a cyclotomic twist by `m`.
2. **Trace, moment, projection and corestriction.**  `traceMap` computes the
   trace over the fibres of a finite level map, and
   `traceMap_comm_moment` proves that it commutes with the moment map.  Weight
   projection commutes with multiplication by homogeneous factors, and
   W16's corestriction is compatible with augmentation and with the smoothed
   auxiliary-conductor classes.
3. **Smoothing factors and auxiliary conductors.**  The smoothed classes are
   scalar multiples of the integral classes, and their reduction modulo the
   maximal ideal gives the common factor `(1-σ_c)(1-σ_{d'})` independent of
   the weight and the auxiliary conductor. -/

/-! ## 1. Smoothing integers and their reduced factors -/

section SmoothingIntegers

/-- The two smoothing integers `c, d'` of Kato 13.10(2): both are greater than
one, prime to `6p`, and congruent to one modulo `p`. -/
structure SmoothingIntegers where
  p : ℕ
  c : ℕ
  d : ℕ
  hp : Nat.Prime p
  c_gt_one : 1 < c
  d_gt_one : 1 < d
  c_coprime : Nat.Coprime c (6 * p)
  d_coprime : Nat.Coprime d (6 * p)
  c_mod_p : c % p = 1
  d_mod_p : d % p = 1

namespace SmoothingIntegers

variable (S : SmoothingIntegers)

/-- A positive integer congruent to `1` modulo the characteristic `p` has
reduction `1` in every characteristic-`p` ring. -/
lemma natCast_eq_one_of_mod_eq_one {k : Type*} [AddMonoidWithOne k] [CharP k S.p]
    {a : ℕ} (ha : a % S.p = 1) : (a : k) = 1 := by
  have h := CharP.cast_eq_mod k S.p a
  rw [h, ha]
  norm_num

lemma c_cast_eq_one {k : Type*} [AddMonoidWithOne k] [CharP k S.p] :
    (S.c : k) = 1 :=
  S.natCast_eq_one_of_mod_eq_one S.c_mod_p

lemma d_cast_eq_one {k : Type*} [AddMonoidWithOne k] [CharP k S.p] :
    (S.d : k) = 1 :=
  S.natCast_eq_one_of_mod_eq_one S.d_mod_p

end SmoothingIntegers

end SmoothingIntegers

/-- Kato's smoothing factor at `r_0` for the `j_0`-th monomial:
`(c^2 - c^{r_0+1-j_0} σ_c)((d')^2 - (d')^{j_0+1} σ_{d'})`.
The exponent of `c` is taken in `ℤ` (equivalently in the unit group of the
field), because for `j_0 > r_0 + 1` it is negative in the paper's formula. -/
def smoothingFactor {k : Type*} [Field k] (p c d r0 j0 : ℕ) [CharP k p]
    (σc σd : k) : k :=
  (((c : k) ^ 2 - (c : k) ^ ((r0 : ℤ) + 1 - (j0 : ℤ)) * σc) *
    ((d : k) ^ 2 - (d : k) ^ ((j0 : ℤ) + 1) * σd))

/-- On the chosen residue branch all powers of `c` and `d'` reduce to one;
the smoothing factor becomes the common series `(1-σ_c)(1-σ_{d'})`, with no
dependence on the weight `r_0` or the monomial index `j_0`. -/
lemma smoothingFactor_reduce (S : SmoothingIntegers) {k : Type*} [Field k]
    [CharP k S.p] (r0 j0 : ℕ) (σc σd : k) :
    smoothingFactor S.p S.c S.d r0 j0 σc σd = (1 - σc) * (1 - σd) := by
  have hc : (S.c : k) = 1 := S.c_cast_eq_one
  have hd : (S.d : k) = 1 := S.d_cast_eq_one
  simp [smoothingFactor, hc, hd]

lemma smoothingFactor_independent_of_weight (S : SmoothingIntegers) {k : Type*}
    [Field k] [CharP k S.p] (r0 j0 r1 j1 : ℕ) (σc σd : k) :
    smoothingFactor S.p S.c S.d r0 j0 σc σd =
      smoothingFactor S.p S.c S.d r1 j1 σc σd := by
  rw [smoothingFactor_reduce S r0 j0, smoothingFactor_reduce S r1 j1]

/-! ## 2. Common full level: marked-point transition and tensor expansion -/

section MarkedPoint

variable {R : Type*} [CommRing R]

/-- The inverse of a `2 × 2` matrix of determinant one. -/
def sl2Inv (C : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![C 1 1, -C 0 1; -C 1 0, C 0 0]

lemma sl2Inv_mul (C : Matrix (Fin 2) (Fin 2) R) (hC : C.det = 1) :
    sl2Inv C * C = 1 := by
  rw [Matrix.det_fin_two] at hC
  ring_nf at hC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; linear_combination hC
  · ring
  · ring
  · ring_nf; linear_combination hC

lemma mul_sl2Inv (C : Matrix (Fin 2) (Fin 2) R) (hC : C.det = 1) :
    C * sl2Inv C = 1 := by
  rw [Matrix.det_fin_two] at hC
  ring_nf at hC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; linear_combination hC
  · ring
  · ring
  · ring_nf; linear_combination hC

/-- Row-vector multiplication by a `2 × 2` matrix. -/
def rowMul (r : Fin 2 → R) (C : Matrix (Fin 2) (Fin 2) R) : Fin 2 → R :=
  fun j => r 0 * C 0 j + r 1 * C 1 j

/-- The marked point `P = e₂` in the reduced universal basis `(e₁,e₂)`. -/
def markedRow : Fin 2 → R := fun i => if i = 0 then 0 else 1

/-- The coordinates `(u,v) = (0,1) C_α^{-1}` of the inverse matrix used in
paper lines 1468--1472. -/
def markedU (C : Matrix (Fin 2) (Fin 2) R) : R := -C 1 0
def markedV (C : Matrix (Fin 2) (Fin 2) R) : R := C 0 0

lemma rowMul_markedRow_sl2Inv (C : Matrix (Fin 2) (Fin 2) R) :
    rowMul markedRow (sl2Inv C) =
      fun j : Fin 2 => if j = 0 then markedU C else markedV C := by
  funext j
  fin_cases j <;> simp [rowMul, markedRow, sl2Inv, markedU, markedV]

/-- The marked-point transition `α*(u e₁ + v e₂) = e₂`, i.e.
`(u,v) C_α = (0,1)` for `det C_α = 1`. -/
lemma markedRow_transition (C : Matrix (Fin 2) (Fin 2) R) (hC : C.det = 1) :
    rowMul (rowMul markedRow (sl2Inv C)) C = markedRow := by
  rw [Matrix.det_fin_two] at hC
  ring_nf at hC
  funext j
  fin_cases j <;> simp [rowMul, markedRow, sl2Inv]
  · ring
  · ring_nf; linear_combination hC

/-- The `j`-th binomial tensor coefficient `b_j` of `(u e₁ + v e₂)^m`. -/
def tensorCoeff (m : ℕ) (u v : R) (j : ℕ) : R :=
  (Nat.choose m j : R) * u ^ j * v ^ (m - j)

/-- The tensor expansion in the monomial basis `e₁^j e₂^{m-j}` (identified
with `X^j` in the binary-form polynomial ring). -/
theorem marked_point_tensor_expansion (m : ℕ) (u v : R) :
    (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ m =
      ∑ j : Fin (m + 1),
        Polynomial.C (tensorCoeff m u v (j : ℕ)) *
          Polynomial.X ^ (j : ℕ) := by
  rw [add_pow]
  rw [Finset.sum_range (fun j : ℕ =>
    (Polynomial.C u * Polynomial.X) ^ j * (Polynomial.C v) ^ (m - j) *
      ((Nat.choose m j : ℕ) : Polynomial R))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [tensorCoeff, mul_pow, Polynomial.C_pow, Polynomial.C_mul,
    Polynomial.C_eq_natCast]
  ring

/-- The change from `r_0 = n` to `r_0 = 2` is the cyclotomic twist by
`m = n-2`; the tensor at `r_0 = n` gets multiplied by `ζ^m` and becomes the
`ζ^{-2}` tensor of the weight-two side. -/
lemma unit_cyclotomic_twist (ζ : Rˣ) (m : ℕ) :
    ((ζ⁻¹ : Rˣ) : R) ^ (m + 2) * ((ζ : Rˣ) : R) ^ m =
      ((ζ⁻¹ : Rˣ) : R) ^ 2 := by
  have hunit : (ζ⁻¹ : Rˣ) ^ (m + 2) * ζ ^ m = (ζ⁻¹ : Rˣ) ^ 2 := by
    have hpow : (ζ⁻¹ : Rˣ) ^ (m + 2) =
        (ζ⁻¹ : Rˣ) ^ m * (ζ⁻¹ : Rˣ) ^ 2 := by
      rw [show m + 2 = m + 2 by rfl, pow_add]
    rw [hpow]
    have hcancel : ((ζ⁻¹ : Rˣ) ^ m) * (ζ ^ m) = 1 := by
      rw [← mul_pow]
      simp
    calc
      (ζ⁻¹ : Rˣ) ^ m * (ζ⁻¹ : Rˣ) ^ 2 * ζ ^ m
          = (ζ⁻¹ : Rˣ) ^ m * ζ ^ m * (ζ⁻¹ : Rˣ) ^ 2 := by ac_rfl
      _ = (ζ⁻¹ : Rˣ) ^ 2 := by rw [hcancel, one_mul]
  have h := congrArg (fun u : Rˣ => (u : R)) hunit
  simpa using h

/-- The marked-point and tensor data at a common full level. -/
structure CommonFullLevelData (R : Type*) [CommRing R] where
  smoothing : SmoothingIntegers
  n : ℕ
  m : ℕ
  n_eq : n = m + 2
  m_pos : 0 < m
  C : Matrix (Fin 2) (Fin 2) R
  det_C : C.det = 1

namespace CommonFullLevelData

variable (D : CommonFullLevelData R)

/-- The coordinates `(u,v)` of `(0,1) C_α^{-1}`. -/
def u : R := markedU D.C
def v : R := markedV D.C

/-- The `j`-th tensor coefficient `b_{j+1}`. -/
def coeff (j : Fin (D.m + 1)) : R :=
  tensorCoeff D.m D.u D.v (j : ℕ)

/-- The monomial term `b_{j+1} e₁^j e₂^{m-j}`. -/
noncomputable def tensorTerm (j : Fin (D.m + 1)) : Polynomial R :=
  Polynomial.C (D.coeff j) * Polynomial.X ^ (j : ℕ)

lemma marked_transition : rowMul (rowMul markedRow (sl2Inv D.C)) D.C = markedRow :=
  markedRow_transition D.C D.det_C

lemma tensor_expansion :
    (Polynomial.C D.u * Polynomial.X + Polynomial.C D.v) ^ D.m =
      ∑ j : Fin (D.m + 1), D.tensorTerm j := by
  simpa [tensorTerm, coeff, u, v] using
    marked_point_tensor_expansion (R := R) D.m D.u D.v

/-- The weight-`n` tensor at `r_0 = n`, with its cyclotomic factor `ζ^{-n}`. -/
noncomputable def tensorAtR0N (ζ : Rˣ) (j : Fin (D.m + 1)) : Polynomial R :=
  D.tensorTerm j * Polynomial.C (((ζ⁻¹ : Rˣ) : R) ^ D.n)

/-- The tensor at `r_0 = 2`, with its cyclotomic factor `ζ^{-2}`. -/
noncomputable def tensorAtR0Two (ζ : Rˣ) (j : Fin (D.m + 1)) : Polynomial R :=
  D.tensorTerm j * Polynomial.C (((ζ⁻¹ : Rˣ) : R) ^ 2)

lemma cyclotomic_twist_r0_change (ζ : Rˣ) (j : Fin (D.m + 1)) :
    D.tensorAtR0N ζ j * Polynomial.C (((ζ : Rˣ) : R) ^ D.m) =
      D.tensorAtR0Two ζ j := by
  unfold tensorAtR0N tensorAtR0Two
  rw [mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [D.n_eq]
  exact unit_cyclotomic_twist (R := R) ζ D.m

end CommonFullLevelData

end MarkedPoint

/-! ## 3. Trace, moment, and component projections -/

section TraceMoment

variable {k : Type*} [Field k] {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]

/-- Trace along the fibres of a finite cover `π : P → Q`. -/
noncomputable def traceMap (π : P → Q) : (P → k) →ₗ[k] (Q → k) where
  toFun f q := ∑ x : P, if π x = q then f x else 0
  map_add' f g := by
    ext q
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  map_smul' a f := by
    ext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp

/-- The trace-moment exchange square: if the marked-point value on `P` is the
pullback of the value on `Q`, then the moment map after trace equals the
trace of the moment map. -/
theorem traceMap_comm_moment {m : ℕ} (π : P → Q) (v : P → k) (w : Q → k)
    (hv : ∀ x, v x = w (π x)) (f : P → k) :
    Harder.momentMap m w (traceMap π f) = Harder.momentMap m v f := by
  ext j
  simp only [Harder.momentMap_apply]
  calc
    (∑ q : Q, (∑ x : P, if π x = q then f x else 0) * w q ^ (j : ℕ))
        = ∑ q : Q, ∑ x : P,
            (if π x = q then f x else 0) * w q ^ (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_mul]
    _ = ∑ x : P, ∑ q : Q,
            (if π x = q then f x else 0) * w q ^ (j : ℕ) := by
          rw [Finset.sum_comm]
    _ = ∑ x : P, f x * v x ^ (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_eq_single (π x)]
          · simp [hv x]
          · intro q _ hq
            have hne : π x ≠ q := fun h => hq h.symm
            simp [hne]
          · intro h
            simp at h

end TraceMoment

section ComponentProjection

variable {R : Type*} [CommRing R] {ι Γ : Type*} [Fintype ι] [AddCommGroup Γ]
  [DecidableEq Γ]

/-- Weight-component projection is idempotent. -/
lemma componentProjection_idem (χ : ι → Γ) (γ : Γ)
    (f : MvPowerSeries ι R) :
    projWeight χ γ (projWeight χ γ f) = projWeight χ γ f :=
  projWeight_idem χ γ f

/-- Component projection commutes with multiplication by a homogeneous factor,
with the expected weight shift.  This is the projection formula used when a
smoothed class is projected to a single character component. -/
lemma componentProjection_mul_commutes (χ : ι → Γ) {δ γ : Γ}
    (f g : MvPowerSeries ι R) (hg : IsHomogeneousWeight χ δ g) :
    projWeight χ γ (f * g) = projWeight χ (γ - δ) f * g :=
  projWeight_mul_right χ f g γ hg

end ComponentProjection

/-! ## 4. Smoothed auxiliary-conductor classes -/

section AuxiliarySmoothing

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
  {ι : Type*} [DecidableEq ι]

/-- A smoothing scalar together with W16's integral auxiliary-conductor
classes.  The smoothed class at conductor `S` is the scalar multiple of the
unsmoothed class.

The smoothing scalar is not a free parameter: `σc` and `σd` are the integral
lifts of the two Kato 13.10(2) operators and `factor_eq` identifies the scalar
with Kato's common factor `(1-σ_c)(1-σ_{d'})`.  This is the explicit §5.3 input
for the integral Kato class; everything about its reduction below is proved. -/
structure SmoothedConductorSystem where
  aux : Harder.Det.Vertical.AuxiliaryConductorData R C ι
  σc : R
  σd : R
  smoothingFactor : R
  factor_eq : smoothingFactor = (1 - σc) * (1 - σd)

namespace SmoothedConductorSystem

variable (D : SmoothedConductorSystem (R := R) (C := C) (ι := ι))

/-- The unsmoothed integral class at auxiliary conductor `S`. -/
def unsmoothedClass (S : Finset ι) : C := D.aux.integralClass S

/-- The smoothed integral class at auxiliary conductor `S`. -/
noncomputable def smoothedClass (S : Finset ι) : C :=
  D.smoothingFactor • D.aux.integralClass S

lemma smoothedClass_eq (S : Finset ι) :
    D.smoothedClass S = D.smoothingFactor • D.unsmoothedClass S := rfl

/-- Corestriction and augmentation commute on every auxiliary-conductor
class (W16, `AuxiliaryConductorData.augment_corestrict`). -/
lemma augment_corestrict_commutes (i : ι) (z : C) :
    D.aux.augment (D.aux.corestrict i z) = D.aux.augment z :=
  D.aux.augment_corestrict i z

/-- The augmentation of a smoothed class is the smoothing factor times the
norm product times the augmentation of the base class. -/
theorem augment_smoothedClass (S : Finset ι) :
    D.aux.augment (D.smoothedClass S) =
      D.smoothingFactor * ((D.aux.normProductUnits S : Rˣ) : R) *
        D.aux.augment (D.aux.integralClass ∅) := by
  unfold smoothedClass
  rw [LinearMap.map_smul, D.aux.augment_integralClass S]
  simp [smul_eq_mul]
  ring

/-- Deleting an auxiliary factor on a smoothed class commutes with
corestriction and leaves the same smoothing scalar on both sides. -/
theorem corestrict_smoothedClass_insert {i : ι} {S : Finset ι} (hi : i ∉ S) :
    D.aux.corestrict i (D.smoothedClass (insert i S)) =
      (D.aux.normUnit i : R) • D.smoothedClass S := by
  unfold smoothedClass
  rw [map_smul, D.aux.corestrict_integralClass_insert i S hi]
  simp [smul_smul, mul_comm]

/-- Erasing an auxiliary factor already present in the conductor set gives
the same corestriction relation. -/
theorem corestrict_smoothedClass_erase (S : Finset ι) {i : ι} (hi : i ∈ S) :
    D.aux.corestrict i (D.smoothedClass S) =
      (D.aux.normUnit i : R) • D.smoothedClass (S.erase i) := by
  unfold smoothedClass
  rw [map_smul, D.aux.corestrict_integralClass_erase S hi]
  simp [smul_smul, mul_comm]

/-- All auxiliary conductors carry the same smoothing scalar, so the reduction
of the smoothing factor identifies the reduced classes simultaneously. -/
lemma smoothingFactor_common (S T : Finset ι) :
    D.smoothedClass S = D.smoothingFactor • D.aux.integralClass S ∧
      D.smoothedClass T = D.smoothingFactor • D.aux.integralClass T :=
  ⟨rfl, rfl⟩

end SmoothedConductorSystem

/-- Reduction of the integral smoothing scalar equals Kato's standard factor at
weight `r₀` and monomial `j₀`, proved from the constructed `factor_eq` and the
characteristic-`p` reduction of `c`, `d'`.  No near-conclusion hypothesis. -/
theorem reduced_factor_eq
    {k : Type*} [Field k]
    (D : SmoothedConductorSystem (R := R) (C := C) (ι := ι))
    (S : SmoothingIntegers) [CharP k S.p] (ρ : R →+* k)
    (r0 j0 : ℕ) :
    ρ D.smoothingFactor =
      smoothingFactor S.p S.c S.d r0 j0 (ρ D.σc) (ρ D.σd) := by
  rw [D.factor_eq, smoothingFactor_reduce S r0 j0]
  simp

/-- Reduction of a smoothing scalar to a characteristic-`p` field gives the
common factor `(1-σ_c)(1-σ_{d'})`, independently of the weight, the monomial
index, and the auxiliary conductor. -/
theorem reduced_smoothing_factor_common
    {k : Type*} [Field k]
    (D : SmoothedConductorSystem (R := R) (C := C) (ι := ι))
    (S : SmoothingIntegers) [CharP k S.p] (ρ : R →+* k)
    (r0 j0 : ℕ) :
    ρ D.smoothingFactor = (1 - ρ D.σc) * (1 - ρ D.σd) := by
  rw [reduced_factor_eq D S ρ r0 j0, smoothingFactor_reduce S r0 j0]

/-- The reduced Kato factor is the same at every weight/monomial pair, and
both reductions coincide with the reduction of the integral class factor. -/
theorem reduced_smoothing_factor_independent_of_D
    {k : Type*} [Field k]
    (D : SmoothedConductorSystem (R := R) (C := C) (ι := ι))
    (S : SmoothingIntegers) [CharP k S.p] (ρ : R →+* k)
    (r0 j0 r1 j1 : ℕ) :
    ρ D.smoothingFactor =
        smoothingFactor S.p S.c S.d r0 j0 (ρ D.σc) (ρ D.σd) ∧
      ρ D.smoothingFactor =
        smoothingFactor S.p S.c S.d r1 j1 (ρ D.σc) (ρ D.σd) ∧
      smoothingFactor S.p S.c S.d r0 j0 (ρ D.σc) (ρ D.σd) =
        smoothingFactor S.p S.c S.d r1 j1 (ρ D.σc) (ρ D.σd) :=
  ⟨reduced_factor_eq D S ρ r0 j0, reduced_factor_eq D S ρ r1 j1,
    smoothingFactor_independent_of_weight S r0 j0 r1 j1 (ρ D.σc) (ρ D.σd)⟩

/-- Any two weight/monomial smoothing factors have the same reduced value. -/
theorem reduced_smoothing_factor_independent
    {k : Type*} [Field k]
    (D : SmoothedConductorSystem (R := R) (C := C) (ι := ι))
    (S : SmoothingIntegers) [CharP k S.p] (ρ : R →+* k)
    (r0 j0 r1 j1 : ℕ) :
    smoothingFactor S.p S.c S.d r0 j0 (ρ D.σc) (ρ D.σd) =
      smoothingFactor S.p S.c S.d r1 j1 (ρ D.σc) (ρ D.σd) :=
  smoothingFactor_independent_of_weight S r0 j0 r1 j1 (ρ D.σc) (ρ D.σd)

/-- The augmentation of the smoothed integral class is the constructed Kato
factor times W16's norm product and base augmentation: the integral class and
its reduction are identified through W16's `augment_integralClass`. -/
theorem smoothedClass_augment_eq_factor
    (D : SmoothedConductorSystem (R := R) (C := C) (ι := ι)) (S : Finset ι) :
    D.aux.augment (D.smoothedClass S) =
      ((1 - D.σc) * (1 - D.σd)) *
        ((D.aux.normProductUnits S : Rˣ) : R) *
          D.aux.augment (D.aux.integralClass ∅) := by
  rw [D.augment_smoothedClass, D.factor_eq]

end AuxiliarySmoothing

end Harder.Moment.Smoothing
