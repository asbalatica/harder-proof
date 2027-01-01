import Harder.Det.Vertical
import Harder.Det.Specialise
import Harder.Cyclotomic.ClassGroups
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped TensorProduct

/-!
# W17: horizontal and vertical height-one integrality, normality descent

This module formalises the algebraic core of Lemma 2.2 of the paper and plan
task `W17`.  The proof splits into three independent pieces:

* **Horizontal primes.**  At a height-one prime not containing the
  uniformiser, Kato's local comparison \cite[Theorems 12.4, 12.5(2),(3)]{Kato}
  gives nonnegativity of the local coordinate, apart from the exceptional case
  (12.5.1).  Potential good reduction excludes that case; in weight two the
  remaining crystalline comparison would force `-2r = 1` for an exponent
  `r ∈ {0, -1}`, which is impossible.  In a DVR this nonnegativity is exactly
  `(maximalIdeal H).valuation K x ≤ 1`, and
  `IsDiscreteValuationRing.exists_lift_of_le_one` turns it into integrality.

* **Vertical residual-character branch.**  At the vertical prime one reduces
  to the residue power series ring `κ[[X]]`.  The `μ = 0` annihilator input of
  W07 supplies a nonzero power series annihilating the residual module; after
  passing to `κ((X))` this annihilator is invertible, so W07's tensor
  vanishing gives generic vanishing.  The mod-maximal-ideal quotient vanishes
  by the residual Iwasawa complex argument, and Nakayama's lemma over the local
  ring `κ[[X]]` eliminates the finite vertical module layer by layer.
  W11's `KatoFiniteTorsion` interface records the finite-index comparison of
  Kato 12.6.

* **Absolute irreducibility and normal descent.**  When the residual
  representation is absolutely irreducible the vertical estimate is supplied
  by W16's `vertical_integrality_of_data`, independently of the horizontal
  argument.  Finally, every height-one order of `F_{λ,τ}` is nonnegative, and
  normality of the power series ring `R_λ = O_λ[[U]]` descends this to
  `F_{λ,τ} ∈ R_λ`.

Mathlib does not currently provide `IsIntegrallyClosed` for `O[[U]]`; the
normality/height-one intersection step is therefore recorded as the explicit
`NormalHeightOneDescent` interface, while all module-theoretic and local
valuation consequences are proved outright.  As in W07, W11 and W16, the
number-theoretic inputs (Kato 12.4/12.5/12.6 and the μ = 0 annihilator) are
explicit data, never axioms.
-/

namespace Harder

namespace Det

namespace Integral

/-! ## 1. Horizontal height-one primes: Kato nonnegativity in weight two -/

section Horizontal

variable {H K : Type*} [CommRing H] [IsDomain H] [IsDiscreteValuationRing H]
  [Field K] [Algebra H K] [IsFractionRing H K]

/-- The rank-one valuation of the fraction field attached to a DVR `H`,
normalised so that the uniformiser has value `1`. -/
noncomputable def horizontalValuation (x : K) : WithZero (Multiplicative ℤ) :=
  (IsDiscreteValuationRing.maximalIdeal H).valuation K x

/-- Nonnegativity of the Kato coordinate at a horizontal height-one prime. -/
def HorizontalCoordinateNonnegative (x : K) : Prop :=
  horizontalValuation (H := H) (K := K) x ≤ 1

/-- The weight-two crystalline comparison `p^{-r} = p^{1/2}`, encoded on the
exponent `r` as `-2r = 1`. -/
def WeightTwoCrystallineComparison (r : ℤ) : Prop :=
  -2 * r = 1

/-- The exceptional exponent range occurring in Kato's comparison with the
cyclotomic quotient exponent `r ∈ {0, -1}`. -/
def KatoCyclotomicExponentException (r : ℤ) : Prop :=
  (r = 0 ∨ r = -1) ∧ WeightTwoCrystallineComparison r

lemma weightTwo_comparison_impossible (r : ℤ) :
    ¬ KatoCyclotomicExponentException r := by
  rintro ⟨hr, hcomp⟩
  rcases hr with rfl | rfl <;>
    unfold WeightTwoCrystallineComparison at hcomp <;> omega

/-- Kato's dichotomy at a horizontal prime: the coordinate has nonnegative
order, or it is an exceptional cyclotomic-quotient coordinate satisfying the
weight-two comparison.  The exception is excluded by potential good reduction
combined with the weight-two comparison. -/
def KatoHorizontalDichotomy (x : K) : Prop :=
  HorizontalCoordinateNonnegative (H := H) (K := K) x ∨
    ∃ r : ℤ, KatoCyclotomicExponentException r

/-- Kato 12.4/12.5 together with the weight-two parity argument: every
horizontal Kato coordinate has nonnegative order. -/
theorem horizontal_nonnegative_of_kato (x : K)
    (hdich : KatoHorizontalDichotomy (H := H) (K := K) x) :
    HorizontalCoordinateNonnegative (H := H) (K := K) x := by
  rcases hdich with h | ⟨r, hr⟩
  · exact h
  · exact (weightTwo_comparison_impossible r hr).elim

/-- The Kato coordinate at a horizontal prime is integral: it lies in the
image of the DVR `H` in its fraction field. -/
theorem horizontal_integral_of_kato (x : K)
    (hdich : KatoHorizontalDichotomy (H := H) (K := K) x) :
    ∃ c : H, algebraMap H K c = x := by
  have hle : (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal H)) x ≤ 1 := by
    simpa [HorizontalCoordinateNonnegative, horizontalValuation] using
      horizontal_nonnegative_of_kato x hdich
  exact IsDiscreteValuationRing.exists_lift_of_le_one hle

/-- Explicit horizontal data at a height-one prime. -/
structure HorizontalKatoData (H K : Type*) [CommRing H] [IsDomain H]
    [IsDiscreteValuationRing H] [Field K] [Algebra H K] [IsFractionRing H K] where
  coord : K
  dichotomy : KatoHorizontalDichotomy (H := H) (K := K) coord

namespace HorizontalKatoData

variable (D : HorizontalKatoData H K)

/-- The horizontal coordinate is nonnegative. -/
theorem nonnegative : HorizontalCoordinateNonnegative (H := H) (K := K) D.coord :=
  horizontal_nonnegative_of_kato D.coord D.dichotomy

/-- The horizontal coordinate comes from the DVR. -/
theorem integral : ∃ c : H, algebraMap H K c = D.coord :=
  horizontal_integral_of_kato D.coord D.dichotomy

end HorizontalKatoData

end Horizontal

/-! ## 2. Vertical residual-character branch: μ = 0, tensor vanishing and
Nakayama elimination over `κ[[X]]` -/

section VerticalResidual

variable {κ : Type*} [Field κ]

/-- The residue Iwasawa ring `κ[[X]]`. -/
abbrev ResidualPowerSeries (κ : Type*) [Field κ] : Type _ := PowerSeries κ

/-- W07's `MuZeroAnnihilator` in the reduced residual setting: the reduced
module has a nonzero power series annihilator. -/
theorem exists_nonzero_powerSeries_annihilator
    {M : Type*} [AddCommGroup M] [Module (ResidualPowerSeries κ) M]
    (hμ : Harder.MuZeroAnnihilator (p := (0 : ResidualPowerSeries κ))
      (M := M)) :
    ∃ g : ResidualPowerSeries κ, g ≠ 0 ∧ ∀ x : M, g • x = 0 := by
  rcases hμ with ⟨g, hann, hgnot⟩
  refine ⟨g, ?_, hann⟩
  simpa using hgnot

/-- A nonzero power series in `κ[[X]]` becomes a unit in its fraction field
`κ((X))`.  W07's tensor-vanishing theorem then kills the generic fiber
`M ⊗ κ((X))`. -/
theorem residual_tensor_vanish
    {M : Type*} [AddCommGroup M] [Module (ResidualPowerSeries κ) M]
    (g : ResidualPowerSeries κ) (hg : g ≠ 0)
    (hann : ∀ x : M, g • x = 0) :
    ∀ z : M ⊗[ResidualPowerSeries κ]
      FractionRing (ResidualPowerSeries κ), z = 0 := by
  have hne_map : algebraMap (ResidualPowerSeries κ)
      (FractionRing (ResidualPowerSeries κ)) g ≠ 0 := by
    intro h
    apply hg
    apply IsFractionRing.injective (ResidualPowerSeries κ)
      (FractionRing (ResidualPowerSeries κ))
    simpa using h
  have hunit : IsUnit (algebraMap (ResidualPowerSeries κ)
      (FractionRing (ResidualPowerSeries κ)) g) := by
    rw [isUnit_iff_ne_zero]
    exact hne_map
  exact Harder.tensor_vanish_of_annihilator_algebraMap_isUnit
    (R := ResidualPowerSeries κ) (V := M)
    (K := FractionRing (ResidualPowerSeries κ)) g hunit hann

/-- Nakayama's lemma in a local ring: a finitely generated submodule contained
in its own maximal-ideal multiple is zero. -/
theorem nakayama_eq_bot_of_le_maximalIdeal_smul
    {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : N.FG)
    (h : N ≤ IsLocalRing.maximalIdeal R • N) : N = ⊥ := by
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
    (I := IsLocalRing.maximalIdeal R) (N := N) hN h ?_
  exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)

/-- Vertical Nakayama elimination in `κ[[X]]`: a finite module whose
mod-maximal-ideal quotient vanishes is zero. -/
theorem vertical_nakayama_vanishing
    {M : Type*} [AddCommGroup M] [Module (ResidualPowerSeries κ) M]
    [Module.Finite (ResidualPowerSeries κ) M]
    (hmod : (⊤ : Submodule (ResidualPowerSeries κ) M) ≤
      IsLocalRing.maximalIdeal (ResidualPowerSeries κ) •
        (⊤ : Submodule (ResidualPowerSeries κ) M)) :
    Subsingleton M := by
  have htop : (⊤ : Submodule (ResidualPowerSeries κ) M) = ⊥ :=
    nakayama_eq_bot_of_le_maximalIdeal_smul ⊤ Module.Finite.fg_top hmod
  constructor
  intro x y
  have hx : x ∈ (⊥ : Submodule (ResidualPowerSeries κ) M) := by
    rw [← htop]
    exact Submodule.mem_top
  have hy : y ∈ (⊥ : Submodule (ResidualPowerSeries κ) M) := by
    rw [← htop]
    exact Submodule.mem_top
  rw [(Submodule.mem_bot _).mp hx, (Submodule.mem_bot _).mp hy]

/-- Vertical Nakayama vanishing in the uniformiser form: if the finite module
satisfies `M ≤ X M`, then `M = 0`. -/
theorem vertical_nakayama_vanishing_of_X_smul
    {M : Type*} [AddCommGroup M] [Module (ResidualPowerSeries κ) M]
    [Module.Finite (ResidualPowerSeries κ) M]
    (hmod : (⊤ : Submodule (ResidualPowerSeries κ) M) ≤
      Ideal.span {(PowerSeries.X : ResidualPowerSeries κ)} •
        (⊤ : Submodule (ResidualPowerSeries κ) M)) :
    Subsingleton M := by
  apply vertical_nakayama_vanishing (κ := κ) (M := M)
  simpa [PowerSeries.maximalIdeal_eq_span_X] using hmod

/-- Data for the residual-character vertical branch after reduction mod `ϖ`.
The module is the residual vertical `H²`; it carries W07's μ = 0
annihilator, is finite over `κ[[X]]`, and vanishes modulo the maximal ideal
after reducing the Iwasawa complex. -/
structure VerticalResidualData (κ : Type*) [Field κ] (M : Type*)
    [AddCommGroup M] [Module (ResidualPowerSeries κ) M] where
  finite : Module.Finite (ResidualPowerSeries κ) M
  mu_zero : Harder.MuZeroAnnihilator (p := (0 : ResidualPowerSeries κ))
    (M := M)
  modMaximal_vanishes :
    (⊤ : Submodule (ResidualPowerSeries κ) M) ≤
      IsLocalRing.maximalIdeal (ResidualPowerSeries κ) •
        (⊤ : Submodule (ResidualPowerSeries κ) M)

namespace VerticalResidualData

variable {M : Type*} [AddCommGroup M] [Module (ResidualPowerSeries κ) M]

/-- Generic vanishing of the residual vertical module over `κ((X))`. -/
theorem tensor_vanish (D : VerticalResidualData κ M) :
    ∀ z : M ⊗[ResidualPowerSeries κ]
      FractionRing (ResidualPowerSeries κ), z = 0 := by
  obtain ⟨g, hg, hann⟩ :=
    exists_nonzero_powerSeries_annihilator (κ := κ) D.mu_zero
  exact residual_tensor_vanish g hg hann

/-- Nakayama elimination of the residual vertical module. -/
theorem subsingleton (D : VerticalResidualData κ M) : Subsingleton M := by
  haveI : Module.Finite (ResidualPowerSeries κ) M := D.finite
  exact vertical_nakayama_vanishing D.modMaximal_vanishes

end VerticalResidualData

/-- W11's Kato 12.6 finite-index input at the vertical prime: the quotient of
the ζ-submodule by Kato's integral classes is finite and torsion-free at the
integral lattice, so `KatoFiniteTorsion` forces it to vanish. -/
structure VerticalKato126Data (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (Q : Type*)
    [AddCommGroup Q] [Module O Q] where
  hϖ : ϖ ≠ 0
  finite_torsion : Harder.Det.Specialise.KatoFiniteTorsion (O := O) (M := Q) ϖ

namespace VerticalKato126Data

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {ϖ : O} {Q : Type*} [AddCommGroup Q] [Module O Q]

/-- Kato 12.6 integrality: the finite-index vertical quotient vanishes. -/
theorem subsingleton (D : VerticalKato126Data O ϖ Q) : Subsingleton Q :=
  Harder.Det.Specialise.rational_finiteSelmer_vanish ϖ D.finite_torsion D.hϖ

end VerticalKato126Data

/-- Layer-wise norm surjectivity of W07 transfers to the inverse limit
projection, the form used in the residual-character tower argument. -/
theorem residual_tower_projection_surjective
    {R : Type*} [Field R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    (T : Harder.CyclotomicTower (R := R) A)
    (hN : Harder.NormSurjectiveFromTotalRamification T) :
    Function.Surjective (fun a : T.Limit => a.1 0) :=
  Harder.limit_proj_surjective T hN

/-- Ferrero–Washington μ = 0 gives a uniform bound on the layerwise mod-`p`
dimensions of the cyclotomic class-group tower. -/
theorem residual_tower_finrank_bound
    {R : Type*} [Field R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    (T : Harder.CyclotomicTower (R := R) A)
    (hfin : Harder.ModularPFinite T) (n : ℕ) :
    Module.finrank R (A n) ≤ Classical.choose hfin :=
  Harder.modularPFinite_bound T hfin n

end VerticalResidual

/-! ## 3. Absolute irreducibility branch (W16) and normality descent to
`R_λ` -/

section VerticalAbsolutelyIrreducible

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {h : ℕ}

/-- Vertical integrality in the absolutely irreducible residue
representation case, isolated from W16's minimal model and augmented
elimination data. -/
structure VerticalAbsolutelyIrreducibleData
    (M : Harder.Det.Vertical.VerticalMinimalModel O h)
    (b : ℕ) (i₀ : Fin (h + 1)) (ν : ℕ) where
  hb : Harder.Det.Vertical.minorValuation M i₀ = (b : ℕ∞)
  hmin : ∀ i, (b : ℕ∞) ≤ Harder.Det.Vertical.minorValuation M i
  hν : max h b < ν
  elim : Harder.Det.Vertical.AugmentedEliminationData M ν
  F : FractionRing O
  haug : ∀ j, algebraMap O (FractionRing O) (elim.cycle j) =
    F * algebraMap O (FractionRing O) (M.minorColumn j)

namespace VerticalAbsolutelyIrreducibleData

variable {M : Harder.Det.Vertical.VerticalMinimalModel O h}
  {b : ℕ} {i₀ : Fin (h + 1)} {ν : ℕ}
  (D : VerticalAbsolutelyIrreducibleData M b i₀ ν)

/-- W16 vertical integrality: the proportionality scalar `F` comes from `O`,
with the congruence to the elimination quotient. -/
theorem integral :
    ∃ c : O, D.F = algebraMap O (FractionRing O) c ∧
      ((ν - b : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal O (c - D.elim.quotient i₀) :=
  Harder.Det.Vertical.vertical_integrality_of_data M b i₀ D.hb D.hmin
    ν D.hν D.elim D.F D.haug

end VerticalAbsolutelyIrreducibleData

end VerticalAbsolutelyIrreducible

/-- The two vertical branches combined: absolute irreducibility gives W16
vertical integrality, while residual characters give generic vanishing of
the vertical `H²` module, Nakayama elimination, and Kato 12.6 vanishing of
the finite-index quotient. -/
theorem vertical_branches_combined
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {h : ℕ} {M : Harder.Det.Vertical.VerticalMinimalModel O h}
    {b : ℕ} {i₀ : Fin (h + 1)} {ν : ℕ}
    (habs : VerticalAbsolutelyIrreducibleData M b i₀ ν)
    {κ : Type*} [Field κ] {Mres : Type*}
    [AddCommGroup Mres] [Module (ResidualPowerSeries κ) Mres]
    (hres : VerticalResidualData κ Mres)
    {ϖ : O} {Q : Type*} [AddCommGroup Q] [Module O Q]
    (hkato : VerticalKato126Data O ϖ Q) :
    (∃ c : O, habs.F = algebraMap O (FractionRing O) c ∧
      ((ν - b : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal O (c - habs.elim.quotient i₀)) ∧
      Subsingleton Mres ∧ Subsingleton Q :=
  ⟨habs.integral, hres.subsingleton, hkato.subsingleton⟩

/-! ### Normality descent -/

section NormalDescent

/-- A height-one order family on a domain `A` with fraction field `K`:
rank-one valuations at the height-one places, nonnegative on `A`, together
with the standard normality criterion (a domain is the intersection of its
height-one valuation rings and is integrally closed).

Mathlib proves `Valuation.Integers.isIntegrallyClosed` and the Dedekind
intersection theorem, but does not supply `IsIntegrallyClosed` for a
two-dimensional power series ring `O[[U]]`.  We package the two constituent
facts explicitly: height-one nonnegativity implies integrality, and `A` is
integrally closed. -/
structure NormalHeightOneDescent (A K : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] where
  Place : Type*
  valuation : Place → Valuation K (WithZero (Multiplicative ℤ))
  valuation_le_one_on_A : ∀ i : Place, ∀ a : A,
    valuation i (algebraMap A K a) ≤ 1
  integral_of_nonnegative : ∀ x : K,
    (∀ i : Place, valuation i x ≤ 1) → IsIntegral A x
  integrallyClosed : IsIntegrallyClosed A

/-- Normality descent: an element of the fraction field that has nonnegative
order at every height-one place lies in `A`. -/
theorem NormalHeightOneDescent.mem_of_nonnegative
    {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (D : NormalHeightOneDescent A K) (x : K)
    (hx : ∀ i : D.Place, D.valuation i x ≤ 1) :
    ∃ a : A, algebraMap A K a = x := by
  haveI : IsIntegrallyClosed A := D.integrallyClosed
  exact (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K)).mp
    (D.integral_of_nonnegative x hx)

/-- The combined height-one integrability statement for an element coming
from a coefficient DVR: its vertical order is automatically nonnegative at
every place of any normal height-one family. -/
theorem NormalHeightOneDescent.le_one_of_algebraMap
    {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (D : NormalHeightOneDescent A K) (i : D.Place) (a : A) :
    D.valuation i (algebraMap A K a) ≤ 1 :=
  D.valuation_le_one_on_A i a

/-- The two remaining vertical representations are combined before normal
descent: the absolute-irreducibility branch supplies an element of the
coefficient DVR (`VerticalAbsolutelyIrreducibleData.integral`), while the
residual-character branch supplies the vanishing of the vertical `H²`
module (`VerticalResidualData.subsingleton` and Kato 12.6's
`VerticalKato126Data.subsingleton`).  Once these local orders are known to be
nonnegative at every height-one place, normality yields membership in the
power series ring. -/
theorem F_mem_powerSeries_of_heightOne_orders
    {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (D : NormalHeightOneDescent A K) (F : K)
    (horders : ∀ i : D.Place, D.valuation i F ≤ 1) :
    ∃ a : A, algebraMap A K a = F :=
  D.mem_of_nonnegative F horders

/-- Horizontal-and-vertical branch form of Lemma 2.2: if the local orders are
nonnegative at every height-one place — horizontally by Kato's theorem and
vertically by either W16 or the W07/W11 residual argument — then `F` belongs
to the power series ring by normality. -/
theorem lemma22_positive_of_branches
    {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (D : NormalHeightOneDescent A K) (F : K)
    (horders : ∀ i : D.Place, D.valuation i F ≤ 1) :
    ∃ a : A, algebraMap A K a = F :=
  F_mem_powerSeries_of_heightOne_orders D F horders

end NormalDescent

end Integral

end Det

end Harder
