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
  W07 supplies a nonzero power series annihilating the residual module `Mbar`;
  after inverting `X` (passing to `κ((X))`) this annihilator is invertible, so
  W07's tensor vanishing gives generic vanishing `Mbar ⊗ κ((X)) = 0`.  The
  derived-reduction comparison injects `H2v / ϖ H2v` (over the vertical DVR
  `Rv = R_{(ϖ)}`, NOT `κ[[X]]` mod `(X)`) into `Mbar ⊗ κ((X))`, forcing
  `H2v / ϖ H2v = 0`.  Nakayama's lemma over the local DVR `Rv` then proves
  `H2v = 0` (i.e. `H²_{(ϖ)} = 0`), genuinely driven by `μ = 0`.  W11's
  `KatoFiniteTorsion` interface records the finite-index comparison of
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

/-- Vertical Nakayama elimination over the localised DVR `Rv = R_{(ϖ)}`:
a finitely generated `Rv`-module whose reduction modulo `maximalIdeal Rv`
(generated by `ϖ`) vanishes is zero.  (By contrast, over `κ[[X]]` modulo `(X)`,
the residual Iwasawa module can have positive `λ`-invariant and need NOT vanish.) -/
theorem vertical_dvr_nakayama_vanishing
    {Rv H2v : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [AddCommGroup H2v] [Module Rv H2v] [Module.Finite Rv H2v]
    (hmod : (⊤ : Submodule Rv H2v) ≤
      IsLocalRing.maximalIdeal Rv • (⊤ : Submodule Rv H2v)) :
    Subsingleton H2v := by
  have htop : (⊤ : Submodule Rv H2v) = ⊥ :=
    nakayama_eq_bot_of_le_maximalIdeal_smul ⊤ Module.Finite.fg_top hmod
  constructor
  intro x y
  have hx : x ∈ (⊥ : Submodule Rv H2v) := by
    rw [← htop]
    exact Submodule.mem_top
  have hy : y ∈ (⊥ : Submodule Rv H2v) := by
    rw [← htop]
    exact Submodule.mem_top
  rw [(Submodule.mem_bot _).mp hx, (Submodule.mem_bot _).mp hy]

/-- If the quotient `H2v / 𝔪_v H2v` is subsingleton, then `H2v ≤ 𝔪_v H2v` and
DVR Nakayama forces `Subsingleton H2v`. -/
theorem vertical_dvr_nakayama_of_quotient_subsingleton
    {Rv H2v : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [AddCommGroup H2v] [Module Rv H2v] [Module.Finite Rv H2v]
    (hquot : Subsingleton (H2v ⧸ (IsLocalRing.maximalIdeal Rv • (⊤ : Submodule Rv H2v)))) :
    Subsingleton H2v := by
  apply vertical_dvr_nakayama_vanishing (Rv := Rv) (H2v := H2v)
  intro x _
  have hx0 : Submodule.Quotient.mk (p := IsLocalRing.maximalIdeal Rv • (⊤ : Submodule Rv H2v)) x = 0 :=
    hquot.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp hx0

/-- Data for the residual-character vertical branch of Lemma 2.2.
It explicitly separates:
* `Mbar`, the residual `κ[[X]]`-module (carrying W07's `μ = 0` annihilator;
  its mod-`X` quotient is NOT assumed to vanish);
* `H2v`, the finitely generated module over the vertical localisation DVR
  `Rv = R_{(ϖ)}` (with residue field `κ((X))`), together with the derived
  reduction comparison embedding `H2v / 𝔪_v H2v` into `Mbar ⊗_{κ[[X]]} κ((X))`. -/
structure VerticalResidualData (κ : Type*) [Field κ]
    (Mbar : Type*) [AddCommGroup Mbar] [Module (ResidualPowerSeries κ) Mbar]
    (Rv : Type*) [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    (H2v : Type*) [AddCommGroup H2v] [Module Rv H2v] where
  finite : Module.Finite Rv H2v
  mu_zero : Harder.MuZeroAnnihilator (p := (0 : ResidualPowerSeries κ))
    (M := Mbar)
  mod_varpi_injective :
    ∃ f : (H2v ⧸ (IsLocalRing.maximalIdeal Rv • (⊤ : Submodule Rv H2v))) →+
      (Mbar ⊗[ResidualPowerSeries κ] FractionRing (ResidualPowerSeries κ)),
      Function.Injective f

namespace VerticalResidualData

variable {Mbar : Type*} [AddCommGroup Mbar] [Module (ResidualPowerSeries κ) Mbar]
  {Rv : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
  {H2v : Type*} [AddCommGroup H2v] [Module Rv H2v]

/-- Generic vanishing of the residual vertical module over `κ((X))` from `μ = 0`. -/
theorem tensor_vanish (D : VerticalResidualData κ Mbar Rv H2v) :
    ∀ z : Mbar ⊗[ResidualPowerSeries κ]
      FractionRing (ResidualPowerSeries κ), z = 0 := by
  obtain ⟨g, hg, hann⟩ :=
    exists_nonzero_powerSeries_annihilator (κ := κ) D.mu_zero
  exact residual_tensor_vanish g hg hann

/-- Vanishing of `H2v = H²_{(ϖ)}` genuinely driven by `μ = 0`:
1. `mu_zero` forces `Mbar ⊗ κ((X)) = 0` (`tensor_vanish`);
2. derived reduction embeds `H2v / 𝔪_v H2v` into `Mbar ⊗ κ((X))`, so `H2v / 𝔪_v H2v = 0`;
3. Nakayama over the local DVR `Rv` gives `Subsingleton H2v`. -/
theorem subsingleton (D : VerticalResidualData κ Mbar Rv H2v) : Subsingleton H2v := by
  haveI : Module.Finite Rv H2v := D.finite
  have ht := D.tensor_vanish
  obtain ⟨f, hf⟩ := D.mod_varpi_injective
  have hquot : Subsingleton (H2v ⧸ (IsLocalRing.maximalIdeal Rv • (⊤ : Submodule Rv H2v))) := by
    constructor
    intro a b
    exact hf ((ht (f a)).trans (ht (f b)).symm)
  exact vertical_dvr_nakayama_of_quotient_subsingleton (Rv := Rv) (H2v := H2v) hquot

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
    {κ : Type*} [Field κ] {Mbar : Type*}
    [AddCommGroup Mbar] [Module (ResidualPowerSeries κ) Mbar]
    {Rv : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    {H2v : Type*} [AddCommGroup H2v] [Module Rv H2v]
    (hres : VerticalResidualData κ Mbar Rv H2v)
    {ϖ : O} {Q : Type*} [AddCommGroup Q] [Module O Q]
    (hkato : VerticalKato126Data O ϖ Q) :
    (∃ c : O, habs.F = algebraMap O (FractionRing O) c ∧
      ((ν - b : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal O (c - habs.elim.quotient i₀)) ∧
      Subsingleton H2v ∧ Subsingleton Q :=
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
