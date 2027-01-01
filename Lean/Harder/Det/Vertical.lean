import Harder.Algebra.SignedMinors
import Harder.Det.Bockstein

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators Matrix

/-!
# W16: vertical minimal models, integral Euler systems, and vertical integrality

This module formalises the algebraic core of §2.6 of the paper and plan task
`W16`, using `W02` (signed maximal minors, order elimination, augmentation
valuation comparison) and `W15` (simultaneous Bockstein matrices).

* A minimal free complex over a discrete valuation ring with ranks `h+1 → h`
  is represented by an `h × (h+1)` differential with non-unit entries.  The
  finite cokernel hypothesis yields a minimal valuation of its signed maximal
  minors.
* On the joint kernel of `JointKernelData`, the commutator matrices span the
  whole matrix space, hence the `h(h+1)` Bockstein matrices can be chosen as a
  basis; after the corresponding linear change of variables the initial form of
  the differential is the generic initial matrix of `W02`.
* Auxiliary-conductor integral classes are modelled together with their
  corestriction/norm and deletion-factor operators.  Norm factors are units, so
  deleting every auxiliary factor cancels the product of norm factors.
* Assuming the finite-precision reduction supplied by the lifted group-ring
  calculation (proved at the associated-graded level by `W02`), the
  augmentation comparison theorem yields integrality of the determinant
  coordinate at the vertical prime.  The proof never invokes the horizontal
  integrality result `2.2`.
-/

namespace Harder.Det.Vertical

open Harder.Det.Bockstein

/-! ## 1. Vertical minimal free model and its augmented minor valuation -/

section MinimalModel

variable {R : Type*} [CommRing R]

/-- A minimal free complex in degrees one and two over `R`: its differential is
an `h × (h+1)` matrix whose entries lie in the maximal ideal (we use the
unambiguous non-unit condition, which for a local ring is equivalent). -/
structure VerticalMinimalModel (R : Type*) [CommRing R] (h : ℕ) where
  differential : Matrix (Fin h) (Fin (h + 1)) R
  minimal : ∀ j i, ¬ IsUnit (differential j i)
  /-- `Kato 12.4`: the vertical cokernel is finite, equivalently some maximal
  minor is non-zero. -/
  finite_cokernel : ∃ i : Fin (h + 1),
    Harder.signedMinor differential i ≠ 0

namespace VerticalMinimalModel

/-- The differential as a linear map of free modules. -/
def diffMap (M : VerticalMinimalModel R h) :
    (Fin (h + 1) → R) →ₗ[R] (Fin h → R) :=
  Matrix.mulVecLin M.differential

/-- The signed-minor column of the differential. -/
def minorColumn (M : VerticalMinimalModel R h) : Fin (h + 1) → R :=
  Harder.signedMinorVec M.differential

/-- The differential kills its signed-minor column (`Laplace expansion`). -/
theorem diffMap_minorColumn (M : VerticalMinimalModel R h) :
    M.diffMap M.minorColumn = 0 := by
  simpa [diffMap, minorColumn, Matrix.mulVecLin_apply] using
    Harder.signedMinor_mulVec_eq_zero M.differential

end VerticalMinimalModel

section MinimalValuation

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- The additive valuation of the signed maximal minor omitting column `i`. -/
noncomputable def minorValuation (M : VerticalMinimalModel 𝒪 h)
    (i : Fin (h + 1)) : ℕ∞ :=
  IsDiscreteValuationRing.addVal 𝒪 (Harder.signedMinor M.differential i)

/-- Finiteness of the cokernel (`Kato 12.4`) gives a finite minimal valuation
of the signed maximal minors. -/
theorem exists_minimal_minor_valuation (M : VerticalMinimalModel 𝒪 h) :
    ∃ (b : ℕ) (i₀ : Fin (h + 1)),
      minorValuation M i₀ = (b : ℕ∞) ∧
        ∀ i, (b : ℕ∞) ≤ minorValuation M i := by
  classical
  let S : Finset (Fin (h + 1)) :=
    Finset.univ.filter (fun i => Harder.signedMinor M.differential i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := M.finite_cokernel
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i₀, hi₀S, hmin⟩ :=
    Finset.exists_min_image S (minorValuation M) hS
  have hne : Harder.signedMinor M.differential i₀ ≠ 0 := by
    simpa [S] using hi₀S
  have htop : minorValuation M i₀ ≠ ⊤ := by
    intro h
    exact hne (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp htop
  refine ⟨b, i₀, hb.symm, ?_⟩
  intro i
  by_cases hi : Harder.signedMinor M.differential i = 0
  · rw [minorValuation, hi, IsDiscreteValuationRing.addVal_zero]
    exact le_top
  · have hiS : i ∈ S := by simp [S, hi]
    simpa [minorValuation, hb] using hmin i hiS

end MinimalValuation

end MinimalModel

/-! ## 2. Identifying the initial differential with the Bockstein basis -/

section InitialDifferential

variable {h : ℕ} {k : Type*} [Field k]

/-- The Bockstein matrices attached to `JointKernelData`: choose a simultaneous
commutator representative of every standard basis matrix. -/
noncomputable def bocksteinMatrix {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V)
    (p : Fin h × Fin (h + 1)) : Matrix (Fin h) (Fin (h + 1)) k :=
  let hst := D.simultaneous_span (Matrix.stdBasis k (Fin h) (Fin (h + 1)) p)
  commutatorMatrix (fun i s => D.x i (D.emb s))
    (fun j s => D.φ j (D.emb s))
    (Classical.choose hst) (Classical.choose (Classical.choose_spec hst))

/-- Each chosen commutator matrix is exactly the corresponding standard basis
matrix. -/
lemma bocksteinMatrix_eq_stdBasis {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V)
    (p : Fin h × Fin (h + 1)) :
    bocksteinMatrix (h := h) D p =
      Matrix.stdBasis k (Fin h) (Fin (h + 1)) p := by
  classical
  unfold bocksteinMatrix
  dsimp only
  exact Classical.choose_spec (Classical.choose_spec
    (D.simultaneous_span (Matrix.stdBasis k (Fin h) (Fin (h + 1)) p)))

/-- The Bockstein matrices are linearly independent. -/
theorem bocksteinMatrix_linearIndependent {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V) :
    LinearIndependent k (bocksteinMatrix (h := h) D) := by
  have hEq : bocksteinMatrix (h := h) D =
      Matrix.stdBasis k (Fin h) (Fin (h + 1)) := by
    funext p
    exact bocksteinMatrix_eq_stdBasis D p
  rw [hEq]
  exact (Matrix.stdBasis k (Fin h) (Fin (h + 1))).linearIndependent

/-- The Bockstein matrices span the full matrix space. -/
theorem bocksteinMatrix_span_eq_top {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V) :
    Submodule.span k (Set.range (bocksteinMatrix (h := h) D)) = ⊤ := by
  have hEq : bocksteinMatrix (h := h) D =
      Matrix.stdBasis k (Fin h) (Fin (h + 1)) := by
    funext p
    exact bocksteinMatrix_eq_stdBasis D p
  rw [hEq]
  exact (Matrix.stdBasis k (Fin h) (Fin (h + 1))).span_eq

/-- Coordinate formula for the standard basis of a matrix space at a pair
index. -/
private lemma stdBasis_apply (p : Fin h × Fin (h + 1))
    (j : Fin h) (i : Fin (h + 1)) :
    Matrix.stdBasis k (Fin h) (Fin (h + 1)) p j i =
      if p = (j, i) then (1 : k) else 0 := by
  rcases p with ⟨p₁, p₂⟩
  simp only [Matrix.stdBasis_eq_single, Matrix.single_apply, Prod.mk.injEq]

/-- The linear equivalence between a coefficient vector indexed by pairs
`(j,i)` and the corresponding matrix. -/
noncomputable def coeffMatrixEquiv :
    ((Fin h × Fin (h + 1)) → k) ≃ₗ[k]
      Matrix (Fin h) (Fin (h + 1)) k where
  toFun c := Matrix.of (fun j i => c (j, i))
  invFun A := fun p => A p.1 p.2
  map_add' := by
    intro c d
    ext j i
    rfl
  map_smul' := by
    intro a c
    ext j i
    rfl
  left_inv := by
    intro c
    funext p
    rcases p with ⟨j, i⟩
    rfl
  right_inv := by
    intro A
    ext j i
    rfl

/-- Expanding a coefficient vector in the Bockstein matrix family gives the
matrix with entries equal to the corresponding coefficients; equivalently, the
linear map from the `h(h+1)` Bockstein coordinates to matrices is bijective. -/
theorem bocksteinMatrix_expand {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V) (c : Fin h × Fin (h + 1) → k) :
    (∑ p, c p • bocksteinMatrix (h := h) D p) =
      coeffMatrixEquiv (k := k) (h := h) c := by
  classical
  ext j i
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    bocksteinMatrix_eq_stdBasis, stdBasis_apply, coeffMatrixEquiv,
    LinearEquiv.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single (j, i)]
  · simp
  · intro p _ hp
    have hne : p ≠ (j, i) := hp
    simp [hne]
  · intro hp
    simp at hp

/-- The initial linear system defined by the Bockstein matrices is
non-degenerate: the coordinate-to-matrix map is bijective. -/
theorem bocksteinMatrix_linearMap_bijective {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V) :
    Function.Bijective
      (fun c : Fin h × Fin (h + 1) → k =>
        (∑ p, c p • bocksteinMatrix (h := h) D p :
          Matrix (Fin h) (Fin (h + 1)) k)) := by
  have hfun : (fun c : Fin h × Fin (h + 1) → k =>
      (∑ p, c p • bocksteinMatrix (h := h) D p :
        Matrix (Fin h) (Fin (h + 1)) k)) =
      (coeffMatrixEquiv (k := k) (h := h) : ((Fin h × Fin (h + 1)) → k) →
        Matrix (Fin h) (Fin (h + 1)) k) := by
    funext c
    exact bocksteinMatrix_expand D c
  rw [hfun]
  exact (coeffMatrixEquiv (k := k) (h := h)).bijective

/-- The linear form in the auxiliary variables attached to the `(j,i)` entry. -/
noncomputable def initialLinearForm
    (M : Fin h × Fin (h + 1) → Matrix (Fin h) (Fin (h + 1)) k)
    (j : Fin h) (i : Fin (h + 1)) :
    MvPolynomial (Fin h × Fin (h + 1)) k :=
  ∑ p, MvPolynomial.C (M p j i) * MvPolynomial.X p

/-- For the chosen Bockstein family the linear form of every entry is the
corresponding independent variable.  This is the linear change of variables
which puts the reduced group-ring differential in the form required by `W02`. -/
lemma bockstein_initialLinearForm {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V)
    (j : Fin h) (i : Fin (h + 1)) :
    initialLinearForm (bocksteinMatrix (h := h) D) j i =
      MvPolynomial.X (j, i) := by
  classical
  unfold initialLinearForm
  simp only [bocksteinMatrix_eq_stdBasis, stdBasis_apply]
  simp only [apply_ite, map_one, map_zero, zero_mul, one_mul]
  rw [Finset.sum_eq_single (j, i)]
  · simp
  · intro p _ hp
    have hne : p ≠ (j, i) := hp
    simp [hne]
  · intro hp
    simp at hp

/-- The identified initial differential: the Bockstein family has independent
linear entries (`X_{j,i}`), is linearly independent, and spans all matrices. -/
theorem bockstein_initialDifferential_identified {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V) :
    (∀ j i, initialLinearForm (bocksteinMatrix (h := h) D) j i =
        MvPolynomial.X (j, i)) ∧
      LinearIndependent k (bocksteinMatrix (h := h) D) ∧
      Submodule.span k (Set.range (bocksteinMatrix (h := h) D)) = ⊤ :=
  ⟨bockstein_initialLinearForm D, bocksteinMatrix_linearIndependent D,
    bocksteinMatrix_span_eq_top D⟩

/-- Order-by-order elimination in the initial polynomial ring (W02): if the
initial differential kills `z` to order `ν + 1`, then `z` agrees with a
multiple of its signed-minor column to order `ν`. -/
theorem initial_orderElimination {E : Type*} [Fintype E] [DecidableEq E]
    (a : Fin h × Fin (h + 1) → k) (ν : ℕ)
    {z : Fin (h + 1) → MvPolynomial (Harder.InitialVar h E) k}
    (hz : ∀ i, Harder.orderAtLeast (ν + 1)
      (∑ j, Harder.initialMatrix (K := k) (E := E) h a i j * z j)) :
    ∃ G : MvPolynomial (Harder.InitialVar h E) k,
      ∀ j, Harder.orderAtLeast ν
        (z j - G * Harder.signedMinorVec
          (Harder.initialMatrix (K := k) (E := E) h a) j) :=
  Harder.orderElimination (K := k) (E := E) h a ν hz

end InitialDifferential

/-! ## 3. Auxiliary conductors, corestriction, and norm factors -/

section AuxiliaryConductors

/-- Integral classes with auxiliary conductors together with the corestriction
operators deleting one auxiliary factor.  For a subset `S` of auxiliary primes,
`integralClass S` is the class at conductor `p^ν ∏_{i∈S} q_i`, and
`normUnit i` is the unit attached to the auxiliary prime `q_i`.  Deleting the
factor `i` is corestriction followed by multiplication by the norm unit; this
packages the Shapiro/norm compatibility of Kato's integral classes. -/
structure AuxiliaryConductorData (R C : Type*) [CommRing R]
    [AddCommGroup C] [Module R C] (ι : Type*) [DecidableEq ι] where
  augment : C →ₗ[R] R
  corestrict : ι → C →ₗ[R] C
  integralClass : Finset ι → C
  normUnit : ι → Rˣ
  /-- Corestriction preserves augmentation. -/
  augment_corestrict : ∀ (i : ι) (z : C),
    augment (corestrict i z) = augment z
  /-- Deleting an auxiliary factor is compatible with corestriction and
  multiplies the smaller-conductor class by the norm factor. -/
  corestrict_integralClass_insert : ∀ (i : ι) (S : Finset ι), i ∉ S →
    corestrict i (integralClass (insert i S)) = (normUnit i : R) • integralClass S

namespace AuxiliaryConductorData

variable {R C ι : Type*} [CommRing R] [AddCommGroup C] [Module R C] [DecidableEq ι]

/-- Product of the norm units over a finite set of auxiliary factors. -/
noncomputable def normProductUnits (d : AuxiliaryConductorData R C ι)
    (S : Finset ι) : Rˣ :=
  S.prod d.normUnit

@[simp]
lemma coe_normProductUnits (d : AuxiliaryConductorData R C ι) (S : Finset ι) :
    ((d.normProductUnits S : Rˣ) : R) = S.prod (fun i => (d.normUnit i : R)) := by
  simp [normProductUnits, Units.coe_prod]

lemma normProductUnits_isUnit (d : AuxiliaryConductorData R C ι) (S : Finset ι) :
    IsUnit ((d.normProductUnits S : Rˣ) : R) :=
  Units.isUnit (d.normProductUnits S)

private lemma augment_integralClass_insert (d : AuxiliaryConductorData R C ι)
    {i : ι} {S : Finset ι} (hi : i ∉ S) :
    d.augment (d.integralClass (insert i S)) =
      (d.normUnit i : R) * d.augment (d.integralClass S) := by
  calc
    d.augment (d.integralClass (insert i S)) =
        d.augment (d.corestrict i (d.integralClass (insert i S))) := by
          rw [d.augment_corestrict]
    _ = d.augment ((d.normUnit i : R) • d.integralClass S) := by
          rw [d.corestrict_integralClass_insert i S hi]
    _ = (d.normUnit i : R) * d.augment (d.integralClass S) := by
          simp [LinearMap.map_smul]

/-- The augmentation of the class at conductor `S` is the augmentation of the
base class multiplied by all norm factors in `S`. -/
theorem augment_integralClass (d : AuxiliaryConductorData R C ι) (S : Finset ι) :
    d.augment (d.integralClass S) =
      ((d.normProductUnits S : Rˣ) : R) * d.augment (d.integralClass ∅) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [normProductUnits]
  | insert i S hi ih =>
      rw [augment_integralClass_insert d hi, ih]
      simp [normProductUnits, Finset.prod_insert hi, mul_assoc]

/-- Deletion of a single factor from a set containing it is the corresponding
corestriction multiplied by its norm factor. -/
theorem corestrict_integralClass_erase (d : AuxiliaryConductorData R C ι)
    (S : Finset ι) {i : ι} (hi : i ∈ S) :
    d.corestrict i (d.integralClass S) =
      (d.normUnit i : R) • d.integralClass (S.erase i) := by
  classical
  have hins : insert i (S.erase i) = S := Finset.insert_erase hi
  have hnot : i ∉ S.erase i := Finset.notMem_erase i S
  calc
    d.corestrict i (d.integralClass S) =
        d.corestrict i (d.integralClass (insert i (S.erase i))) := by rw [hins]
    _ = (d.normUnit i : R) • d.integralClass (S.erase i) :=
        d.corestrict_integralClass_insert i (S.erase i) hnot

end AuxiliaryConductorData

end AuxiliaryConductors

/-! ### Cancelling a unit norm factor in an integral coordinate -/

section UnitCancellation

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- If an element of `K` is integral over the image of `R` and equals a unit
from `R` times another element, the second element is integral as well. -/
theorem exists_integral_of_unit_mul_eq (u : Rˣ) {a b : K}
    (ha : ∃ c : R, a = algebraMap R K c)
    (hab : a = algebraMap R K (u : R) * b) :
    ∃ d : R, b = algebraMap R K d := by
  obtain ⟨c, hc⟩ := ha
  have hu_ne : algebraMap R K (u : R) ≠ 0 := by
    intro h0
    have hone : algebraMap R K (u : R) *
        algebraMap R K (((u⁻¹ : Rˣ) : R)) = 1 := by
      rw [← map_mul]
      simp
    rw [h0, zero_mul] at hone
    exact zero_ne_one hone
  have hc' : algebraMap R K c = algebraMap R K (u : R) * b := by
    rw [← hc, hab]
  refine ⟨((u⁻¹ : Rˣ) : R) * c, ?_⟩
  rw [map_mul]
  calc
    b = 1 * b := by rw [one_mul]
    _ = (algebraMap R K ((u⁻¹ : Rˣ) : R) *
          algebraMap R K (u : R)) * b := by
            rw [← map_mul]
            simp
    _ = algebraMap R K ((u⁻¹ : Rˣ) : R) *
          (algebraMap R K (u : R) * b) := by rw [mul_assoc]
    _ = algebraMap R K ((u⁻¹ : Rˣ) : R) * algebraMap R K c := by rw [← hc']

/-- Cancellation of the product of all auxiliary norm factors. -/
theorem exists_integral_of_normProduct_mul_eq {C ι : Type*} [AddCommGroup C]
    [Module R C] [DecidableEq ι] (d : AuxiliaryConductorData R C ι) (S : Finset ι)
    {a b : K}
    (ha : ∃ c : R, a = algebraMap R K c)
    (hab : a = algebraMap R K ((d.normProductUnits S : Rˣ) : R) * b) :
    ∃ e : R, b = algebraMap R K e :=
  exists_integral_of_unit_mul_eq (d.normProductUnits S) ha hab

end UnitCancellation

/-! ## 4. Finite-precision elimination and vertical integrality -/

section VerticalIntegrality

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Finite-precision elimination data for an augmented minimal model.  The
field `congruent` is the augmentation of the order-by-order elimination
`z ≡ G D(A) mod n^ν`, obtained from the lifted group-ring calculation and
`Harder.orderElimination` in the associated graded ring. -/
structure AugmentedEliminationData {h : ℕ} (M : VerticalMinimalModel 𝒪 h) (ν : ℕ) where
  cycle : Fin (h + 1) → 𝒪
  quotient : Fin (h + 1) → 𝒪
  congruent : ∀ j, (ν : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪
    (cycle j - quotient j * M.minorColumn j)

/-- Vertical integrality with the auxiliary minor fixed first: if the minimal
valuation `b` is attained at `i₀` and `ν > max h b`, then the proportionality
scalar `F` in `z = F · D(A)` is integral, and its representative agrees with
the elimination quotient `G i₀` to precision `ν - b`.  This is the augmented
form of Lemma 2.6 (`lem:twrow`) and does not use the horizontal integrality
result of §2.2. -/
theorem vertical_integrality_at {h : ℕ}
    (M : VerticalMinimalModel 𝒪 h)
    (b : ℕ) (i₀ : Fin (h + 1))
    (hb : minorValuation M i₀ = (b : ℕ∞))
    (hmin : ∀ i, (b : ℕ∞) ≤ minorValuation M i)
    (ν : ℕ) (hν : max h b < ν)
    (G z : Fin (h + 1) → 𝒪)
    (F : FractionRing 𝒪)
    (hcongr : ∀ j, (ν : ℕ∞) ≤
      IsDiscreteValuationRing.addVal 𝒪 (z j - G j * M.minorColumn j))
    (haug : ∀ j, algebraMap 𝒪 (FractionRing 𝒪) (z j) =
      F * algebraMap 𝒪 (FractionRing 𝒪) (M.minorColumn j)) :
    ∃ c : 𝒪, F = algebraMap 𝒪 (FractionRing 𝒪) c ∧
      ((ν - b : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal 𝒪 (c - G i₀) := by
  have hbν : b < ν := lt_of_le_of_lt (le_max_right h b) hν
  have hDj₀ : IsDiscreteValuationRing.addVal 𝒪 (M.minorColumn i₀) =
      (b : ℕ∞) := by
    simpa [minorValuation, VerticalMinimalModel.minorColumn,
      Harder.signedMinorVec] using hb
  have hDmin : ∀ j, (b : ℕ∞) ≤
      IsDiscreteValuationRing.addVal 𝒪 (M.minorColumn j) := by
    intro j
    simpa [minorValuation, VerticalMinimalModel.minorColumn,
      Harder.signedMinorVec] using hmin j
  exact Harder.augment_valuation_compare (𝒪 := 𝒪) (h := h) ν b hbν
    (D := M.minorColumn) (G := G) (z := z) (F := F) i₀
    hDj₀ hDmin hcongr haug

/-- Version of `vertical_integrality_at` stated directly for packaged
finite-precision elimination data. -/
theorem vertical_integrality_of_data {h : ℕ}
    (M : VerticalMinimalModel 𝒪 h)
    (b : ℕ) (i₀ : Fin (h + 1))
    (hb : minorValuation M i₀ = (b : ℕ∞))
    (hmin : ∀ i, (b : ℕ∞) ≤ minorValuation M i)
    (ν : ℕ) (hν : max h b < ν)
    (E : AugmentedEliminationData M ν)
    (F : FractionRing 𝒪)
    (haug : ∀ j, algebraMap 𝒪 (FractionRing 𝒪) (E.cycle j) =
      F * algebraMap 𝒪 (FractionRing 𝒪) (M.minorColumn j)) :
    ∃ c : 𝒪, F = algebraMap 𝒪 (FractionRing 𝒪) c ∧
      ((ν - b : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal 𝒪 (c - E.quotient i₀) :=
  vertical_integrality_at M b i₀ hb hmin ν hν E.quotient E.cycle F
    E.congruent haug

/-- The `h = 0` case: the unique signed minor is `1`, so the proportionality
condition already says that the augmentation scalar comes from `z₀ ∈ 𝒪`. -/
theorem vertical_integrality_zero_rows
    (M : VerticalMinimalModel 𝒪 0) (z : Fin 1 → 𝒪) (F : FractionRing 𝒪)
    (haug : ∀ j, algebraMap 𝒪 (FractionRing 𝒪) (z j) =
      F * algebraMap 𝒪 (FractionRing 𝒪) (M.minorColumn j)) :
    ∃ c : 𝒪, F = algebraMap 𝒪 (FractionRing 𝒪) c := by
  have hD : M.minorColumn 0 = 1 := by
    simp [VerticalMinimalModel.minorColumn,
      Harder.signedMinorVec_zero_rows (R := 𝒪) M.differential]
  have h0 := haug 0
  rw [hD] at h0
  simp only [map_one, mul_one] at h0
  exact ⟨z 0, h0.symm⟩

end VerticalIntegrality

end Harder.Det.Vertical
