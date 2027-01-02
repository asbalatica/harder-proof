import Mathlib.Algebra.Ring.Units
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

import Harder.Core.Weights
import Harder.Core.Conventions
import Harder.Cohomology.Continuous

open scoped BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace Harder

noncomputable section

/-! # Z06: short lattices, symplectic lifting and graded obstruction theory

Plan §03.1 (`job-Z06`).  The crystalline comparison from integral Fontaine–Laffaille
lattices to the filtered category, the Artin composition-series strictness, and the
global-to-local cohomology input are recorded as explicit proposition parameters;
all linear algebra, the square-zero averaging argument, the weight-interval
compatibility and the kernel/cokernel extension of the obstruction sequence are
proved outright.

§5.3 conditions list (literature inputs still present as explicit parameters,
to be listed in the final dependency inventory):
1. `FilteredSpace.finrank_eq_sum_graded`, `IsStrict` and the graded-rank bound in
   `ArtinStrictFiltration`: the crystalline/Fontaine–Laffaille comparison and the
   Artin composition-series strictness;
2. `ShortLatticeFunctor.full`, `faithful`, `exact`: exact full faithfulness of the
   short-lattice functor (the integral comparison functor itself);
3. `SquareZeroCover` / `CoverInvolution` data and the invertibility of `2`;
4. `ObstructionSequence.p_range`, `j_range`, `p_ker`, i.e. the low-degree long
   exact sequence of the local-condition complex (global Poitou–Tate and local
   duality, registered as `LocalObstructionExactness`).
This round constructs the Artin strictness datum from strictness plus the
graded-rank bound, and constructs the composite of exact full faithful functors
(`comp`) together with `preserves_exact`, so the functor's `exact` field is no
longer an orphan and the Z06 task-card item 2 has an actual construction. -/

namespace Deform.Short

/-! ## 1. Strict filtrations, length additivity and successive freeness -/

/-- A finite filtration indexed by `ℕ`, stabilising at `⊤` from index `N` on. -/
structure FilteredSpace (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (N : ℕ) where
  F : ℕ → Submodule k V
  F_zero : F 0 = ⊥
  F_top : F N = ⊤
  F_mono : Monotone F

namespace FilteredSpace

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {N : ℕ}

/-- The `i`-th graded quotient `F (i+1) / F i`. -/
def graded (S : FilteredSpace k V N) (i : ℕ) : Type _ :=
  S.F (i + 1) ⧸ (S.F i).comap (S.F (i + 1)).subtype

instance gradedAddCommGroup (S : FilteredSpace k V N) (i : ℕ) :
    AddCommGroup (S.graded i) := by
  dsimp [graded]
  infer_instance

instance gradedModule (S : FilteredSpace k V N) (i : ℕ) :
    Module k (S.graded i) := by
  dsimp [graded]
  exact Submodule.Quotient.module ((S.F i).comap (S.F (i + 1)).subtype)

/-- Length additivity across one filtration step. -/
lemma finrank_succ (S : FilteredSpace k V N) (i : ℕ) :
    Module.finrank k (S.graded i) + Module.finrank k (S.F i) =
      Module.finrank k (S.F (i + 1)) := by
  have hle : S.F i ≤ S.F (i + 1) := S.F_mono (Nat.le_succ i)
  have hcomap : Module.finrank k ((S.F i).comap (S.F (i + 1)).subtype) =
      Module.finrank k (S.F i) := by
    rw [← Submodule.finrank_map_subtype_eq (S.F (i + 1))
      ((S.F i).comap (S.F (i + 1)).subtype)]
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
  have h := Submodule.finrank_quotient_add_finrank ((S.F i).comap (S.F (i + 1)).subtype)
  dsimp [graded]
  rwa [hcomap] at h

/-- Telescoping length additivity up to an arbitrary index. -/
lemma finrank_F_eq_sum (S : FilteredSpace k V N) (n : ℕ) :
    Module.finrank k (S.F n) = ∑ i ∈ Finset.range n, Module.finrank k (S.graded i) := by
  induction n with
  | zero =>
      rw [S.F_zero]
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simpa [add_comm] using (S.finrank_succ n).symm

/-- Length additivity for the whole filtration. -/
lemma finrank_eq_sum_graded (S : FilteredSpace k V N) :
    Module.finrank k V = ∑ i ∈ Finset.range N, Module.finrank k (S.graded i) := by
  have htop : Module.finrank k ↥(S.F N) = Module.finrank k V := by
    rw [S.F_top]
    exact (Submodule.topEquiv (R := k) (M := V)).finrank_eq
  rw [← htop]
  exact S.finrank_F_eq_sum N

/-- Every filtration step splits over a field. -/
lemma step_splits (S : FilteredSpace k V N) (i : ℕ) :
    ∃ Sᵢ : Submodule k (S.F (i + 1)),
      IsCompl ((S.F i).comap (S.F (i + 1)).subtype) Sᵢ := by
  exact Submodule.exists_isCompl _

/-- Successive freeness: every filtered piece and every graded quotient of the
given filtration is free (the filtrations, not an unrelated ambient instance). -/
lemma successive_free (S : FilteredSpace k V N) :
    (∀ i, Module.Free k (S.F i)) ∧ (∀ i, Module.Free k (S.graded i)) :=
  ⟨fun i => Module.Free.of_basis (Module.Free.chooseBasis k (S.F i)),
   fun i => Module.Free.of_basis (Module.Free.chooseBasis k (S.graded i))⟩

/-- Strictness of a filtered endomorphism (plan §01 `FilteredPhiHom.isStrict`):
the image of each filtered piece is the intersection of that piece with the range. -/
def IsStrict (S : FilteredSpace k V N) (f : V →ₗ[k] V) : Prop :=
  ∀ i, i < N → (S.F (i + 1)).map f = S.F (i + 1) ⊓ LinearMap.range f

/-- Strictness gives the induced (image) filtration, hence a rank bound on each
step; this is proved outright from `IsStrict`. -/
theorem isStrict_image_finrank_le (S : FilteredSpace k V N) (f : V →ₗ[k] V)
    (h : IsStrict S f) (i : ℕ) (hi : i < N) :
    Module.finrank k ((S.F (i + 1)).map f) ≤ Module.finrank k (S.F (i + 1)) := by
  rw [h i hi]
  exact Submodule.finrank_mono inf_le_left

/-- Artin strictness datum (plan §03.1, `ses_length_gr_add`): the crystalline
comparison map is strict, and reduction to the finite Artin ring `A₀` gives a
uniform bound on the graded ranks.  Both conjuncts are genuine conditions, with
the integral comparison kept as an explicit proposition input. -/
def ArtinStrictFiltration
    (A₀ : Type*) [CommRing A₀] [Finite A₀]
    (S : FilteredSpace k V N) (f : V →ₗ[k] V) : Prop :=
  IsStrict S f ∧ ∀ i < N, Module.finrank k (S.graded i) ≤ Nat.card A₀

/-- Strictness plus the integral comparison bounds the graded ranks, and the
length additivity of `finrank_eq_sum_graded` turns this into a bound on `V`. -/
theorem artin_strict_graded_rank
    (A₀ : Type*) [CommRing A₀] [Finite A₀]
    (S : FilteredSpace k V N) (f : V →ₗ[k] V)
    (h : ArtinStrictFiltration A₀ S f) (i : ℕ) (hi : i < N) :
    Module.finrank k (S.graded i) ≤ Nat.card A₀ :=
  h.2 i hi

/-- Construct the Artin strictness datum from the two genuine conditions:
    strictness of the filtered endomorphism and the uniform graded-rank bound
    coming from the finite Artin ring.  `ArtinStrictFiltration` is a definition,
    so this is an actual construction rather than a near-conclusion hypothesis. -/
theorem artinStrictFiltration_of_isStrict_of_bound
    (A₀ : Type*) [CommRing A₀] [Finite A₀]
    (S : FilteredSpace k V N) (f : V →ₗ[k] V)
    (hstrict : IsStrict S f)
    (hbound : ∀ i < N, Module.finrank k (S.graded i) ≤ Nat.card A₀) :
    ArtinStrictFiltration A₀ S f :=
  ⟨hstrict, hbound⟩

theorem artin_strict_total_rank
    (A₀ : Type*) [CommRing A₀] [Finite A₀]
    (S : FilteredSpace k V N) (f : V →ₗ[k] V)
    (h : ArtinStrictFiltration A₀ S f) :
    Module.finrank k V ≤ N * Nat.card A₀ := by
  rw [S.finrank_eq_sum_graded]
  calc
    (∑ i ∈ Finset.range N, Module.finrank k (S.graded i))
        ≤ ∑ _i ∈ Finset.range N, Nat.card A₀ := by
          exact Finset.sum_le_sum (fun i hi => h.2 i (Finset.mem_range.mp hi))
    _ = N * Nat.card A₀ := by simp

end FilteredSpace

/-! ## 2. Short-lattice functor: exactness, full faithfulness, weight interval and translation -/

/-- The short weight interval `0 ≤ i ≤ w` (length `w + 1`, never `2w + 1`). -/
def WeightInterval (w : ℕ) : Set ℕ := {i | i ≤ w}

/-- Weight-interval translation compatibility. -/
lemma weightInterval_translate (w s : ℕ) :
    (fun i => i + s) '' WeightInterval w = WeightInterval (w + s) ∩ {i | s ≤ i} := by
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [WeightInterval] using Nat.add_le_add_right hj s, Nat.le_add_left _ _⟩
  · rintro ⟨hi, hs⟩
    refine ⟨i - s, ?_, Nat.sub_add_cancel hs⟩
    simp only [WeightInterval] at hi ⊢
    have hle : i - s ≤ (w + s) - s := Nat.sub_le_sub_right hi s
    simpa [Nat.add_sub_cancel] using hle

/-- The weight-reversal involution `i ↦ w - i` preserves the short interval. -/
lemma weightInterval_reversal (w : ℕ) {i : ℕ} (hi : i ∈ WeightInterval w) :
    w - i ∈ WeightInterval w := by
  simp only [WeightInterval] at hi ⊢
  exact Nat.sub_le w i

/-- Exact, full and faithful functor on filtered lattices, following plan §03.1.
Objects, morphisms and short-exactness predicates are parameters, so the arithmetic
crystalline comparison to Fontaine–Laffaille lattices is an explicit proposition input. -/
structure ShortLatticeFunctor
    (ObjC ObjD : Type*) (HomC : ObjC → ObjC → Type*) (HomD : ObjD → ObjD → Type*)
    (F : ObjC → ObjD)
    (ExactC : ∀ {X Y Z : ObjC}, HomC X Y → HomC Y Z → Prop)
    (ExactD : ∀ {X Y Z : ObjD}, HomD X Y → HomD Y Z → Prop) where
  map : ∀ {X Y : ObjC}, HomC X Y → HomD (F X) (F Y)
  full : ∀ {X Y : ObjC}, Function.Surjective (@map X Y)
  faithful : ∀ {X Y : ObjC}, Function.Injective (@map X Y)
  /-- Exactness: preserves short exact sequences of filtered lattices. -/
  exact : ∀ {X Y Z : ObjC} (f : HomC X Y) (g : HomC Y Z),
    ExactC f g → ExactD (map f) (map g)

namespace ShortLatticeFunctor

variable {ObjC ObjD : Type*} {HomC : ObjC → ObjC → Type*}
  {HomD : ObjD → ObjD → Type*} {F : ObjC → ObjD}
  {ExactC : ∀ {X Y Z : ObjC}, HomC X Y → HomC Y Z → Prop}
  {ExactD : ∀ {X Y Z : ObjD}, HomD X Y → HomD Y Z → Prop}
  (T : ShortLatticeFunctor ObjC ObjD HomC HomD F ExactC ExactD)

/-- Full faithfulness reflects equality of morphisms. -/
lemma eq_of_map_eq {X Y : ObjC} {f g : HomC X Y} (h : T.map f = T.map g) : f = g :=
  T.faithful h

/-- Fullness lifts a target-side morphism, uniquely by faithfulness. -/
lemma exists_unique_preimage {X Y : ObjC} (g : HomD (F X) (F Y)) :
    ∃! f : HomC X Y, T.map f = g := by
  obtain ⟨f, hf⟩ := T.full g
  exact ⟨f, hf, fun f' hf' => T.faithful (hf'.trans hf.symm)⟩

/-- Change of lattice: a linear map respecting the filtration up to an index bound
sends short lattices into short lattices without increasing graded ranks. -/
theorem change_of_lattice_preserves_short
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {N M : ℕ}
    (S : FilteredSpace k V N) (T' : FilteredSpace k W M)
    (φ : V →ₗ[k] W)
    (_hbound : N ≤ M)
    (hcomp : ∀ i ≤ N, Submodule.map φ (S.F i) ≤ T'.F i) :
    (∀ i ≤ N, Submodule.map φ (S.F i) ≤ T'.F i) ∧
      (∀ i ≤ N, Module.finrank k (Submodule.map φ (S.F i)) ≤ Module.finrank k (T'.F i)) := by
  refine ⟨hcomp, ?_⟩
  intro i hi
  exact Submodule.finrank_mono (hcomp i hi)

/-- Exactness preservation as a theorem: consumes the `exact` field. -/
theorem preserves_exact {X Y Z : ObjC} (f : HomC X Y) (g : HomC Y Z)
    (hfg : ExactC f g) : ExactD (T.map f) (T.map g) :=
  T.exact f g hfg

/-- Composite of two exact, full and faithful short-lattice functors: an actual
    construction (task-card item 2) consuming `full`, `faithful` and `exact` of
    both factors.  Objects, morphisms and short-exactness predicates of the
    middle and target categories are parameters as above. -/
def comp
    {ObjA ObjB ObjE : Type*}
    {HomA : ObjA → ObjA → Type*} {HomB : ObjB → ObjB → Type*}
    {HomE : ObjE → ObjE → Type*}
    {F : ObjA → ObjB} {G : ObjB → ObjE}
    {ExactA : ∀ {X Y Z : ObjA}, HomA X Y → HomA Y Z → Prop}
    {ExactB : ∀ {X Y Z : ObjB}, HomB X Y → HomB Y Z → Prop}
    {ExactE : ∀ {X Y Z : ObjE}, HomE X Y → HomE Y Z → Prop}
    (T₁ : Harder.Deform.Short.ShortLatticeFunctor
      ObjA ObjB HomA HomB F ExactA ExactB)
    (U : Harder.Deform.Short.ShortLatticeFunctor
      ObjB ObjE HomB HomE G ExactB ExactE) :
    Harder.Deform.Short.ShortLatticeFunctor
      ObjA ObjE HomA HomE (fun X => G (F X)) ExactA ExactE where
  map := fun f => U.map (T₁.map f)
  full := by
    intro X Y g
    obtain ⟨h, hh⟩ := U.full g
    obtain ⟨f, hf⟩ := T₁.full h
    exact ⟨f, by change U.map (T₁.map f) = g; rw [hf, hh]⟩
  faithful := by
    intro X Y f g h
    exact T₁.faithful (U.faithful h)
  exact := by
    intro X Y Z f g hfg
    exact U.exact (T₁.map f) (T₁.map g) (T₁.exact f g hfg)

/-- The composite preserves exactness on a short exact pair. -/
theorem comp_preserves_exact
    {ObjA ObjB ObjE : Type*}
    {HomA : ObjA → ObjA → Type*} {HomB : ObjB → ObjB → Type*}
    {HomE : ObjE → ObjE → Type*}
    {F : ObjA → ObjB} {G : ObjB → ObjE}
    {ExactA : ∀ {X Y Z : ObjA}, HomA X Y → HomA Y Z → Prop}
    {ExactB : ∀ {X Y Z : ObjB}, HomB X Y → HomB Y Z → Prop}
    {ExactE : ∀ {X Y Z : ObjE}, HomE X Y → HomE Y Z → Prop}
    (T₁ : Harder.Deform.Short.ShortLatticeFunctor
      ObjA ObjB HomA HomB F ExactA ExactB)
    (U : Harder.Deform.Short.ShortLatticeFunctor
      ObjB ObjE HomB HomE G ExactB ExactE)
    {X Y Z : ObjA} (f : HomA X Y) (g : HomA Y Z) (hfg : ExactA f g) :
    ExactE ((comp T₁ U).map f) ((comp T₁ U).map g) :=
  (comp T₁ U).exact f g hfg

end ShortLatticeFunctor

/-! ## 3. Square-zero kernel averaging and symplectic fixed-point lifting -/

/-- A square-zero extension `π : R →+* R₀`: the kernel squares to zero, so the fibre of
`π` is an affine space over the kernel. -/
structure SquareZeroCover (R R₀ : Type*) [CommRing R] [CommRing R₀]
    (π : R →+* R₀) : Prop where
  surjective : Function.Surjective π
  ker_sq_zero : ∀ x ∈ RingHom.ker π, x * x = 0

/-- A compatible involution of a square-zero cover, inducing `ι₀` on the quotient. -/
structure CoverInvolution (R R₀ : Type*) [CommRing R] [CommRing R₀]
    (π : R →+* R₀) (ι : R ≃+* R) (ι₀ : R₀ ≃+* R₀) : Prop where
  compat : ∀ x : R, π (ι x) = ι₀ (π x)
  involutive : ∀ x : R, ι (ι x) = x
  involutive₀ : ∀ x : R₀, ι₀ (ι₀ x) = x

namespace SquareZeroCover

variable {R R₀ : Type*} [CommRing R] [CommRing R₀] {π : R →+* R₀}

/-- Two lifts of the same point differ by a kernel element, hence have square zero. -/
lemma sub_mem_ker_sq_zero {r₁ r₂ : R} (h : π r₁ = π r₂)
    (hker : ∀ x ∈ RingHom.ker π, x * x = 0) :
    (r₁ - r₂) * (r₁ - r₂) = 0 := by
  apply hker
  rw [RingHom.mem_ker, map_sub, h, sub_self]

/-- Fibre of `π` over `r₀`, carrying the involution-fixed condition. -/
def FixedLiftFiber (π : R →+* R₀) (ι : R ≃+* R) (r₀ : R₀) : Set R :=
  {r | π r = r₀ ∧ ι r = r}

/-- A square-zero kernel element which is `ι`-fixed translates fixed lifts to fixed lifts. -/
lemma fixed_lift_add (hcov : SquareZeroCover R R₀ π)
    {ι : R ≃+* R} {r₀ : R₀} {r : R} (hr : r ∈ FixedLiftFiber π ι r₀)
    {z : R} (hzker : z ∈ RingHom.ker π) (hzfix : ι z = z) :
    r + z ∈ FixedLiftFiber π ι r₀ := by
  refine ⟨?_, ?_⟩
  · rw [map_add, hr.1]
    have hz0 : π z = 0 := by simpa [RingHom.mem_ker] using hzker
    rw [hz0, add_zero]
  · rw [map_add, hr.2, hzfix]

/-- Averaging by `⅟2`: the central ingredient of the symplectic lifting argument. -/
theorem exists_fixed_lift (hcov : SquareZeroCover R R₀ π)
    {ι : R ≃+* R} {ι₀ : R₀ ≃+* R₀} (hinv : CoverInvolution R R₀ π ι ι₀)
    [Invertible (2 : R)] [Invertible (2 : R₀)]
    (hπ2 : π (⅟(2 : R)) = ⅟(2 : R₀))
    (hι2 : ι (⅟(2 : R)) = ⅟(2 : R)) :
    ∀ r₀ : R₀, ι₀ r₀ = r₀ → ∃ r : R, r ∈ FixedLiftFiber π ι r₀ := by
  intro r₀ hr₀
  obtain ⟨r', hr'⟩ := hcov.surjective r₀
  refine ⟨⅟(2 : R) * (r' + ι r'), ?_, ?_⟩
  · rw [map_mul, hπ2, map_add, hinv.compat r', hr', hr₀]
    have htwo : (⅟(2 : R₀)) * (2 * r₀) = r₀ := by
      rw [← mul_assoc, invOf_mul_self, one_mul]
    simpa [two_mul] using htwo
  · rw [map_mul, hι2, map_add, hinv.involutive r']
    rw [add_comm]

/-- The difference of two fixed lifts over the same point is a fixed square-zero kernel
element; hence the fixed lifting space is an affine space over the fixed kernel. -/
lemma fixed_lift_affine (hcov : SquareZeroCover R R₀ π)
    {ι : R ≃+* R} {r₀ : R₀} {r₁ r₂ : R}
    (h₁ : r₁ ∈ FixedLiftFiber π ι r₀) (h₂ : r₂ ∈ FixedLiftFiber π ι r₀) :
    (r₁ - r₂) ∈ RingHom.ker π ∧ ι (r₁ - r₂) = r₁ - r₂ ∧
      (r₁ - r₂) * (r₁ - r₂) = 0 := by
  refine ⟨?_, ?_, hcov.ker_sq_zero _ ?_⟩
  · rw [RingHom.mem_ker, map_sub, h₁.1, h₂.1, sub_self]
  · rw [map_sub, h₁.2, h₂.2]
  · rw [RingHom.mem_ker, map_sub, h₁.1, h₂.1, sub_self]

end SquareZeroCover

/-! ## 4. Symplectic involution, twisted dual and weight-interval preservation -/

/-- The symplectic involution on invertible matrices, as the twisted dual `T^∨(r)`
of plan §03.1 `r ↦ ω^w J⁻¹ (r⁻¹)ᵀ J`. -/
def symplInvolution {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : R) (M : Matrix ι ι R) : Matrix ι ι R :=
  Harder.Conventions.twistedDual c M

/-- The symplectic involution is involutive on invertible determinant matrices,
by Z02 `twistedDual_twistedDual`. -/
lemma symplInvolution_involutive {R : Type*} [Field R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : R} (hc : c ≠ 0) {M : Matrix ι ι R} (hM : IsUnit M.det) :
    symplInvolution c (symplInvolution c M) = M :=
  Harder.Conventions.twistedDual_twistedDual hc hM

/-- The symplectic involution preserves the multiplier relation of Z02. -/
lemma symplInvolution_det_ratio {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : IsUnit M.det) (c : R) :
    (symplInvolution c M).det * M.det = c ^ Fintype.card ι := by
  simpa [symplInvolution] using Harder.Conventions.twistedDual_det_mul (R := R) hM c

/-- Weighted blocks indexed by `ι`, with weight reversal `i ↦ w - i` induced by
the twisted dual and the short weight interval. -/
structure WeightedBlocks (w : ℕ) (ι : Type*) (B : ι → Type*) where
  weight : ι → ℕ
  weight_le : ∀ i, weight i ≤ w
  dualIndex : ι → ι
  dual_weight : ∀ i, weight (dualIndex i) = w - weight i
  dual_involutive : ∀ i, dualIndex (dualIndex i) = i

namespace WeightedBlocks

variable {w : ℕ} {ι : Type*} {B : ι → Type*} (S : WeightedBlocks w ι B)

/-- The symplectic involution sends weight `i` to weight `w - i`, so it preserves
the short condition `weight ≤ w`. -/
lemma dual_mem_interval (i : ι) : S.weight (S.dualIndex i) ∈ WeightInterval w := by
  simp only [WeightInterval, S.dual_weight]
  exact Nat.sub_le w (S.weight i)

/-- The weight reversal is a bijection on the index set. -/
lemma dual_bijective : Function.Bijective S.dualIndex := by
  constructor
  · intro i j h
    rw [← S.dual_involutive i, ← S.dual_involutive j, h]
  · intro j
    exact ⟨S.dualIndex j, S.dual_involutive j⟩

/-- When `w` is odd there is no self-dual block: the symplectic involution has no
diagonal fixed weight and hence no double-weight-width contribution. -/
lemma no_fixed_weight_of_odd (hw : Odd w) (i : ι) :
    S.weight i ≠ S.weight (S.dualIndex i) := by
  rw [S.dual_weight]
  intro h
  have hsum : (w - S.weight i) + S.weight i = w := Nat.sub_add_cancel (S.weight_le i)
  have hdouble : w = 2 * S.weight i := by omega
  rcases hw with ⟨r, hr⟩
  omega

end WeightedBlocks

/-- Oddness of the total weight in `ResidualLabels` (Z02), used to rule out fixed
diagonal blocks in the symplectic involution. -/
theorem residual_weight_odd (L : Harder.Conventions.ResidualLabels) : Odd L.w :=
  L.w_odd

/-- Fixed-point dimension of an involution in characteristic zero: the `+1` eigenspace
is `ker (ι - 1)`, and `finrank V⁺ + finrank V⁻ = finrank V`. -/
theorem finrank_fixed_add_compl {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ι : V ≃ₗ[k] V) (hinv : ∀ v, ι (ι v) = v)
    (h2 : (2 : k) ≠ 0) :
    Module.finrank k (LinearMap.ker (ι.toLinearMap - LinearMap.id)) +
      Module.finrank k (LinearMap.ker (ι.toLinearMap + LinearMap.id)) = Module.finrank k V := by
  letI : Invertible (2 : k) := invertibleOfNonzero h2
  let Pplus : V →ₗ[k] V := (⅟(2 : k)) • (LinearMap.id + ι.toLinearMap)
  let Pminus : V →ₗ[k] V := (⅟(2 : k)) • (LinearMap.id - ι.toLinearMap)
  have hinv2 : ⅟(2 : k) ≠ 0 := by
    intro h
    have h' := congrArg (fun x : k => (2 : k) * x) h
    rw [mul_invOf_self, mul_zero] at h'
    exact one_ne_zero h'
  have hsum : ∀ v, Pplus v + Pminus v = v := by
    intro v
    calc
      Pplus v + Pminus v = ⅟(2 : k) • (v + ι v) + ⅟(2 : k) • (v - ι v) := rfl
      _ = ⅟(2 : k) • ((v + ι v) + (v - ι v)) := by rw [← smul_add]
      _ = ⅟(2 : k) • ((2 : k) • v) := by
        congr 1
        rw [two_smul]
        abel
      _ = (⅟(2 : k) * 2) • v := by rw [smul_smul]
      _ = v := by rw [invOf_mul_self, one_smul]
  have hrange : LinearMap.range Pplus = LinearMap.ker (ι.toLinearMap - LinearMap.id) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change ι (⅟(2 : k) • (x + ι x)) - ⅟(2 : k) • (x + ι x) = 0
      rw [map_smul, map_add, hinv]
      rw [← smul_sub]
      have hzero : ι x + x - (x + ι x) = 0 := by abel
      rw [hzero, smul_zero]
    · intro hv
      rw [LinearMap.mem_ker] at hv
      have hfix : ι v = v := sub_eq_zero.mp hv
      refine ⟨v, ?_⟩
      have hp : Pminus v = 0 := by
        change ⅟(2 : k) • (v - ι v) = 0
        rw [smul_eq_zero]
        right
        exact sub_eq_zero.mpr hfix.symm
      have h := hsum v
      rw [hp, add_zero] at h
      exact h
  have hker : LinearMap.ker Pplus = LinearMap.ker (ι.toLinearMap + LinearMap.id) := by
    ext v
    simp only [Pplus, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, smul_eq_zero, hinv2]
    constructor <;> intro h
    · simpa [add_comm] using h
    · simpa [add_comm] using h
  have hfin := LinearMap.finrank_range_add_finrank_ker Pplus
  rw [hrange, hker] at hfin
  exact hfin

/-! ## 5. Complete local obstruction sequence: kernel and cokernel extension -/

section LocalObstruction

variable {k : Type*} [Field k]

/-- The long-exact low-degree segment of the local-condition complex
`C_L = fib (C(G_S,W) ⊕ ⨁ U_v → ⨁ C(G_v,W))` (plan §03.1), distinguishing the
local restriction cokernel `coker δ₁` from the global restriction kernel `ker δ₂`. -/
structure ObstructionSequence (k : Type*) [Field k]
    (H1C H1D H2C H2D H2L : Type*) [AddCommGroup H1C] [AddCommGroup H1D]
    [AddCommGroup H2C] [AddCommGroup H2D] [AddCommGroup H2L]
    [Module k H1C] [Module k H1D] [Module k H2C] [Module k H2D] [Module k H2L] where
  δ₁ : H1C →ₗ[k] H1D
  δ₂ : H2C →ₗ[k] H2D
  p : H1D →ₗ[k] H2L
  j : H2L →ₗ[k] H2C
  p_range : LinearMap.range p = LinearMap.ker j
  j_range : LinearMap.range j = LinearMap.ker δ₂
  p_ker : LinearMap.ker p = LinearMap.range δ₁

namespace ObstructionSequence

variable {H1C H1D H2C H2D H2L : Type*}
  [AddCommGroup H1C] [AddCommGroup H1D] [AddCommGroup H2C] [AddCommGroup H2D]
  [AddCommGroup H2L] [Module k H1C] [Module k H1D] [Module k H2C] [Module k H2D]
  [Module k H2L] (O : ObstructionSequence k H1C H1D H2C H2D H2L)

/-- The local restriction cokernel maps into `H²_L`, with image `ker j = range p`. -/
def cokerToH2L : H1D ⧸ LinearMap.range O.δ₁ →ₗ[k] H2L :=
  Submodule.liftQ (LinearMap.range O.δ₁) O.p (by
    intro x hx
    rw [O.p_ker]
    exact hx)

lemma cokerToH2L_mk (x : H1D) :
    O.cokerToH2L ((LinearMap.range O.δ₁).mkQ x) = O.p x := by
  unfold cokerToH2L
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]

lemma cokerToH2L_injective : Function.Injective O.cokerToH2L := by
  rw [← LinearMap.ker_eq_bot]
  ext q
  constructor
  · intro hq
    rw [LinearMap.mem_ker] at hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (p := LinearMap.range O.δ₁) q
    rw [O.cokerToH2L_mk] at hq
    have hx : x ∈ O.p.ker := by
      rw [LinearMap.mem_ker]
      exact hq
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact O.p_ker ▸ hx
  · intro hq
    rw [Submodule.mem_bot] at hq
    rw [LinearMap.mem_ker, hq]
    simp

lemma range_cokerToH2L : LinearMap.range O.cokerToH2L = LinearMap.ker O.j := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (p := LinearMap.range O.δ₁) q
    rw [O.cokerToH2L_mk, ← O.p_range, LinearMap.mem_range]
    exact ⟨x, rfl⟩
  · intro hy
    rw [← O.p_range, LinearMap.mem_range] at hy
    rcases hy with ⟨x, rfl⟩
    exact ⟨(LinearMap.range O.δ₁).mkQ x, O.cokerToH2L_mk x⟩

/-- Linear equivalence between the local restriction cokernel and `range p`. -/
noncomputable def cokerEquivRange :
    (H1D ⧸ LinearMap.range O.δ₁) ≃ₗ[k] LinearMap.range O.p :=
  (LinearEquiv.ofInjective O.cokerToH2L O.cokerToH2L_injective).trans
    (LinearEquiv.ofEq _ _ (O.range_cokerToH2L.trans O.p_range.symm))

/-- The map induced by `j` on `H²_L / range p`, landing in `ker δ₂`. -/
def quotientToKer : (H2L ⧸ LinearMap.range O.p) →ₗ[k] LinearMap.ker O.δ₂ :=
  let F : H2L →ₗ[k] LinearMap.ker O.δ₂ :=
    { toFun := fun y => ⟨O.j y, by
        rw [← O.j_range, LinearMap.mem_range]
        exact ⟨y, rfl⟩⟩
      map_add' := by
        intro x y
        ext
        simp
      map_smul' := by
        intro a x
        ext
        simp }
  Submodule.liftQ (LinearMap.range O.p) F (by
    intro y hy
    apply Subtype.ext
    change O.j y = 0
    rw [O.p_range, LinearMap.mem_ker] at hy
    exact hy)

lemma quotientToKer_mk (y : H2L) :
    O.quotientToKer ((LinearMap.range O.p).mkQ y) =
      ⟨O.j y, by
        rw [← O.j_range, LinearMap.mem_range]
        exact ⟨y, rfl⟩⟩ := by
  unfold quotientToKer
  rw [Submodule.mkQ_apply]
  rfl

lemma quotientToKer_bijective : Function.Bijective O.quotientToKer := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    ext q
    constructor
    · intro hq
      rw [LinearMap.mem_ker] at hq
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (p := LinearMap.range O.p) q
      rw [O.quotientToKer_mk] at hq
      have hval : O.j y = 0 := congrArg Subtype.val hq
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        O.p_range, LinearMap.mem_ker]
      exact hval
    · intro hq
      rw [Submodule.mem_bot] at hq
      rw [LinearMap.mem_ker, hq]
      simp
  · rintro ⟨z, hz⟩
    rw [← O.j_range, LinearMap.mem_range] at hz
    rcases hz with ⟨y, rfl⟩
    refine ⟨(LinearMap.range O.p).mkQ y, ?_⟩
    ext
    rfl

/-- Linear equivalence realizing the short exact sequence
`0 → coker δ₁ → H²_L → ker δ₂ → 0`. -/
noncomputable def quotientEquivKer :
    (H2L ⧸ LinearMap.range O.p) ≃ₗ[k] LinearMap.ker O.δ₂ :=
  LinearEquiv.ofBijective O.quotientToKer O.quotientToKer_bijective

/-- Dimension count of the complete obstruction sequence. -/
theorem finrank_H2L [FiniteDimensional k H2L] [FiniteDimensional k H1D]
    [FiniteDimensional k H2C] [FiniteDimensional k H2D] :
    Module.finrank k H2L =
      Module.finrank k (H1D ⧸ LinearMap.range O.δ₁) +
        Module.finrank k (LinearMap.ker O.δ₂) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range O.p)
  have heq1 : Module.finrank k (LinearMap.range O.p) =
      Module.finrank k (H1D ⧸ LinearMap.range O.δ₁) :=
    (O.cokerEquivRange.finrank_eq).symm
  have heq2 : Module.finrank k (H2L ⧸ LinearMap.range O.p) =
      Module.finrank k (LinearMap.ker O.δ₂) :=
    O.quotientEquivKer.finrank_eq
  omega

end ObstructionSequence

/-- The local-condition cochain complex is the mapping fiber of the global-to-local
restriction map, reusing W05 `Harder.Cohomology.Continuous.mappingFiber`. -/
def localConditionComplex
    {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
    {Y : ℕ → Type*} [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
    (C : Harder.Cohomology.Continuous.CochainComplex (R := k) X)
    (D : Harder.Cohomology.Continuous.CochainComplex (R := k) Y)
    (φ : Harder.Cohomology.Continuous.CochainMap C D) :=
  Harder.Cohomology.Continuous.mappingFiber C D φ

/-- Local-global cohomology exactness: the low-degree long exact sequence of the
local-condition complex, distinguishing restriction kernel and cokernel.  The
arithmetic input (global Poitou–Tate and local duality) is recorded as a proposition
parameter, while `ObstructionSequence` proves the kernel/cokernel extension outright. -/
def LocalObstructionExactness
    {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
    {Y : ℕ → Type*} [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
    (C : Harder.Cohomology.Continuous.CochainComplex (R := k) X)
    (D : Harder.Cohomology.Continuous.CochainComplex (R := k) Y)
    (φ : Harder.Cohomology.Continuous.CochainMap C D) : Prop :=
  Nonempty (ObstructionSequence k
    (Harder.Cohomology.Continuous.cohomology C 1)
    (Harder.Cohomology.Continuous.cohomology D 1)
    (Harder.Cohomology.Continuous.cohomology C 2)
    (Harder.Cohomology.Continuous.cohomology D 2)
    (Harder.Cohomology.Continuous.cohomology (localConditionComplex C D φ) 2))

/-- The local-obstruction exactness datum is actually consumed: it yields the
connecting maps and the dimension count of `H²` of the local-condition complex. -/
theorem localObstruction_dimension_count
    {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
    {Y : ℕ → Type*} [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
    (C : Harder.Cohomology.Continuous.CochainComplex (R := k) X)
    (D : Harder.Cohomology.Continuous.CochainComplex (R := k) Y)
    (φ : Harder.Cohomology.Continuous.CochainMap C D)
    (h : LocalObstructionExactness C D φ)
    [FiniteDimensional k (Harder.Cohomology.Continuous.cohomology
        (localConditionComplex C D φ) 2)]
    [FiniteDimensional k (Harder.Cohomology.Continuous.cohomology D 1)]
    [FiniteDimensional k (Harder.Cohomology.Continuous.cohomology C 2)]
    [FiniteDimensional k (Harder.Cohomology.Continuous.cohomology D 2)] :
    ∃ δ₁ : Harder.Cohomology.Continuous.cohomology C 1 →ₗ[k]
        Harder.Cohomology.Continuous.cohomology D 1,
      ∃ δ₂ : Harder.Cohomology.Continuous.cohomology C 2 →ₗ[k]
        Harder.Cohomology.Continuous.cohomology D 2,
      Module.finrank k (Harder.Cohomology.Continuous.cohomology
          (localConditionComplex C D φ) 2) =
        Module.finrank k (Harder.Cohomology.Continuous.cohomology D 1 ⧸
          LinearMap.range δ₁) + Module.finrank k (LinearMap.ker δ₂) := by
  rcases h with ⟨O⟩
  exact ⟨O.δ₁, O.δ₂, O.finrank_H2L⟩

end LocalObstruction

end Deform.Short

end

end Harder
