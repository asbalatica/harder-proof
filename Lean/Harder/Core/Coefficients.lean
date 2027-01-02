import Mathlib
import Mathlib.RingTheory.LocalRing.Length

/-!
# W01: integral coefficient rings, normalised valuations and length scaling

The coefficient ring is a complete DVR after a finite extension of the field of
coefficients.  We use mathlib's additive valuation on a discrete valuation ring,
normalised by `addVal ϖ = 1`, and record the ramification index of a finite
extension as the value of the normalised valuation of the larger ring on the
image of a uniformizer.  The valuation scaling and the length scaling under
base change are proved here as far as they are consequences of the pinned
mathlib API; the general base-change formula for the length of an arbitrary
torsion module is isolated as an explicit `Prop` parameter for downstream
tasks, not introduced as an axiom.
-/

namespace Harder

open Ideal
open scoped TensorProduct

/-! ## Normalised valuation -/

/-- The normalised valuation sends a uniformizer to `1 : ℕ∞`. -/
theorem normVal_uniformizer {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    (IsDiscreteValuationRing.addVal O) ϖ = (1 : ℕ∞) :=
  IsDiscreteValuationRing.addVal_uniformizer hϖ

/-- The valuation of a power of a uniformizer is its exponent. -/
theorem normVal_uniformizer_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    (IsDiscreteValuationRing.addVal O) (ϖ ^ n) = (n : ℕ∞) :=
  hϖ.addVal_pow n

theorem normVal_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    (IsDiscreteValuationRing.addVal O) 0 = (⊤ : ℕ∞) :=
  IsDiscreteValuationRing.addVal_zero

/-! ## Ramification index of a finite extension -/

/-- The ramification index of `O → L`, computed with the normalised valuation
    of `L` on the image of a uniformizer of `O`. -/
noncomputable def ramificationIndex (O L : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] [Algebra O L] : ℕ∞ :=
  (IsDiscreteValuationRing.addVal L)
    (algebraMap O L (Classical.choose (IsDiscreteValuationRing.exists_irreducible O)))

/-- The image of a unit has valuation zero. -/
theorem normVal_map_unit {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] [Algebra O L] (u : Oˣ) :
    (IsDiscreteValuationRing.addVal L) (algebraMap O L (u : O)) = 0 := by
  rw [IsDiscreteValuationRing.addVal_eq_zero_iff]
  exact u.isUnit.map (algebraMap O L)

/-- Associated elements have the same valuation after any coefficient map. -/
theorem normVal_map_associated {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] [Algebra O L] {a b : O} (h : Associated a b) :
    (IsDiscreteValuationRing.addVal L) (algebraMap O L a) =
      (IsDiscreteValuationRing.addVal L) (algebraMap O L b) := by
  rcases h with ⟨u, rfl⟩
  rw [map_mul, IsDiscreteValuationRing.addVal_mul, normVal_map_unit, add_zero]

/-- Valuation scaling in a finite extension:
    `v_L(ι x) = n • e`, where `v_O(x) = n` and `e` is the ramification index.
    The exponent `n` is finite because `x ≠ 0`. -/
theorem normVal_algebraMap_eq_nsmul_ramification
    {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing L] [IsDomain L] [IsDiscreteValuationRing L] [Algebra O L]
    (x : O) (hx : x ≠ 0) :
    ∃ n : ℕ, (IsDiscreteValuationRing.addVal O) x = (n : ℕ∞) ∧
      (IsDiscreteValuationRing.addVal L) (algebraMap O L x) =
        n • ramificationIndex O L := by
  let ϖ : O := Classical.choose (IsDiscreteValuationRing.exists_irreducible O)
  have hϖ : Irreducible ϖ :=
    Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible O)
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  refine ⟨n, ?_, ?_⟩
  · rw [hu, IsDiscreteValuationRing.addVal_def' u hϖ n]
  · rw [hu, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, normVal_map_unit, zero_add]
    rfl

theorem normVal_algebraMap_zero {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] [Algebra O L] :
    (IsDiscreteValuationRing.addVal L) (algebraMap O L (0 : O)) = (⊤ : ℕ∞) := by
  simp

/-- In an injective local extension of DVRs the chosen uniformizer maps to a
nonzero element, so the ramification index is finite (`≠ ⊤`). -/
theorem ramificationIndex_ne_top {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
    [Algebra O L] [FaithfulSMul O L] :
    ramificationIndex O L ≠ (⊤ : ℕ∞) := by
  unfold ramificationIndex
  intro htop
  rw [IsDiscreteValuationRing.addVal_eq_top_iff] at htop
  have hϖ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible O)
  apply hϖ.ne_zero
  apply FaithfulSMul.algebraMap_injective O L
  simpa using htop

/-- `v_O(ϖ) = 1` and `v_L(ι ϖ) = e`; the second equality is the definition of
    the ramification index, and the first shows it is normalised. -/
theorem ramificationIndex_eq_normVal_algebraMap_uniformizer
    {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing L] [IsDomain L] [IsDiscreteValuationRing L] [Algebra O L]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    (IsDiscreteValuationRing.addVal L) (algebraMap O L ϖ) =
      ramificationIndex O L := by
  apply normVal_map_associated
  exact IsDiscreteValuationRing.associated_of_irreducible (R := O) hϖ
    (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible O))

/-! ## Length of lattices and base change -/

/-- Length scaling under base change.  Kept as an explicit proposition so that
    downstream results carry a visible hypothesis instead of an axiom. -/
def LengthScaling (e : ℕ) (lO lL : ℕ∞) : Prop :=
  lL = e • lO

theorem lengthScaling_refl (l : ℕ∞) : LengthScaling 1 l l := by
  simp [LengthScaling]

theorem lengthScaling_ofNat (e n : ℕ) :
    LengthScaling e (n : ℕ∞) ((e * n : ℕ) : ℕ∞) := by
  simp [LengthScaling, nsmul_eq_mul]

/-- Length scaling commutes with additivity in exact sequences. -/
theorem lengthScaling_add {e : ℕ} {l₁ l₂ m₁ m₂ : ℕ∞}
    (h₁ : LengthScaling e l₁ m₁) (h₂ : LengthScaling e l₂ m₂) :
    LengthScaling e (l₁ + l₂) (m₁ + m₂) := by
  simp [LengthScaling] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- Under a surjective coefficient map (e.g. reduction modulo the maximal
    ideal) length does not change: this is the `e = 1` case of base change. -/
theorem length_restrictScalars_of_surjective
    {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower S R M] (h : Function.Surjective (algebraMap S R)) :
    Module.length S M = Module.length R M :=
  Module.length_eq_of_surjective h

/-- General length scaling under a flat local homomorphism of local rings:
`ℓ_B(B ⊗_A M) = ℓ_A(M) · ℓ_B(B / m_A B)`.  This is the module-theoretic
base-change formula behind `LengthScaling`, with the multiplier given by the
length of the residue quotient `B / m_A B`. -/
theorem length_scaling_baseChange_flat_local
    {A B M : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    [AddCommGroup M] [Module A M] :
    Module.length B (B ⊗[A] M) =
      Module.length A M *
        Module.length B
          (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) :=
  IsLocalRing.length_baseChange A B M

/-- The same base-change formula in the `LengthScaling` form when the residue
quotient has finite length `e`. -/
theorem lengthScaling_of_flat_local
    {A B M : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    [AddCommGroup M] [Module A M] (e : ℕ)
    (he : Module.length B
      (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) = e) :
    LengthScaling e (Module.length A M) (Module.length B (B ⊗[A] M)) := by
  unfold LengthScaling
  rw [length_scaling_baseChange_flat_local (A := A) (B := B) (M := M), he, nsmul_eq_mul]
  exact mul_comm _ _

/-- Length of the quotient by a power of a uniformizer, i.e. the length
    attached to the standard integral lattice. -/
theorem length_quotient_uniformizer_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    Module.length O (O ⧸ Ideal.span ({ϖ ^ n} : Set O)) = (n : ℕ∞) := by
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := O) n

/-- A concrete instance of the length-scaling relation: the standard lattice
    has length `n`, unchanged under the identity base change. -/
theorem lengthScaling_standard_lattice {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    LengthScaling 1 (Module.length O (O ⧸ Ideal.span ({ϖ ^ n} : Set O)))
      ((n : ℕ) : ℕ∞) := by
  rw [length_quotient_uniformizer_pow hϖ n]
  exact lengthScaling_refl _

/-- The arithmetic comparison used by the length argument at the wall:
    a positive critical length forces the strict inequality. -/
theorem wall_length_arith {ordLen locLen finiteLen dualLen critical : ℕ}
    (hK : finiteLen = critical + dualLen)
    (hC : ordLen + dualLen = finiteLen + locLen)
    (hL : 0 < critical) : locLen < ordLen := by
  omega

end Harder
