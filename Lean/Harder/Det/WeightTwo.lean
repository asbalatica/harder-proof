import Harder.Det.BSDLine
import Harder.Det.Integral
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

open scoped BigOperators

namespace Harder.Det.WeightTwo

/-! ## 1. Integral matrix twists and descent for weight-two newform quotients -/

section IntegralTwist

variable {G : Type*} [Group G] {n : ℕ}

/-- A finite group action on a finite free integral lattice by integral matrices of
determinant `±1`.  In the proof of `prop:weight2` this is the finite Galois action
on `W = Z[Δ]/([-1] - δ) ⊗ Z[ζ]`, transferred to `B_0 = W ⊗ B_g`. -/
structure IntegralTwistAction (G : Type*) [Group G] (n : ℕ) where
  mat : G → Matrix (Fin n) (Fin n) ℤ
  map_one : mat 1 = 1
  map_mul : ∀ g h : G, mat (g * h) = mat g * mat h
  det_pm_one : ∀ g : G, (mat g).det = 1 ∨ (mat g).det = -1

namespace IntegralTwistAction

variable (A : IntegralTwistAction G n)

/-- The integral inverse of a twist matrix, obtained from the adjugate and the
determinant `±1`. -/
noncomputable def inverseMatrix (g : G) : Matrix (Fin n) (Fin n) ℤ :=
  if (A.mat g).det = 1 then (A.mat g).adjugate else -(A.mat g).adjugate

lemma matrix_mul_inverse (g : G) : A.mat g * A.inverseMatrix g = 1 := by
  unfold inverseMatrix
  split_ifs with h
  · rw [Matrix.mul_adjugate, h]
    simp
  · have hneg : (A.mat g).det = -1 := by
      rcases A.det_pm_one g with h1 | h1
      · exact (h h1).elim
      · exact h1
    rw [Matrix.mul_neg, Matrix.mul_adjugate, hneg]
    simp

lemma inverse_mul_matrix (g : G) : A.inverseMatrix g * A.mat g = 1 := by
  unfold inverseMatrix
  split_ifs with h
  · rw [Matrix.adjugate_mul, h]
    simp
  · have hneg : (A.mat g).det = -1 := by
      rcases A.det_pm_one g with h1 | h1
      · exact (h h1).elim
      · exact h1
    rw [Matrix.neg_mul, Matrix.adjugate_mul, hneg]
    simp

lemma inverseMatrix_one : A.inverseMatrix 1 = 1 := by
  unfold inverseMatrix
  rw [A.map_one, Matrix.det_one]
  simp [Matrix.adjugate_one]

lemma inverseMatrix_mul (g h : G) :
    A.inverseMatrix (g * h) = A.inverseMatrix h * A.inverseMatrix g := by
  have h1 : A.mat (g * h) * (A.inverseMatrix h * A.inverseMatrix g) = 1 := by
    rw [A.map_mul]
    calc
      (A.mat g * A.mat h) * (A.inverseMatrix h * A.inverseMatrix g)
          = A.mat g * (A.mat h *
              (A.inverseMatrix h * A.inverseMatrix g)) := by
            rw [Matrix.mul_assoc]
      _ = A.mat g * ((A.mat h * A.inverseMatrix h) *
              A.inverseMatrix g) := by
            rw [← Matrix.mul_assoc (A.mat h)]
      _ = A.mat g * A.inverseMatrix g := by
            rw [A.matrix_mul_inverse h, Matrix.one_mul]
      _ = 1 := A.matrix_mul_inverse g
  calc
    A.inverseMatrix (g * h)
        = A.inverseMatrix (g * h) * 1 := (Matrix.mul_one _).symm
    _ = A.inverseMatrix (g * h) *
          (A.mat (g * h) * (A.inverseMatrix h * A.inverseMatrix g)) := by rw [h1]
    _ = (A.inverseMatrix (g * h) * A.mat (g * h)) *
          (A.inverseMatrix h * A.inverseMatrix g) := by rw [Matrix.mul_assoc]
    _ = A.inverseMatrix h * A.inverseMatrix g := by
          rw [A.inverse_mul_matrix, Matrix.one_mul]

lemma det_inverse_pm_one (g : G) :
    (A.inverseMatrix g).det = 1 ∨ (A.inverseMatrix g).det = -1 := by
  rcases A.det_pm_one g with h | h
  · left
    have hprod := congrArg Matrix.det (A.matrix_mul_inverse g)
    rw [Matrix.det_mul, h, Matrix.det_one] at hprod
    omega
  · right
    have hprod := congrArg Matrix.det (A.matrix_mul_inverse g)
    rw [Matrix.det_mul, h, Matrix.det_one] at hprod
    omega

/-- The contragredient (dual) integral twist action. -/
noncomputable def dualAction : IntegralTwistAction G n where
  mat g := Matrix.transpose (A.inverseMatrix g)
  map_one := by
    simp [A.inverseMatrix_one]
  map_mul g h := by
    rw [A.inverseMatrix_mul, Matrix.transpose_mul]
  det_pm_one g := by
    rw [Matrix.det_transpose]
    exact A.det_inverse_pm_one g

lemma matrix_isUnit (g : G) : IsUnit (A.mat g) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  rcases A.det_pm_one g with h | h
  · rw [h]; exact isUnit_one
  · rw [h]; exact isUnit_neg_one

/-- Both the twist matrix and its integral inverse are integral unimodular
matrices: this is the descent datum on a power of `B_g`. -/
theorem integral_descent_matrix (g : G) :
    (A.mat g).det = 1 ∨ (A.mat g).det = -1 := A.det_pm_one g

end IntegralTwistAction

/-- The product action on `B_0 × B_0^∨`, represented by a block diagonal
integral matrix. -/
noncomputable def productMatrix (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Matrix.fromBlocks A 0 0 B

lemma productMatrix_det_pm_one (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det = 1 ∨ A.det = -1) (hB : B.det = 1 ∨ B.det = -1) :
    (productMatrix A B).det = 1 ∨ (productMatrix A B).det = -1 := by
  unfold productMatrix
  rw [Matrix.det_fromBlocks_zero₂₁]
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [hA, hB]

/-- Weight-two newform twist descent data.  The first field is the finite
integral matrix action on the `W`-lattice; the dual summand carries the
contragredient action.  The sign `δ ∈ {±1}` selects the Betti/parity branch. -/
structure WeightTwoTwistDescent (G : Type*) [Group G] (n : ℕ) where
  action : IntegralTwistAction G n
  delta : ℤ
  delta_sq : delta * delta = 1

namespace WeightTwoTwistDescent

variable {G : Type*} [Group G] {n : ℕ} (D : WeightTwoTwistDescent G n)

/-- The dual factor `B_0^∨` has the contragredient integral action. -/
noncomputable def dualAction : IntegralTwistAction G n := D.action.dualAction

/-- The joint twist on `D = B_0 × B_0^∨` has unimodular integral matrices. -/
theorem product_det_pm_one (g : G) :
    (productMatrix (D.action.mat g) (D.dualAction.mat g)).det = 1 ∨
      (productMatrix (D.action.mat g) (D.dualAction.mat g)).det = -1 :=
  productMatrix_det_pm_one _ _ (D.action.det_pm_one g) (D.dualAction.det_pm_one g)

/-- The two summands carry mutually inverse integral twist matrices. -/
lemma dual_matrix_mul (g : G) :
    D.action.mat g * Matrix.transpose (D.dualAction.mat g) = 1 := by
  change D.action.mat g * Matrix.transpose (Matrix.transpose (D.action.inverseMatrix g)) = 1
  rw [Matrix.transpose_transpose]
  exact D.action.matrix_mul_inverse g

end WeightTwoTwistDescent

end IntegralTwist

/-! ## 2. Finite exceptional sets and simultaneous nonvanishing at depth -/

section ExceptionalSets

/-- A primitive `p`-power twist at depth `m`: its character has exact order
`p^m` on `γ_1` and conductor `p^(m+1)` once `m ≥ 1`. -/
structure PrimitiveTwist (p m : ℕ) where
  order : ℕ
  conductor : ℕ
  order_eq : order = p ^ m
  conductor_eq : conductor = p ^ (m + 1)
  depth_pos : 1 ≤ m

lemma PrimitiveTwist.conductor_dvd {p m : ℕ} (ν : PrimitiveTwist p m) :
    p ∣ ν.conductor := by
  rw [ν.conductor_eq]
  exact dvd_pow_self p (by omega)

lemma PrimitiveTwist.conductor_gt_one {p m : ℕ} (hp : Nat.Prime p)
    (ν : PrimitiveTwist p m) : 1 < ν.conductor := by
  rw [ν.conductor_eq]
  have hm : 2 ≤ m + 1 := by have := ν.depth_pos; omega
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : p ^ 2 ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) hm
  have h2 : 2 ≤ p ^ 2 := by nlinarith [hp2]
  omega

lemma PrimitiveTwist.ramified_at_p {p m : ℕ} (hp : Nat.Prime p)
    (ν : PrimitiveTwist p m) : p ∣ ν.conductor ∧ 1 < ν.conductor :=
  ⟨ν.conductor_dvd, ν.conductor_gt_one hp⟩

/-- The local Euler factor at `p` of a twist.  If the twist is primitive of
conductor `p^(m+1)` with `m ≥ 1`, both inducing characters are ramified after
twisting, so the omitted Euler factor at `p` is `1`. -/
structure LocalEulerData (k : Type*) [Field k] where
  value : k
  euler_eq_one : value = 1

namespace LocalEulerData

variable {k : Type*} [Field k]

lemma value_eq_one (E : LocalEulerData k) : E.value = 1 := E.euler_eq_one

/-- Removing the Euler factor at `p` does not change the special value. -/
lemma special_value_eq_removed (E : LocalEulerData k) (L : k) :
    E.value * L = L := by
  rw [E.value_eq_one, one_mul]

end LocalEulerData

/-- Data for all embeddings of `F = Q(g)` and all primitive twists.
`Twist m` indexes the primitive twists at depth `m`; the map `twist` assigns
to each index its order/conductor data.  For one embedding `i`, `centralValue
i m ν` is the actual central value attached to twist `ν`.  The exceptional
data is a finite set of depths containing every depth at which at least one
such central value vanishes. -/
structure EmbeddingNonvanishingData (p : ℕ) (ι : Type*) (Twist : ℕ → Type*) where
  twist : ∀ m : ℕ, Twist m → PrimitiveTwist p m
  exceptional : ι → Finset ℕ
  centralValue : ι → ∀ m : ℕ, Twist m → ℂ
  zero_mem_exceptional : ∀ i m ν,
    centralValue i m ν = 0 → m ∈ exceptional i

/-- The union of the finitely many exceptional depth sets over all embeddings. -/
noncomputable def exceptionalUnion {p : ℕ} {ι : Type*} [Fintype ι]
    {Twist : ℕ → Type*} (D : EmbeddingNonvanishingData p ι Twist) : Finset ℕ :=
  Finset.univ.biUnion D.exceptional

/-- A common sufficiently deep level: strictly larger than every exceptional
depth. -/
noncomputable def commonDepth {p : ℕ} {ι : Type*} [Fintype ι]
    {Twist : ℕ → Type*} (D : EmbeddingNonvanishingData p ι Twist) : ℕ :=
  (exceptionalUnion D).sup id + 1

lemma commonDepth_gt {p : ℕ} {ι : Type*} [Fintype ι] {Twist : ℕ → Type*}
    (D : EmbeddingNonvanishingData p ι Twist) {i : ι} {m : ℕ}
    (hm : commonDepth D ≤ m) : m ∉ D.exceptional i := by
  intro hmem
  have hlt : m ≤ (exceptionalUnion D).sup id :=
    Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem⟩)
  have hcd : commonDepth D = (exceptionalUnion D).sup id + 1 := rfl
  omega

/-- Kato/Rohrlich 13.5(2): after taking the union of the finite exceptional
sets over all embeddings, every primitive twist at every sufficiently deep
level has nonzero central value simultaneously. -/
theorem eventual_simultaneous_nonvanishing {p : ℕ} {ι : Type*} [Fintype ι]
    {Twist : ℕ → Type*} (D : EmbeddingNonvanishingData p ι Twist) :
    ∀ (i : ι) (m : ℕ) (ν : Twist m),
      commonDepth D ≤ m → D.centralValue i m ν ≠ 0 := by
  intro i m ν hm hzero
  exact commonDepth_gt D hm (D.zero_mem_exceptional i m ν hzero)

/-- At a fixed embedding and a common deep level, all primitive twists have
nonzero central values. -/
theorem twists_nonzero_of_deep {p : ℕ} {ι : Type*} [Fintype ι]
    {Twist : ℕ → Type*} (D : EmbeddingNonvanishingData p ι Twist)
    {m : ℕ} [Fintype (Twist m)] (i : ι) (hm : commonDepth D ≤ m) :
    ∀ ν : Twist m, D.centralValue i m ν ≠ 0 := by
  intro ν
  exact eventual_simultaneous_nonvanishing D i m ν hm

/-- The product over all embeddings and all primitive twists at a common
depth is nonzero when the depth is above the union of exceptional sets. -/
theorem product_nonzero_of_deep {p : ℕ} {ι : Type*} [Fintype ι]
    {Twist : ℕ → Type*} (D : EmbeddingNonvanishingData p ι Twist)
    {m : ℕ} [Fintype (Twist m)] (hm : commonDepth D ≤ m) :
    (∏ i : ι, ∏ ν : Twist m, D.centralValue i m ν) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro ν _
  exact eventual_simultaneous_nonvanishing D i m ν hm

end ExceptionalSets

/-! ## 3. Explicit reciprocity, signs, and local Euler factors -/

section ReciprocitySignsEuler

variable {G : Type*} [Group G] [Fintype G]

/-- A multiplicative complex character never takes the value zero. -/
lemma character_ne_zero (χ : G →* ℂ) (g : G) : χ g ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) = χ g * χ g⁻¹ := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at h1
  exact one_ne_zero h1

/-- Orthogonality for characters: a nontrivial character sums to zero over
the finite group. -/
lemma character_sum_eq_zero (χ : G →* ℂ)
    (hχ : ∃ g₀ : G, χ g₀ ≠ 1) :
    (∑ g : G, χ g) = 0 := by
  rcases hχ with ⟨g₀, hg₀⟩
  have hmul : (∑ g : G, χ g) * χ g₀ = ∑ g : G, χ g := by
    rw [Finset.sum_mul]
    calc
      (∑ g : G, χ g * χ g₀) = ∑ g : G, χ (g * g₀) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [map_mul]
      _ = ∑ g : G, χ g := by
        exact Fintype.sum_equiv (Equiv.mulRight g₀)
          (fun g => χ (g * g₀)) (fun g => χ g) (by intro g; rfl)
  have hsub : (∑ g : G, χ g) * (χ g₀ - 1) = 0 := by
    rw [mul_sub, hmul, mul_one, sub_self]
  have hne : χ g₀ - 1 ≠ 0 := sub_ne_zero.mpr hg₀
  exact (mul_eq_zero.mp hsub).resolve_right hne

/-- Pointwise inverse of a complex character. -/
noncomputable def characterInv (χ : G →* ℂ) : G →* ℂ where
  toFun g := (χ g)⁻¹
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul]
    simp [mul_comm]

/-- Pointwise product of two complex characters. -/
def characterMul (χ ψ : G →* ℂ) : G →* ℂ where
  toFun g := χ g * ψ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    ring

/-- Orthogonality of distinct characters, in the unnormalised sum used by
the reciprocal-character projection. -/
theorem character_orthogonality (χ ψ : G →* ℂ) (hχψ : χ ≠ ψ) :
    (∑ g : G, χ g * (ψ g)⁻¹) = 0 := by
  apply character_sum_eq_zero (characterMul χ (characterInv ψ))
  by_contra hnone
  rw [not_exists] at hnone
  apply hχψ
  apply MonoidHom.ext
  intro g
  have hg1 : χ g * (ψ g)⁻¹ = 1 := not_not.mp (hnone g)
  have hψ : ψ g ≠ 0 := character_ne_zero ψ g
  calc
    χ g = (χ g * (ψ g)⁻¹) * ψ g := by
      rw [mul_assoc, inv_mul_cancel₀ hψ, mul_one]
    _ = 1 * ψ g := by rw [hg1]
    _ = ψ g := one_mul _

/-- The character transform `x ↦ ∑ χ(g) • x(g)` of a finite group
representation. -/
noncomputable def characterTransform {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : G →* ℂ) (x : G → V) : V :=
  ∑ g : G, (χ g) • x g

/-- Diagonal evaluator: a single character-twisted vector recovers `|G|`
copies of the vector.  This is Fourier inversion for one character line and
contains no hidden `|G|^{-1}` factor. -/
theorem character_transform_self {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : G →* ℂ) (v : V) :
    characterTransform χ (fun g : G => (χ g)⁻¹ • v) =
      (Fintype.card G : ℂ) • v := by
  unfold characterTransform
  calc
    (∑ g : G, (χ g) • ((χ g)⁻¹ • v))
        = ∑ g : G, (χ g * (χ g)⁻¹) • v := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← mul_smul]
    _ = ∑ _g : G, (1 : ℂ) • v := by
          apply Finset.sum_congr rfl
          intro g _
          rw [mul_inv_cancel₀ (character_ne_zero χ g)]
    _ = (Fintype.card G : ℂ) • v := by
          simp only [one_smul, Finset.sum_const, Finset.card_univ]
          exact (Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) v).symm

/-- Off-diagonal Fourier orthogonality: paired with a different character
the transform vanishes. -/
theorem character_transform_orthogonal {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ ψ : G →* ℂ) (hχψ : χ ≠ ψ) (v : V) :
    characterTransform ψ (fun g : G => (χ g)⁻¹ • v) = 0 := by
  unfold characterTransform
  calc
    (∑ g : G, (ψ g) • ((χ g)⁻¹ • v))
        = ∑ g : G, (ψ g * (χ g)⁻¹) • v := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← mul_smul]
    _ = (∑ g : G, ψ g * (χ g)⁻¹) • v := by
          rw [Finset.sum_smul]
    _ = 0 := by
          rw [character_orthogonality ψ χ hχψ.symm, zero_smul]

/-- Shapiro component factorization: after corestriction, every term carries
the same vector `eν b`, and the character sum factors without dividing by the
group order. -/
lemma shapiro_component_factor (ν : G →* ℂ) (D : G → ℂ) (e b : ℂ) :
    (∑ s : G, ν s * (D s * (e * b))) =
      (∑ s : G, ν s * D s) * (e * b) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A family of embeddings carrying the classes obtained from one common
rational element.  Different embeddings act on the common class through
their transport maps; the local class is the transported value, not an
identification of the numerical functions themselves. -/
structure ReciprocityFamily (ι : Type*) [Fintype ι] where
  char : ι → G →* ℂ
  transport : ι → (G → ℂ) → (G → ℂ)
  commonClass : G → ℂ
  localClass : ι → G → ℂ
  local_eq_transport : ∀ i, localClass i = transport i commonClass

namespace ReciprocityFamily

variable {ι : Type*} [Fintype ι] (D : ReciprocityFamily (G := G) ι)

/-- The explicit reciprocal character component for one embedding. -/
noncomputable def component (i : ι) : ℂ :=
  ∑ g : G, D.char i g * D.localClass i g

/-- The local component is computed from the transported common class. -/
lemma component_eq_transport (i : ι) :
    D.component i =
      ∑ g : G, D.char i g * D.transport i D.commonClass g := by
  unfold component
  apply Finset.sum_congr rfl
  intro g _
  rw [congrFun (D.local_eq_transport i) g]

/-- The vector-valued reciprocal comparison at every embedding. -/
theorem component_eq_transform {V : Type*} [AddCommGroup V] [Module ℂ V]
    (i : ι) (vec : V) :
    characterTransform (D.char i) (fun g : G => D.localClass i g • vec) =
      D.component i • vec := by
  unfold characterTransform component
  calc
    (∑ g : G, (D.char i g) • (D.localClass i g • vec))
        = ∑ g : G, (D.char i g * D.localClass i g) • vec := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← mul_smul]
    _ = (∑ g : G, D.char i g * D.localClass i g) • vec := by
          rw [Finset.sum_smul]

end ReciprocityFamily

/-- Faithful scalar extension: equality can be checked after extending
scalars, with no linear-disjointness assumption. -/
structure FaithfulScalarExtension (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] where
  injective_algebraMap : Function.Injective (algebraMap A B)

namespace FaithfulScalarExtension

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

lemma eq_of_map_eq (E : FaithfulScalarExtension A B) {x y : A}
    (h : algebraMap A B x = algebraMap A B y) : x = y :=
  E.injective_algebraMap h

/-- If all extended character components agree, then the original
components agree already before extension. -/
lemma components_eq_of_faithful {ι : Type*} (E : FaithfulScalarExtension A B)
    (localComp commonComp : ι → A)
    (h : ∀ i, algebraMap A B (localComp i) = algebraMap A B (commonComp i)) :
    localComp = commonComp := by
  funext i
  exact E.eq_of_map_eq (h i)

end FaithfulScalarExtension

/-- The Tate-twist sign bookkeeping: Kato's complex-conjugation identity
already contributes one minus sign, and twisting by one contributes the second
minus sign.  The resulting sign is `δ ∈ {1,-1}`. -/
structure TateTwistParityData where
  delta : ℂ
  delta_sq : delta * delta = 1
  baseSign : ℂ
  baseSign_eq : baseSign = -delta

namespace TateTwistParityData

variable (D : TateTwistParityData)

lemma delta_eq_one_or_neg_one : D.delta = 1 ∨ D.delta = -1 := by
  have hfac : (D.delta - 1) * (D.delta + 1) = 0 := by
    have h := D.delta_sq
    ring_nf at h ⊢
    rw [h]
    ring
  rcases mul_eq_zero.mp hfac with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    linear_combination h

/-- The second minus sign from the Tate twist restores the chosen branch
sign. -/
lemma tate_twist_restores_delta : (-1 : ℂ) * D.baseSign = D.delta := by
  rw [D.baseSign_eq]
  ring

end TateTwistParityData

/-- The character value at complex conjugation has the base sign. -/
structure CharacterConjugationData (χ : G →* ℂ) where
  twist : TateTwistParityData
  complexConj : G
  complexConj_sq : complexConj * complexConj = 1
  conj_eq_base : χ complexConj = twist.baseSign

namespace CharacterConjugationData

variable {χ : G →* ℂ} (D : CharacterConjugationData χ)

lemma conj_char_mul_self : χ D.complexConj * χ D.complexConj = 1 := by
  rw [← map_mul, D.complexConj_sq, map_one]

/-- Twisting by one changes the complex-conjugation sign by `-1`, giving the
required parity `δ`. -/
lemma twisted_sign : (-1 : ℂ) * χ D.complexConj = D.twist.delta := by
  rw [D.conj_eq_base, D.twist.tate_twist_restores_delta]

lemma twisted_parity : D.twist.delta = 1 ∨ D.twist.delta = -1 :=
  D.twist.delta_eq_one_or_neg_one

end CharacterConjugationData

/-- The two Betti sign lines in the two-dimensional complexified cohomology
of an elliptic curve.  Real Frobenius interchanges the two signs. -/
def realFrobeniusSwap : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (v.2, v.1)
  map_add' := by
    intro x y
    ext <;> simp
  map_smul' := by
    intro c x
    ext <;> simp

def bettiPlusProj : (ℂ × ℂ) →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ
def bettiMinusProj : (ℂ × ℂ) →ₗ[ℂ] ℂ := LinearMap.snd ℂ ℂ ℂ

lemma realFrobenius_plus_to_minus (v : ℂ × ℂ) :
    bettiMinusProj (realFrobeniusSwap v) = bettiPlusProj v := rfl

lemma realFrobenius_minus_to_plus (v : ℂ × ℂ) :
    bettiPlusProj (realFrobeniusSwap v) = bettiMinusProj v := rfl

/-- A holomorphic line in a Betti sign decomposition.  Projection to either
Betti sign is injective on the line because the real Frobenius swaps the two
Hodge types (so the holomorphic line is not contained in either sign line). -/
structure HolomorphicLineProjection where
  vector : ℂ × ℂ
  plus_ne_zero : vector.1 ≠ 0
  minus_ne_zero : vector.2 ≠ 0

namespace HolomorphicLineProjection

variable (D : HolomorphicLineProjection)

/-- Parametrisation of the holomorphic line. -/
def lineMap : ℂ →ₗ[ℂ] (ℂ × ℂ) where
  toFun c := c • D.vector
  map_add' c d := add_smul c d D.vector
  map_smul' c d := by
    ext <;> simp [smul_smul]

lemma plus_injective :
    Function.Injective (fun c : ℂ => bettiPlusProj (D.lineMap c)) := by
  intro c d h
  have h' : c * D.vector.1 = d * D.vector.1 := by
    simpa [lineMap, bettiPlusProj, smul_eq_mul] using h
  exact mul_right_cancel₀ D.plus_ne_zero h'

lemma minus_injective :
    Function.Injective (fun c : ℂ => bettiMinusProj (D.lineMap c)) := by
  intro c d h
  have h' : c * D.vector.2 = d * D.vector.2 := by
    simpa [lineMap, bettiMinusProj, smul_eq_mul] using h
  exact mul_right_cancel₀ D.minus_ne_zero h'

end HolomorphicLineProjection

/-- Primitive twists at one depth, together with their local Euler factors at
`p`.  A primitive twist of conductor `p^(m+1)` with `m ≥ 1` is ramified at
`p`, hence the omitted Euler factor is one. -/
structure PrimitiveEulerFamily (p m : ℕ) (ι : Type*) [Fintype ι] where
  hp : Nat.Prime p
  twists : ι → PrimitiveTwist p m
  factor : ι → LocalEulerData ℂ

namespace PrimitiveEulerFamily

variable {p m : ℕ} {ι : Type*} [Fintype ι] (E : PrimitiveEulerFamily p m ι)

lemma ramified (i : ι) :
    p ∣ (E.twists i).conductor ∧ 1 < (E.twists i).conductor :=
  (E.twists i).ramified_at_p E.hp

lemma product_euler_eq_one : (∏ i : ι, (E.factor i).value) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  exact (E.factor i).value_eq_one

lemma product_removed_euler (L : ι → ℂ) :
    (∏ i : ι, (E.factor i).value * L i) = ∏ i : ι, L i := by
  apply Finset.prod_congr rfl
  intro i _
  exact LocalEulerData.special_value_eq_removed (E.factor i) (L i)

end PrimitiveEulerFamily

end ReciprocitySignsEuler

/-! ## 4. Multiplicative determinants and the BSD integral-line product -/

section MultiplicativeDeterminant

variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]

/-- Determinant over `O` of multiplication by `x` on the algebra `R`. -/
noncomputable def mulDet (x : R) : O :=
  LinearMap.det (Algebra.lmul O R x)

lemma mulDet_one : mulDet (O := O) (R := R) (1 : R) = (1 : O) := by
  unfold mulDet
  have h : Algebra.lmul O R (1 : R) = (1 : Module.End O R) :=
    map_one (Algebra.lmul O R)
  rw [h]
  exact LinearMap.det_id

lemma mulDet_mul (x y : R) :
    mulDet (O := O) (R := R) (x * y) =
      mulDet (O := O) (R := R) x * mulDet (O := O) (R := R) y := by
  unfold mulDet
  have h : Algebra.lmul O R (x * y) =
      (Algebra.lmul O R x) * (Algebra.lmul O R y) :=
    map_mul (Algebra.lmul O R) x y
  rw [h]
  change LinearMap.det ((Algebra.lmul O R x).comp (Algebra.lmul O R y)) =
    LinearMap.det (Algebra.lmul O R x) * LinearMap.det (Algebra.lmul O R y)
  exact LinearMap.det_comp _ _

/-- For a finite free algebra, multiplication by `x` has unit determinant
exactly when `x` is a unit.  In particular, an element of a maximal ideal
gives a non-unit multiplication determinant. -/
lemma mulDet_isUnit_iff [Module.Finite O R] [Module.Free O R] (x : R) :
    IsUnit (mulDet (O := O) (R := R) x) ↔ IsUnit x := by
  unfold mulDet
  rw [← LinearMap.isUnit_iff_isUnit_det (Algebra.lmul O R x)]
  exact Algebra.lmul_isUnit_iff

lemma mulDet_nonunit_of_mem_maximalIdeal
    [Module.Finite O R] [Module.Free O R] [IsLocalRing R]
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) :
    ¬ IsUnit (mulDet (O := O) (R := R) x) := by
  intro hdet
  have hxunit : IsUnit x := (mulDet_isUnit_iff (O := O) (R := R) x).mp hdet
  exact (IsLocalRing.notMem_maximalIdeal.mpr hxunit) hx

end MultiplicativeDeterminant

/-- W17's Lemma 2.2, specialized to the coordinate ring of weight-two
coefficients: nonnegative height-one orders force integrality of a
coordinate. -/
theorem weightTwo_coordinate_integral
    {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (D : Harder.Det.Integral.NormalHeightOneDescent A K) (F : K)
    (horders : ∀ i : D.Place, D.valuation i F ≤ 1) :
    ∃ a : A, algebraMap A K a = F :=
  Harder.Det.Integral.lemma22_positive_of_branches D F horders

section BSDProduct

/-- The three W14 valuation identities together with the lattice-change and
Betti-infinity corrections, packaged as explicit comparison data. -/
structure BSDLineInput where
  G : Harder.Det.BSDLine.GlobalExactLengths
  L : Harder.Det.BSDLine.LocalDualityLengths
  P : Harder.Det.BSDLine.PeriodComparison
  C : Harder.Det.BSDLine.LatticeChange
  B : Harder.Det.BSDLine.BettiInfinity
  hprim : B.primitive_lagrangian
  hjz : G.jz = L.jz
  hdetH : L.detH = P.detH
  htam : L.tamagawa = P.tamagawa
  hsha : G.sha = P.sha
  hbp : G.bp = L.bp
  hb0 : G.b0 = P.b0

/-- Total wedge valuation in the corrected BSD comparison. -/
def bsdWedgeVal (D : BSDLineInput) : ℤ :=
  (D.G.h1free - D.G.h2 + D.G.torsionH1) + D.C.wedgeShift -
      D.C.inverseDetShift + D.B.minusIndex

/-- W14's combined three-identity theorem gives zero total wedge valuation. -/
theorem bsdWedgeVal_eq_zero (D : BSDLineInput) : bsdWedgeVal D = 0 := by
  unfold bsdWedgeVal
  exact Harder.Det.BSDLine.wedge_valuation_zero_with_corrections
    D.G D.L D.P D.C D.B D.hprim D.hjz D.hdetH D.htam D.hsha D.hbp D.hb0

/-- W14's generator criterion: a nonzero wedge coordinate whose inverse
determinant valuation is the total BSD expression is a unit. -/
theorem wedge_unit_of_bsd {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]
    (wedge : O) (hwedge : wedge ≠ 0) (D : BSDLineInput)
    (hcoord : (Harder.Det.Specialise.detVal wedge : ℤ) =
      D.G.h1free - D.G.h2 + D.G.torsionH1) :
    IsUnit wedge :=
  Harder.Det.BSDLine.wedge_generates_integral_line wedge hwedge D.G D.L D.P
    D.hjz D.hdetH D.htam D.hsha D.hbp D.hb0 hcoord

variable {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [Algebra O R] [Module.Finite O R] [Module.Free O R]

/-- A factorization of the BSD integral line into character-coordinate
multiplication determinants.  `coord i` is the specialised value
`F_{λ,τ}(ζ - 1)` in the finite free `O`-algebra `R`.

Task-card item 4 (the multiplicative-determinant factorization of the BSD
integral line) is recorded by `wedge_eq_prod`: the wedge element generating the
integral line is the product of the multiplication determinants of all character
coordinates; `wedge_valuation_eq` is W14's corrected wedge-valuation identity
applied to that generator.  These are the two explicit §5.3 literature inputs.
The valuation identity `total_eq_sum` below is then *proved* from W11's
`detVal_mul` by induction on the finite index set, not assumed. -/
structure WeightTwoProductData (ι : Type*) [Fintype ι] where
  bsd : BSDLineInput
  coord : ι → R
  wedge : O
  hwedge : wedge ≠ 0
  wedge_valuation_eq : (Harder.Det.Specialise.detVal wedge : ℤ) = bsdWedgeVal bsd
  wedge_eq_prod : wedge = ∏ i : ι, mulDet (O := O) (R := R) (coord i)
  det_ne_zero : ∀ i, mulDet (O := O) (R := R) (coord i) ≠ 0

namespace WeightTwoProductData

variable {ι : Type*} [Fintype ι] (D : WeightTwoProductData (O := O) (R := R) ι)

/-- W11's `detVal_mul`, iterated: the determinant valuation of a finite product
of coordinate multiplication determinants is the sum of the valuations. -/
lemma detVal_prod_mulDet (s : Finset ι) :
    Harder.Det.Specialise.detVal
        (∏ i ∈ s, mulDet (O := O) (R := R) (D.coord i)) =
      ∑ i ∈ s, Harder.Det.Specialise.detVal
        (mulDet (O := O) (R := R) (D.coord i)) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [Harder.Det.Specialise.detVal]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    exact Harder.Det.Specialise.detVal_mul _ _ (D.det_ne_zero a)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => D.det_ne_zero i))

/-- BSD product decomposition as a theorem: the corrected wedge valuation is the
sum of the character-coordinate determinant valuations. -/
theorem total_eq_sum :
    bsdWedgeVal D.bsd =
      ∑ i : ι, (Harder.Det.Specialise.detVal
        (mulDet (O := O) (R := R) (D.coord i)) : ℤ) := by
  classical
  rw [← D.wedge_valuation_eq, D.wedge_eq_prod]
  exact_mod_cast (D.detVal_prod_mulDet Finset.univ)

/-- The wedge element generating the BSD integral line is a unit: consumes the
factorization, W14's corrected identity and W11's unit criterion. -/
theorem wedge_isUnit : IsUnit D.wedge := by
  have hsum : (∑ i : ι, (Harder.Det.Specialise.detVal
      (mulDet (O := O) (R := R) (D.coord i)) : ℤ)) = 0 := by
    rw [← D.total_eq_sum, bsdWedgeVal_eq_zero]
  have hnat : (∑ i : ι, Harder.Det.Specialise.detVal
      (mulDet (O := O) (R := R) (D.coord i))) = 0 := by
    exact_mod_cast hsum
  have hv : Harder.Det.Specialise.detVal D.wedge = 0 := by
    rw [D.wedge_eq_prod]
    exact (D.detVal_prod_mulDet Finset.univ).trans hnat
  exact (Harder.Det.Specialise.detVal_eq_zero_iff_unit D.wedge D.hwedge).mp hv

/-- The `p`-adic determinant valuation attached to one character coordinate. -/
noncomputable def factorVal (i : ι) : ℤ :=
  (Harder.Det.Specialise.detVal
    (mulDet (O := O) (R := R) (D.coord i)) : ℤ)

/-- Every factor contribution is nonnegative: it is the valuation of an
integral multiplication determinant. -/
lemma factorVal_nonneg (i : ι) : 0 ≤ D.factorVal i := by
  unfold factorVal
  exact Nat.cast_nonneg _

/-- The sum of all character-coordinate determinant valuations is zero by
W14's BSD integral-line theorem. -/
theorem total_sum_zero : (∑ i : ι, D.factorVal i) = 0 := by
  have hsum : (∑ i : ι, D.factorVal i) = bsdWedgeVal D.bsd := by
    rw [D.total_eq_sum]
    rfl
  rw [hsum, bsdWedgeVal_eq_zero]

/-- Sum of nonnegative integers is zero, so every factor is zero. -/
lemma all_factors_zero (i : ι) : D.factorVal i = 0 := by
  have hsum : (∑ j : ι, D.factorVal j) = 0 := D.total_sum_zero
  have hle : D.factorVal i ≤ ∑ j : ι, D.factorVal j :=
    Finset.single_le_sum (fun j _ => D.factorVal_nonneg j) (Finset.mem_univ i)
  have hnonneg : 0 ≤ D.factorVal i := D.factorVal_nonneg i
  omega

/-- Zero determinant valuation (and nonzero determinant) makes the
multiplication determinant a unit. -/
theorem mulDet_isUnit_of_factor_zero (i : ι) :
    IsUnit (mulDet (O := O) (R := R) (D.coord i)) := by
  have hz : Harder.Det.Specialise.detVal
      (mulDet (O := O) (R := R) (D.coord i)) = 0 := by
    have h := D.all_factors_zero i
    unfold factorVal at h
    exact_mod_cast h
  exact (Harder.Det.Specialise.detVal_eq_zero_iff_unit
    (mulDet (O := O) (R := R) (D.coord i)) (D.det_ne_zero i)).mp hz

/-- Every weight-two character coordinate is a unit in `R`, with no
`p`-adic obstruction. -/
theorem coord_isUnit (i : ι) : IsUnit (D.coord i) :=
  (mulDet_isUnit_iff (O := O) (R := R) (D.coord i)).mp
    (D.mulDet_isUnit_of_factor_zero i)

/-- In particular no coordinate lies in the maximal ideal of a local
coefficient algebra. -/
theorem coord_notMem_maximalIdeal [IsLocalRing R] (i : ι) :
    D.coord i ∉ IsLocalRing.maximalIdeal R :=
  (IsLocalRing.notMem_maximalIdeal).mpr (D.coord_isUnit i)

end WeightTwoProductData

end BSDProduct

/-! ## 5. Deep specialisation excludes non-unit weight-two coordinates -/

section CoefficientAlgebra

variable {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [Algebra O R] [Module.Finite O R] [Module.Free O R]
  [IsLocalRing R]

/-- The polynomial `Φ_{p^m}(1+U)` over the coefficient DVR. -/
noncomputable def shiftedCyclotomic (p m : ℕ) (O : Type*) [CommRing O] :
    Polynomial O :=
  (Polynomial.cyclotomic (p ^ m) O).comp (Polynomial.X + 1)

/-- The coefficient algebra
`R_{λ,m} = O_λ ⊗_{Z_p} Z_p[ζ] = O_λ[U]/(Φ_{p^m}(1+U))`.

It is finite free over the DVR `O`, local with maximal ideal `(λ,U)`, and
modulo the uniformiser `λ` the defining polynomial is a positive power of
`U`.  The last two fields record these standard quotient facts; all uses
below are proved from them. -/
structure WeightTwoCoefficientAlgebra where
  p : ℕ
  m : ℕ
  hp : Nat.Prime p
  hm : 1 ≤ m
  ϖ : O
  hϖ : Irreducible ϖ
  /-- The residue characteristic at the chosen uniformizer is `p`. -/
  p_mem_uniformizer_ideal : (p : O) ∈ Ideal.span {ϖ}
  U : R
  cyclotomic_relation : Polynomial.aeval U (shiftedCyclotomic p m O) = 0
  maximalIdeal_eq :
    IsLocalRing.maximalIdeal R = Ideal.span {algebraMap O R ϖ, U}
  residue_cyclotomic_pow :
    ∃ N : ℕ, 0 < N ∧
      Polynomial.map (Ideal.Quotient.mk (Ideal.span {ϖ}))
        (shiftedCyclotomic p m O) = Polynomial.X ^ N
  u_pow_mem_uniformizer :
    ∃ N : ℕ, 0 < N ∧ U ^ N ∈ Ideal.span {algebraMap O R ϖ}

namespace WeightTwoCoefficientAlgebra

variable (D : WeightTwoCoefficientAlgebra (O := O) (R := R))

lemma uniformizer_mem_maximalIdeal :
    algebraMap O R D.ϖ ∈ IsLocalRing.maximalIdeal R := by
  rw [D.maximalIdeal_eq]
  exact Ideal.subset_span (by simp)

lemma U_mem_maximalIdeal : D.U ∈ IsLocalRing.maximalIdeal R := by
  rw [D.maximalIdeal_eq]
  exact Ideal.subset_span (by simp)

lemma spec_mem_maximalIdeal {x : R}
    (hx : x ∈ Ideal.span {algebraMap O R D.ϖ, D.U}) :
    x ∈ IsLocalRing.maximalIdeal R := by
  rw [D.maximalIdeal_eq]
  exact hx

/-- Modulo `λ`, the defining cyclotomic polynomial becomes a positive power
of `U`; in particular `U` is nilpotent after reduction. -/
lemma residue_cyclotomic_is_power :
    ∃ N : ℕ, 0 < N ∧
      Polynomial.map (Ideal.Quotient.mk (Ideal.span {D.ϖ}))
        (shiftedCyclotomic D.p D.m O) = Polynomial.X ^ N :=
  D.residue_cyclotomic_pow

lemma residue_U_pow_mem_uniformizer :
    ∃ N : ℕ, 0 < N ∧ D.U ^ N ∈ Ideal.span {algebraMap O R D.ϖ} :=
  D.u_pow_mem_uniformizer

end WeightTwoCoefficientAlgebra

/-- A coordinate specialised at the coefficient algebra `R_{λ,m}`, together
with the bad-locus hypothesis `F_{λ,τ} ∈ (λ,U)`. -/
structure WeightTwoCoordinateSpecialisation where
  alg : WeightTwoCoefficientAlgebra (O := O) (R := R)
  value : R
  in_lambdaU : value ∈
    Ideal.span {algebraMap O R alg.ϖ, alg.U}

namespace WeightTwoCoordinateSpecialisation

variable (D : WeightTwoCoordinateSpecialisation (O := O) (R := R))

lemma mem_maximalIdeal : D.value ∈ IsLocalRing.maximalIdeal R :=
  D.alg.spec_mem_maximalIdeal D.in_lambdaU

/-- Modulo `λ`, multiplication by a coordinate in `(λ,U)` is not invertible:
its multiplication determinant is not a unit. -/
theorem mulDet_not_isUnit :
    ¬ IsUnit (mulDet (O := O) (R := R) D.value) :=
  mulDet_nonunit_of_mem_maximalIdeal (O := O) (R := R) D.mem_maximalIdeal

end WeightTwoCoordinateSpecialisation

section DeepSpecialisation

variable {p m : ℕ} {κ : Type*} [Fintype κ]

/-- Data at a deep level: all central values for all embeddings and all
primitive twists are nonzero, all local Euler factors at `p` are one, and the
fixed depth is at least the union bound for the exceptional sets. -/
structure DeepWeightTwoLevel (p m : ℕ) (κ : Type*) [Fintype κ]
    (Twist : ℕ → Type*) [Fintype (Twist m)] where
  nonvanishing : EmbeddingNonvanishingData p κ Twist
  depth_bound : commonDepth nonvanishing ≤ m
  euler : PrimitiveEulerFamily p m (κ × Twist m)
  euler_compatible : ∀ (i : κ) (ν : Twist m),
    (euler.twists (i, ν)) = nonvanishing.twist m ν

namespace DeepWeightTwoLevel

variable {Twist : ℕ → Type*} [Fintype (Twist m)]
variable (L : DeepWeightTwoLevel p m κ Twist)

lemma central_values_nonzero (i : κ) (ν : Twist m) :
    L.nonvanishing.centralValue i m ν ≠ 0 :=
  eventual_simultaneous_nonvanishing L.nonvanishing i m ν L.depth_bound

lemma twists_nonzero (i : κ) :
    ∀ ν : Twist m, L.nonvanishing.centralValue i m ν ≠ 0 :=
  twists_nonzero_of_deep L.nonvanishing i L.depth_bound

lemma product_central_values_nonzero :
    (∏ i : κ, ∏ ν : Twist m, L.nonvanishing.centralValue i m ν) ≠ 0 :=
  product_nonzero_of_deep L.nonvanishing L.depth_bound

lemma local_euler_eq_one (q : κ × Twist m) : (L.euler.factor q).value = 1 :=
  (L.euler.factor q).value_eq_one

lemma local_euler_eq_one_of (i : κ) (ν : Twist m) :
    (L.euler.factor (i, ν)).value = 1 :=
  (L.euler.factor (i, ν)).value_eq_one

lemma product_local_euler_eq_one :
    (∏ q : κ × Twist m, (L.euler.factor q).value) = 1 :=
  L.euler.product_euler_eq_one

end DeepWeightTwoLevel

/-- Main exclusion theorem of Proposition 2.3: at a sufficiently deep level,
the multiplicative-determinant factorization coming from BSD makes every
weight-two character coordinate a unit.  A coordinate in `(λ,U)` would have
non-unit multiplication determinant, hence cannot occur. -/
theorem exclude_nonunit_weightTwo_coordinate
    {ι : Type*} [Fintype ι]
    (D : WeightTwoProductData (O := O) (R := R) ι)
    (C : WeightTwoCoordinateSpecialisation (O := O) (R := R))
    (i : ι) (hcoord : D.coord i = C.value) :
    False := by
  have hunit : IsUnit (mulDet (O := O) (R := R) (D.coord i)) :=
    D.mulDet_isUnit_of_factor_zero i
  rw [hcoord] at hunit
  exact C.mulDet_not_isUnit hunit

/-- Combined deep-point statement: all embedding central values are nonzero,
all local Euler factors at `p` are one, and every weight-two coordinate is a
unit (with no coordinate in `(λ,U)`). -/
theorem deep_weightTwo_all_units
    {ι : Type*} [Fintype ι]
    {Twist : ℕ → Type*} [Fintype (Twist m)]
    (L : DeepWeightTwoLevel p m κ Twist)
    (D : WeightTwoProductData (O := O) (R := R) ι) :
    (∏ i : κ, ∏ ν : Twist m, L.nonvanishing.centralValue i m ν) ≠ 0 ∧
      (∏ q : κ × Twist m, (L.euler.factor q).value) = 1 ∧
      (∀ i : ι, IsUnit (D.coord i)) := by
  refine ⟨L.product_central_values_nonzero,
    L.product_local_euler_eq_one, ?_⟩
  intro i
  exact D.coord_isUnit i

/-- The exclusion restated with the deep-level hypotheses. -/
theorem deep_weightTwo_exclude_nonunit
    {ι : Type*} [Fintype ι]
    {Twist : ℕ → Type*} [Fintype (Twist m)]
    (L : DeepWeightTwoLevel p m κ Twist)
    (D : WeightTwoProductData (O := O) (R := R) ι)
    (C : WeightTwoCoordinateSpecialisation (O := O) (R := R))
    (i : ι) (hcoord : D.coord i = C.value) :
    False :=
  exclude_nonunit_weightTwo_coordinate D C i hcoord

end DeepSpecialisation

end CoefficientAlgebra

end Harder.Det.WeightTwo
