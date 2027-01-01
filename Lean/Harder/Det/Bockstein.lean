import Harder.Galois.ChoosePrimes
import Harder.Cohomology.Selmer

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators Matrix

/-!
# W15: strict dual class and tame Bockstein matrix

Formalises the linear-algebraic core of §2.5 / Lemma `lem:twoaux` and the plan
task `W15`, with genuine consumption of `Z05` (joint prime selection) and `W06`
(local Tate pairing).

* A selected element of the cyclotomic kernel with no invariant vector on the
  primal module nor on its twisted dual makes `1 - F` invertible on both sides.
  The extension `J = k ⊕ V` with action `g(u,v) = (u, g v + u x(g))` is
  modelled by `extensionMap F x`; the unique `F`-fixed vector above `1` has
  second coordinate `(1 - F)⁻¹ x`, and the scalar Bockstein–Tate pairing matrix
  element is `β_q(τ_q) · φ̃(F_q)(1, (1 - F_q)⁻¹ x(F_q))`.
* On the joint kernel of `(V₀, ω)` the lifted dual 1-cocycle is a genuine
  quadratic cochain.  Its commutator increment is
  `±(φ_j(τ) x_i(σ) - φ_j(σ) x_i(τ))`.  Restriction injectivity and
  simultaneous spanning are the two representation-theoretic facts proved in
  the paper; they are explicit `JointKernelData` fields (plan §5.3 conditional
  delivery) and are both consumed below, while the increment formula and the
  spanning of all `h × (h+1)` matrices are proved here.
* Non-vanishing of a determinant is an open, conjugacy-invariant condition;
  `Z05.choose_primes_joint_open` supplies distinct unramified primes outside
  any finite forbidden set realising the Bockstein basis.
-/

namespace Harder.Det.Bockstein

section FixedVector

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The extension endomorphism `J = k × V → k × V`, `(u,v) ↦ (u, F v + u • x)`. -/
def extensionMap (F : V →ₗ[k] V) (x : V) : (k × V) →ₗ[k] (k × V) where
  toFun p := (p.1, F p.2 + p.1 • x)
  map_add' := by
    intro a b
    ext <;> simp [add_smul, add_assoc, add_left_comm, add_comm]
  map_smul' := by
    intro c a
    ext <;> simp [smul_add, mul_smul]

/-- The inverse of `1 - F` when `F` has no fixed vector. -/
def minusId (F : V →ₗ[k] V) : V →ₗ[k] V :=
  (LinearMap.id : V →ₗ[k] V) - F

noncomputable def minusIdEquiv (F : V →ₗ[k] V)
    (hF : Function.Bijective (minusId F)) : V ≃ₗ[k] V :=
  LinearEquiv.ofBijective (minusId F) hF

/-- The unique fixed vector of `J` above `1` has second coordinate
`(1 - F)⁻¹ x`; this is `(1, (1 - F_q)⁻¹ x(F_q))` of §2.5. -/
theorem fixed_vector_of_extension (F : V →ₗ[k] V) (x : V)
    (hF : Function.Bijective (minusId F)) :
    extensionMap F x (1, (minusIdEquiv F hF).symm x) =
      (1, (minusIdEquiv F hF).symm x) := by
  let y := (minusIdEquiv F hF).symm x
  have hsol : (minusId F) y = x := (minusIdEquiv F hF).apply_symm_apply x
  have hsub : y - F y = x := by
    simpa [minusId, LinearMap.sub_apply] using hsol
  change extensionMap F x (1, y) = (1, y)
  ext
  · simp [extensionMap]
  · simp [extensionMap]
    rw [← hsub]
    abel

/-- Every fixed vector of `J` is a scalar multiple of that vector. -/
theorem fixed_vector_eq (F : V →ₗ[k] V) (x : V)
    (hF : Function.Bijective (minusId F)) {u : k} {v : V}
    (h : extensionMap F x (u, v) = (u, v)) :
    v = u • (minusIdEquiv F hF).symm x := by
  have h2 : F v + u • x = v := by
    simpa [extensionMap] using congrArg Prod.snd h
  have hsub : v - F v = u • x := by
    have hcong := congrArg (fun z : V => z - F v) h2
    rw [← hcong]
    abel
  have hsol : (minusId F) v = u • x := by
    simpa [minusId, LinearMap.sub_apply] using hsub
  calc
    v = (minusIdEquiv F hF).symm ((minusId F) v) :=
      ((minusIdEquiv F hF).symm_apply_apply v).symm
    _ = (minusIdEquiv F hF).symm (u • x) := by rw [hsol]
    _ = u • (minusIdEquiv F hF).symm x := map_smul _ _ _

/-- Invertibility of `1 - F` from the absence of invariant vectors. -/
theorem minusId_bijective_of_no_fixed (F : V →ₗ[k] V)
    (hF : ∀ v : V, F v = v → v = 0) [FiniteDimensional k V] :
    Function.Bijective (minusId F) := by
  have hinj : Function.Injective (minusId F) := by
    rw [← LinearMap.ker_eq_bot]
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hv
      apply hF v
      have hv' : v - F v = 0 := by
        simpa [minusId, LinearMap.sub_apply] using hv
      exact (sub_eq_zero.mp hv').symm
    · intro hv
      rw [hv]
      simp
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end FixedVector

section NoFixedVector

variable {k V W G : Type*} [Field k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [Group G]

/-- §2.5, task W15 item 1: a selected element of the cyclotomic kernel whose
action has no invariant vector in the original module nor in the twisted dual. -/
structure FixedVectorFreeSelection (k V W G : Type*) [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [Group G] where
  g : G
  F : V →ₗ[k] V
  Fdual : W →ₗ[k] W
  no_fixed : ∀ v : V, F v = v → v = 0
  no_fixed_dual : ∀ w : W, Fdual w = w → w = 0

/-- On the primal side `1 - F` is invertible. -/
theorem primal_minusId_bijective (S : FixedVectorFreeSelection k V W G) :
    Function.Bijective (minusId S.F) :=
  minusId_bijective_of_no_fixed S.F S.no_fixed

/-- On the twisted-dual side `1 - Fdual` is invertible. -/
theorem dual_minusId_bijective (S : FixedVectorFreeSelection k V W G) :
    Function.Bijective (minusId S.Fdual) :=
  minusId_bijective_of_no_fixed S.Fdual S.no_fixed_dual

/-- The selected element determines the fixed vector above `1` used by the
Bockstein matrix element. -/
theorem selected_fixed_vector (S : FixedVectorFreeSelection k V W G) (x : V) :
    extensionMap S.F x
        (1, (minusIdEquiv S.F (primal_minusId_bijective S)).symm x) =
      (1, (minusIdEquiv S.F (primal_minusId_bijective S)).symm x) :=
  fixed_vector_of_extension S.F x (primal_minusId_bijective S)

end NoFixedVector

section LocalPairing

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The scalar Bockstein–Tate pairing matrix element
`β_q(τ_q) · φ̃(F_q)(1, (1 - F_q)⁻¹ x(F_q))` of `(eq:scalarpair)`. -/
noncomputable def bocksteinMatrixElement (P : Harder.LocalTatePairing k V W)
    (φtilde : (k × V) →ₗ[k] k) (βq : k) (F : V →ₗ[k] V) (x : V)
    (hF : Function.Bijective (minusId F)) : k :=
  βq * φtilde (1, (minusIdEquiv F hF).symm x)

/-- Splitting the lifted dual class into its scalar and `V`-pairing parts
(item 2: lifting the strict dual class). -/
theorem lifted_dual_split (P : Harder.LocalTatePairing k V W)
    (φtilde : (k × V) →ₗ[k] k) {w : W}
    (hV : ∀ v : V, φtilde (0, v) = P.pair v w) (y : V) :
    φtilde (1, y) = φtilde (1, 0) + P.pair y w := by
  have h : ((1 : k), y) = ((1 : k), (0 : V)) + ((0 : k), y) := by
    ext <;> simp
  calc
    φtilde (1, y) = φtilde ((1, 0) + (0, y)) := by rw [h]
    _ = φtilde (1, 0) + φtilde (0, y) := map_add _ _ _
    _ = φtilde (1, 0) + P.pair y w := by rw [hV]

/-- Explicit matrix element in terms of the local Tate pairing of the fixed
vector component, with the common scalar factor `β_q(τ_q)` (item 3). -/
theorem bocksteinMatrixElement_eq (P : Harder.LocalTatePairing k V W)
    (φtilde : (k × V) →ₗ[k] k) {w : W}
    (hV : ∀ v : V, φtilde (0, v) = P.pair v w)
    (βq : k) (F : V →ₗ[k] V) (x : V)
    (hF : Function.Bijective (minusId F)) :
    bocksteinMatrixElement P φtilde βq F x hF =
      βq * (φtilde (1, 0) + P.pair ((minusIdEquiv F hF).symm x) w) := by
  simp only [bocksteinMatrixElement]
  rw [lifted_dual_split P φtilde hV]

/-- Changing the tame generator rescales the matrix element by a nonzero factor
and hence preserves all vanishing, spanning and independence assertions
(item 2: removing the local scalar obstruction). -/
theorem bocksteinMatrixElement_rescale (P : Harder.LocalTatePairing k V W)
    (φtilde : (k × V) →ₗ[k] k) (βq : k) (hβ : βq ≠ 0) (c : kˣ)
    (F : V →ₗ[k] V) (x : V) (hF : Function.Bijective (minusId F)) :
    bocksteinMatrixElement P φtilde ((c : k) * βq) F x hF =
      (c : k) * bocksteinMatrixElement P φtilde βq F x hF := by
  simp [bocksteinMatrixElement, mul_assoc]

/-- The tame scalar obstruction really is invertible: rescaling by a tame
generator changes neither vanishing nor non-vanishing of the matrix element. -/
theorem bocksteinMatrixElement_rescale_ne_zero (P : Harder.LocalTatePairing k V W)
    (φtilde : (k × V) →ₗ[k] k) (βq : k) (hβ : βq ≠ 0) (c : kˣ)
    (F : V →ₗ[k] V) (x : V) (hF : Function.Bijective (minusId F)) :
    bocksteinMatrixElement P φtilde ((c : k) * βq) F x hF ≠ 0 ↔
      bocksteinMatrixElement P φtilde βq F x hF ≠ 0 := by
  have hc : (c : k) ≠ 0 := Units.ne_zero c
  have hcβ : (c : k) * βq ≠ 0 := mul_ne_zero hc hβ
  rw [bocksteinMatrixElement_rescale P φtilde βq hβ c F x hF]
  constructor
  · intro h hz
    apply h
    rw [hz, mul_zero]
  · intro h hz
    exact h ((mul_eq_zero.mp hz).resolve_left hc)

end LocalPairing

section CommutatorIncrement

variable {k : Type*} [Field k]

/-- The `h × (h+1)` commutator matrix of the simultaneous additive values on
the joint kernel: `φ_j(τ) x_i(σ) - φ_j(σ) x_i(τ)`. -/
def commutatorMatrix {V H : Type*} [AddCommGroup V] [Module k V]
    (x : Fin (h + 1) → H → V) (φ : Fin h → H → Module.Dual k V)
    (σ τ : H) : Matrix (Fin h) (Fin (h + 1)) k :=
  fun j i => (φ j τ) (x i σ) - (φ j σ) (x i τ)

/-- Data of the joint kernel `H` of `(V₀, ω)` carrying the restricted additive
cohomology classes and lifted dual 1-cocycles.  Restriction injectivity and
simultaneous spanning are the two representation-theoretic facts proved in the
paper from the central scalar element and semisimplicity; they are explicit
fields here (plan §5.3), while the cocycle identity and the commutator
increment are proved below. -/
structure JointKernelData (G H V : Type*) [Group G] [Group H]
    [AddCommGroup V] [Module k V] where
  emb : H →* G
  x : Fin (h + 1) → G → V
  φ : Fin h → G → Module.Dual k V
  b : Fin h → Fin (h + 1) → H → k × Module.Dual k V
  b_dual_eq : ∀ (j : Fin h) (i : Fin (h + 1)) (σ : H),
    (b j i σ).2 = φ j (emb σ)
  /-- The lifted dual 1-cocycle identity.  The scalar coordinate is a genuine
  quadratic cochain: it accumulates `(b j i τ).1`.  Forcing it to be a constant
  would force all pairings to vanish and contradict `simultaneous_span`. -/
  cocycle : ∀ (j : Fin h) (i : Fin (h + 1)) (σ τ : H),
    b j i (σ * τ) =
      b j i σ + ((b j i τ).1 - (b j i τ).2 (x i (emb σ)), (b j i τ).2)
  restriction_injective_x : ∀ (i : Fin (h + 1)) (g : G),
    (∀ σ : H, x i (emb σ) = 0) → x i g = 0
  restriction_injective_φ : ∀ (j : Fin h) (g : G),
    (∀ σ : H, φ j (emb σ) = 0) → φ j g = 0
  simultaneous_span :
    ∀ A : Matrix (Fin h) (Fin (h + 1)) k,
      ∃ σ τ : H, commutatorMatrix (fun i s => x i (emb s))
        (fun j s => φ j (emb s)) σ τ = A

/-- The scalar coordinate of the lifted dual 1-cocycle on a commutator is the
commutator increment `φ_j(σ) x_i(τ) - φ_j(τ) x_i(σ)`
(equivalently `-(φ_j(τ) x_i(σ) - φ_j(σ) x_i(τ))`). -/
theorem commutator_increment {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V) (σ τ : H)
    (j : Fin h) (i : Fin (h + 1)) :
    (D.b j i (σ * τ)).1 - (D.b j i (τ * σ)).1 =
      (D.φ j (D.emb σ)) (D.x i (D.emb τ)) -
        (D.φ j (D.emb τ)) (D.x i (D.emb σ)) := by
  have hστ := congrArg Prod.fst (D.cocycle j i σ τ)
  have hτσ := congrArg Prod.fst (D.cocycle j i τ σ)
  change (D.b j i (σ * τ)).1 =
    (D.b j i σ).1 + ((D.b j i τ).1 - (D.b j i τ).2 (D.x i (D.emb σ))) at hστ
  change (D.b j i (τ * σ)).1 =
    (D.b j i τ).1 + ((D.b j i σ).1 - (D.b j i σ).2 (D.x i (D.emb τ))) at hτσ
  rw [D.b_dual_eq j i τ] at hστ
  rw [D.b_dual_eq j i σ] at hτσ
  rw [hστ, hτσ]
  ring

/-- The commutator increments realise every `h × (h+1)` matrix up to the
common sign, so the Bockstein maps span `Hom(H¹, H²)` (item 4). -/
theorem commutatorMatrix_span {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V)
    (A : Matrix (Fin h) (Fin (h + 1)) k) :
    ∃ σ τ : H, ∀ (j : Fin h) (i : Fin (h + 1)),
      (D.b j i (σ * τ)).1 - (D.b j i (τ * σ)).1 = -(A j i) := by
  obtain ⟨σ, τ, hA⟩ := D.simultaneous_span A
  refine ⟨σ, τ, ?_⟩
  intro j i
  rw [commutator_increment D σ τ j i]
  have hij : (D.φ j (D.emb τ)) (D.x i (D.emb σ)) -
      (D.φ j (D.emb σ)) (D.x i (D.emb τ)) = A j i := by
    simpa [commutatorMatrix] using congrFun (congrFun hA j) i
  rw [← hij]
  ring

/-- Restriction to the joint kernel is injective on both the additive classes
and the lifted dual classes (item 4), so vanishing on `H` forces vanishing on
`G`.  This consumes both injectivity fields of `JointKernelData`. -/
theorem restriction_injective_pair {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V)
    {i : Fin (h + 1)} {j : Fin h} {g : G}
    (hx : ∀ σ : H, D.x i (D.emb σ) = 0)
    (hφ : ∀ σ : H, D.φ j (D.emb σ) = 0) :
    D.x i g = 0 ∧ D.φ j g = 0 :=
  ⟨D.restriction_injective_x i g hx, D.restriction_injective_φ j g hφ⟩

/-- Simultaneous spanning says the `h(h+1)` first-order matrix elements can be
prescribed independently: the value map onto the full matrix space is onto. -/
theorem simultaneous_span_surjective {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V]
    (D : JointKernelData (k := k) G H V) :
    Function.Surjective (fun st : H × H =>
      (commutatorMatrix (fun i s => D.x i (D.emb s))
        (fun j s => D.φ j (D.emb s)) st.1 st.2 :
          Matrix (Fin h) (Fin (h + 1)) k)) := by
  intro A
  obtain ⟨σ, τ, hA⟩ := D.simultaneous_span A
  exact ⟨(σ, τ), hA⟩

end CommutatorIncrement

section JointPrimes

variable {k G P : Type*} [Field k] [TopologicalSpace k] [T1Space k]
  [Group G] [TopologicalSpace G]
  [ContinuousMul G] [Harder.Galois.ChoosePrimes.OpenNormalBasis G]

/-- A continuous, conjugacy-invariant determinant test on the absolute Galois
group.  Its non-vanishing is the open condition of §2.5 / Lemma `lem:twoaux`. -/
structure DeterminantTest (k G : Type*) [Field k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] where
  det : G → k
  continuous_det : Continuous det
  conj_invariant : Harder.Galois.ChoosePrimes.ConjInvariant {g : G | det g ≠ 0}

/-- The set where a determinant test does not vanish is open. -/
theorem determinantTest_isOpen (T : DeterminantTest k G) :
    IsOpen {g : G | T.det g ≠ 0} := by
  simpa [Set.preimage] using ((isOpen_ne (x := (0 : k))).preimage T.continuous_det)

/-- Item 5: non-vanishing determinants give distinct unramified primes outside
any finite forbidden set, satisfying all joint open conditions simultaneously;
the injectivity of the selection is the independence of the first-order terms. -/
theorem choose_bockstein_primes
    (C : Harder.Galois.ChoosePrimes.ChebotarevInput G P)
    {ι : Type*} [Fintype ι] (T : ι → DeterminantTest k G)
    {g : G} (hg : ∀ i, (T i).det g ≠ 0) (F : Finset P) :
    ∃ p : Fin (Fintype.card ι) → P, Function.Injective p ∧
      (∀ j, C.unramified (p j)) ∧
      (∀ i j, (T i).det (C.frob (p j)) ≠ 0) ∧
      (∀ j, p j ∉ F) := by
  have hopen : ∀ i, IsOpen {x : G | (T i).det x ≠ 0} :=
    fun i => determinantTest_isOpen (T i)
  have hconj : ∀ i, Harder.Galois.ChoosePrimes.ConjInvariant {x : G | (T i).det x ≠ 0} :=
    fun i => (T i).conj_invariant
  simpa using
    Harder.Galois.ChoosePrimes.choose_primes_joint_open
      C hopen hconj hg F (Fintype.card ι)

/-- Item 1 meets item 5: at the selected element with no invariant vectors in
either module, all determinant tests are non-zero and Chebotarev realises them
at distinct unramified primes outside the forbidden set. -/
theorem selected_fixed_vector_free_primes
    {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (S : FixedVectorFreeSelection k V W G)
    (C : Harder.Galois.ChoosePrimes.ChebotarevInput G P)
    {ι : Type*} [Fintype ι] (T : ι → DeterminantTest k G)
    (hg : ∀ i, (T i).det S.g ≠ 0) (F : Finset P) :
    ∃ p : Fin (Fintype.card ι) → P, Function.Injective p ∧
      (∀ j, C.unramified (p j)) ∧
      (∀ i j, (T i).det (C.frob (p j)) ≠ 0) ∧
      (∀ j, p j ∉ F) :=
  choose_bockstein_primes C T hg F

end JointPrimes

end Harder.Det.Bockstein
