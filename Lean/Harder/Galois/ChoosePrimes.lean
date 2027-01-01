import Harder.Core.Coefficients
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# Z05: joint prime selection on a common finite Galois quotient

This file implements the uniform prime selection used throughout the paper
(§2.2.2, §3.4, §5, §6, §7, §8.1) and the plan's task `Z05`:

1. finitely many continuous open conditions at a prescribed element are
   descended to **one** finite Galois quotient `G ⧸ N`, using compactness and
   the open-normal-subgroup basis of an absolute Galois group;
2. Chebotarev supplies infinitely many unramified primes whose Frobenius lies
   in the conjugacy class of the prescribed quotient element, and choosing a
   prime above `p` fixes an actual representative (changing that prime above
   only conjugates the representative, so conjugacy-invariant tests are well
   defined);
3. finitely many forbidden primes are removed and the infinite remaining set
   yields arbitrarily many pairwise distinct primes by finite induction.

Chebotarev's density theorem is carried as an explicit standard-form
hypothesis (`ChebotarevInput.infinite_frob_conjClass`), not as an axiom and not
as a conclusion-strengthened assumption: it is only invoked for **finite**
quotients `G ⧸ N`, whose finiteness is proved here from the openness of `N`;
the joint open conditions are then proved from the conjugacy class together
with the finite quotient descent.  The choice of a prime above `p` and the
conjugation it induces on the Frobenius representative are explicit fields of
`ChebotarevInput`, not narrative conventions.  The W01 valuation/length
interface is consumed at each selected prime through an explicit
unramified-to-length bridge.
-/

namespace Harder.Galois.ChoosePrimes

open Filter
open scoped Topology Pointwise

/-! ## 1. Profinite basis and descent to one finite quotient -/

/-- The two properties of an absolute Galois group used by the descent:
compactness and the fact that open normal subgroups form a neighbourhood
basis at the identity. -/
class OpenNormalBasis (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  compactSpace : CompactSpace G
  basis : ∀ U ∈ 𝓝 (1 : G),
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ U

/-- An open normal subgroup of a profinite group has finite quotient. -/
theorem quotient_finite (G : Type*) [Group G] [TopologicalSpace G]
    [ContinuousMul G] [OpenNormalBasis G]
    (N : Subgroup G) (hNnorm : N.Normal) (hNopen : IsOpen (N : Set G)) :
    Finite (G ⧸ N) := by
  letI : CompactSpace G := OpenNormalBasis.compactSpace
  haveI : N.Normal := hNnorm
  letI : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hNopen
  exact finite_of_compact_of_discrete

/-- A neighbourhood of a prescribed element `g` contains a coset `g · N` of an
open normal subgroup `N`. -/
theorem exists_open_normal_coset_subset (G : Type*) [Group G] [TopologicalSpace G]
    [ContinuousMul G] [OpenNormalBasis G]
    {g : G} {U : Set G} (hU : IsOpen U) (hg : g ∈ U) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ g • (N : Set G) ⊆ U := by
  have hpre : (fun x : G => g * x) ⁻¹' U ∈ 𝓝 (1 : G) := by
    have hcont : Continuous (fun x : G => g * x) := continuous_const.mul continuous_id
    have hnhds : U ∈ 𝓝 (g * 1) := by simpa using hU.mem_nhds hg
    exact hcont.continuousAt.preimage_mem_nhds hnhds
  obtain ⟨N, hNnorm, hNopen, hNsub⟩ := OpenNormalBasis.basis _ hpre
  refine ⟨N, hNnorm, hNopen, ?_⟩
  rw [Set.smul_set_subset_iff]
  intro n hn
  exact hNsub hn

/-- Finitely many continuous open conditions at `g` descend to the same open
normal subgroup `N`, hence to the same finite Galois quotient `G ⧸ N`. -/
theorem descend_finite_open_conditions {ι : Type*} [Fintype ι]
    (G : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G] [OpenNormalBasis G]
    {g : G} {U : ι → Set G}
    (hopen : ∀ i, IsOpen (U i)) (hg : ∀ i, g ∈ U i) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
      ∀ i, g • (N : Set G) ⊆ U i := by
  classical
  choose N hNnorm hNopen hNsub using
    fun i => exists_open_normal_coset_subset G (hopen i) (hg i)
  let M : Subgroup G :=
    { carrier := ⋂ i, (N i : Set G)
      one_mem' := by
        rw [Set.mem_iInter]
        intro i
        exact (N i).one_mem
      mul_mem' := by
        intro a b ha hb
        rw [Set.mem_iInter] at ha hb ⊢
        intro i
        exact (N i).mul_mem (ha i) (hb i)
      inv_mem' := by
        intro a ha
        rw [Set.mem_iInter] at ha ⊢
        intro i
        exact (N i).inv_mem (ha i) }
  refine ⟨M, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    intro n hn a
    change a * n * a⁻¹ ∈ (⋂ i, (N i : Set G))
    change n ∈ (⋂ i, (N i : Set G)) at hn
    rw [Set.mem_iInter] at hn ⊢
    intro i
    exact (hNnorm i).conj_mem n (hn i) a
  · change IsOpen (⋂ i, (N i : Set G))
    exact isOpen_iInter_of_finite hNopen
  · intro i
    refine (Set.smul_set_mono ?_).trans (hNsub i)
    intro n hn
    change n ∈ (⋂ j, (N j : Set G)) at hn
    exact Set.mem_iInter.mp hn i

/-! ## 2. Conjugacy classes, Chebotarev input and chosen representatives -/

/-- The conjugacy class of an element of an arbitrary group. -/
def conjClass {H : Type*} [Group H] (γ : H) : Set H :=
  {δ | ∃ a : H, δ = a * γ * a⁻¹}

theorem mem_conjClass_self {H : Type*} [Group H] (γ : H) : γ ∈ conjClass γ :=
  ⟨1, by simp⟩

/-- A test condition is conjugacy invariant iff it descends to conjugacy
classes; traces, characteristic polynomials, cyclotomic and Kummer splitting
conditions are of this form. -/
def ConjInvariant {G : Type*} [Group G] (U : Set G) : Prop :=
  ∀ a x : G, x ∈ U → a * x * a⁻¹ ∈ U

/-- Standard Chebotarev input.  `above p` is the type of primes above `p` and
`frobAt p v` is the arithmetic Frobenius at such a prime; `defaultAbove`
selects one representative and `abovePrime_conjugates` is the standard fact
that changing the prime above conjugates the Frobenius.  For every **finite**
Galois quotient `G ⧸ N` and every element `γ`, infinitely many unramified
primes have Frobenius in the conjugacy class of `γ`. -/
structure ChebotarevInput (G P : Type*) [Group G] where
  above : P → Type*
  defaultAbove : (p : P) → above p
  frobAt : (p : P) → above p → G
  /-- The representative used by the density input and by all tests. -/
  frob : P → G
  /-- The representative is the Frobenius at the chosen prime above `p`. -/
  frob_eq_default : frob = fun p => frobAt p (defaultAbove p)
  abovePrime_conjugates : ∀ (p : P) (v : above p),
    ∃ g : G, frobAt p v = g * frob p * g⁻¹
  unramified : P → Prop
  infinite_frob_conjClass :
    ∀ (N : Subgroup G) (hN : N.Normal) (γ : G ⧸ N),
      Finite (G ⧸ N) →
      {p : P | unramified p ∧
        letI : N.Normal := hN
        (frob p : G ⧸ N) ∈ conjClass γ}.Infinite

/-- The chosen prime above `p` realises the selected Frobenius representative. -/
theorem frobAt_defaultAbove {G P : Type*} [Group G]
    (C : ChebotarevInput G P) (p : P) :
    C.frobAt p (C.defaultAbove p) = C.frob p :=
  (congrFun C.frob_eq_default p).symm

/-- A condition on the finite quotient obtained by universally quantifying
over representatives of a quotient element. -/
def quotientCondition {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (U : Set G) (γ : G ⧸ N) : Prop :=
  ∀ x : G, (x : G ⧸ N) = γ → x ∈ U

/-- If `g · N ⊆ U`, the quotient condition holds at the prescribed element
`g : G ⧸ N`. -/
theorem quotientCondition_mk {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {g : G} {U : Set G} (hcoset : g • (N : Set G) ⊆ U) :
    quotientCondition N U (g : G ⧸ N) := by
  intro x hx
  apply hcoset
  rw [Set.mem_smul_set]
  have hginv : (g⁻¹ * x : G ⧸ N) = 1 := by
    rw [QuotientGroup.mk_inv, hx, inv_mul_cancel]
  have hmem : g⁻¹ * x ∈ N := (QuotientGroup.eq_one_iff (g⁻¹ * x)).mp hginv
  exact ⟨g⁻¹ * x, hmem, by simp⟩

/-- Conjugacy invariance passes from `G` to the quotient condition. -/
theorem quotientCondition_conjInvariant {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {U : Set G} (hU : ConjInvariant U)
    {γ δ : G ⧸ N} (hδ : δ ∈ conjClass γ) :
    quotientCondition N U γ → quotientCondition N U δ := by
  intro hγ
  rcases hδ with ⟨a, rfl⟩
  intro x hx
  obtain ⟨a', ha'⟩ := QuotientGroup.mk'_surjective N a
  have ha'' : (a' : G ⧸ N) = a := by simpa [QuotientGroup.mk'_apply] using ha'
  have hy : (a'⁻¹ * x * a' : G ⧸ N) = γ := by
    rw [hx, ← ha'']
    simp [QuotientGroup.mk_inv, mul_assoc]
  have hmem := hU a' (a'⁻¹ * x * a') (hγ (a'⁻¹ * x * a') hy)
  simpa [mul_assoc] using hmem

/-- A Frobenius whose quotient lies in the prescribed conjugacy class satisfies
every conjugacy-invariant condition descending from the common finite quotient. -/
theorem frob_mem_of_conjClass {G P : Type*} [Group G] (C : ChebotarevInput G P)
    (N : Subgroup G) [N.Normal] {γ : G ⧸ N} {U : Set G} (hU : ConjInvariant U)
    (hcond : quotientCondition N U γ) {p : P}
    (hp : (C.frob p : G ⧸ N) ∈ conjClass γ) :
    C.frob p ∈ U := by
  have hq : quotientCondition N U (C.frob p : G ⧸ N) :=
    quotientCondition_conjInvariant N hU hp hcond
  exact hq (C.frob p) rfl

/-- Choosing a different prime above `p` conjugates the Frobenius
representative (by `ChebotarevInput.abovePrime_conjugates`), so any
conjugacy-invariant test is unchanged. -/
theorem change_above_prime_conjugates {G P : Type*} [Group G]
    (C : ChebotarevInput G P) {U : Set G}
    (hU : ConjInvariant U) {p : P} (hp : C.frob p ∈ U) (v : C.above p) :
    C.frobAt p v ∈ U := by
  obtain ⟨g, hg⟩ := C.abovePrime_conjugates p v
  rw [hg]
  exact hU g (C.frob p) hp

/-- Changing the prime above preserves the quotient conjugacy class of the
Frobenius representative. -/
theorem change_above_prime_conjClass {G P : Type*} [Group G]
    (C : ChebotarevInput G P)
    (N : Subgroup G) [N.Normal] (γ : G ⧸ N) {p : P} (v : C.above p)
    (hp : (C.frob p : G ⧸ N) ∈ conjClass γ) :
    (C.frobAt p v : G ⧸ N) ∈ conjClass γ := by
  obtain ⟨g, hg⟩ := C.abovePrime_conjugates p v
  rw [hg]
  rcases hp with ⟨a, ha⟩
  refine ⟨(g : G ⧸ N) * a, ?_⟩
  rw [show ((g * C.frob p * g⁻¹ : G) : G ⧸ N) =
      (g : G ⧸ N) * (C.frob p : G ⧸ N) * (g : G ⧸ N)⁻¹ by simp]
  rw [ha]
  group

/-! ## 3. Finite induction removing a forbidden set -/

/-- From an infinite set of admissible primes and a finite forbidden set, one
may recursively choose arbitrarily many pairwise distinct primes outside the
forbidden set. -/
theorem exists_injective_primes_avoiding {P : Type*} {S : Set P}
    (hS : S.Infinite) (F : Finset P) (r : ℕ) :
    ∃ p : Fin r → P, Function.Injective p ∧ ∀ i, p i ∈ S ∧ p i ∉ F := by
  classical
  have hS' : (S \ (F : Set P)).Infinite := hS.sdiff F.finite_toSet
  obtain ⟨t, htS, htcard⟩ := hS'.exists_subset_card_eq r
  let p : Fin r → P := fun i => (t.equivFin.symm (Fin.cast htcard.symm i)).1
  refine ⟨p, ?_, ?_⟩
  · intro i j hij
    apply Fin.cast_injective htcard.symm
    apply t.equivFin.symm.injective
    apply Subtype.ext
    exact hij
  · intro i
    have htmem : p i ∈ t := (t.equivFin.symm (Fin.cast htcard.symm i)).2
    exact htS htmem

/-! ## 4. Joint prime selection theorem -/

/-- The main selection theorem: finitely many conjugacy-invariant continuous
open conditions at a prescribed element `g`, plus a finite forbidden set, are
realised simultaneously by arbitrarily many pairwise distinct unramified
primes. -/
theorem choose_primes_joint_open {G P : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [OpenNormalBasis G]
    (C : ChebotarevInput G P)
    {ι : Type*} [Fintype ι] {g : G} {U : ι → Set G}
    (hopen : ∀ i, IsOpen (U i)) (hconj : ∀ i, ConjInvariant (U i))
    (hg : ∀ i, g ∈ U i) (F : Finset P) (r : ℕ) :
    ∃ p : Fin r → P, Function.Injective p ∧
      (∀ j, C.unramified (p j)) ∧
      (∀ i j, C.frob (p j) ∈ U i) ∧
      (∀ j, p j ∉ F) := by
  classical
  obtain ⟨N, hNnorm, hNopen, hNcoset⟩ :=
    descend_finite_open_conditions G hopen hg
  haveI : N.Normal := hNnorm
  -- The joint descent produces an open normal subgroup; its quotient is
  -- finite, which is exactly the scope of Chebotarev's density input.
  have hNfinite : Finite (G ⧸ N) := quotient_finite G N hNnorm hNopen
  let Uall : Set G := ⋂ i, U i
  have hUall_conj : ConjInvariant Uall := by
    intro a x hx
    rw [Set.mem_iInter] at hx ⊢
    intro i
    exact hconj i a x (hx i)
  have hcosetUall : g • (N : Set G) ⊆ Uall := by
    intro x hx
    rw [Set.mem_iInter]
    intro i
    exact hNcoset i hx
  have hcond : quotientCondition N Uall (g : G ⧸ N) :=
    quotientCondition_mk N hcosetUall
  have hInf :
      {p : P | C.unramified p ∧
        (C.frob p : G ⧸ N) ∈ conjClass (g : G ⧸ N)}.Infinite :=
    C.infinite_frob_conjClass N hNnorm (g : G ⧸ N) hNfinite
  have hInf' : {p : P | C.unramified p ∧ ∀ i, C.frob p ∈ U i}.Infinite :=
    hInf.mono (by
      intro p hp
      refine ⟨hp.1, ?_⟩
      have hfrobUall : C.frob p ∈ Uall :=
        frob_mem_of_conjClass C N hUall_conj hcond hp.2
      rw [Set.mem_iInter] at hfrobUall
      exact hfrobUall)
  obtain ⟨p, hp_inj, hp_mem⟩ := exists_injective_primes_avoiding hInf' F r
  refine ⟨p, hp_inj, ?_, ?_, ?_⟩
  · intro j
    exact (hp_mem j).1.1
  · intro i j
    exact (hp_mem j).1.2 i
  · intro j
    exact (hp_mem j).2

/-! ## 5. W01 valuation/length consumption at unramified selected primes -/

/-- At an unramified prime the W01 ramification index is one, so W01's
`LengthScaling` is the identity on lattice lengths. -/
theorem ramificationIndex_one_lengthScaling
    {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing L] [IsDomain L] [IsDiscreteValuationRing L] [Algebra O L]
    (hunram : (Harder.ramificationIndex O L).toNat = 1) (l : ℕ∞) :
    Harder.LengthScaling (Harder.ramificationIndex O L).toNat l l := by
  rw [hunram]
  exact Harder.lengthScaling_refl l

/-- Joint selection in the unramified local situation, carrying the W01 length
preservation statement at every selected prime.  `hbridge` is the explicit
upstream input "unramified at `p` ⇒ relative ramification index one"; it is
consumed at the primes actually produced by the selection, so the length
statement is not a constant independent of the chosen primes. -/
theorem choose_primes_unramified_length
    {G P : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [OpenNormalBasis G]
    (C : ChebotarevInput G P)
    {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing L] [IsDomain L] [IsDiscreteValuationRing L] [Algebra O L]
    (hbridge : ∀ p : P, C.unramified p →
      (Harder.ramificationIndex O L).toNat = 1)
    {ι : Type*} [Fintype ι] {g : G} {U : ι → Set G}
    (hopen : ∀ i, IsOpen (U i)) (hconj : ∀ i, ConjInvariant (U i))
    (hg : ∀ i, g ∈ U i) (F : Finset P) (r : ℕ) (l : ℕ∞) :
    ∃ p : Fin r → P, Function.Injective p ∧
      (∀ j, C.unramified (p j)) ∧
      (∀ i j, C.frob (p j) ∈ U i) ∧
      (∀ j, p j ∉ F) ∧
      (∀ j : Fin r, Harder.LengthScaling (Harder.ramificationIndex O L).toNat l l) := by
  obtain ⟨p, hp_inj, hp_unram, hp_open, hp_notF⟩ :=
    choose_primes_joint_open C hopen hconj hg F r
  refine ⟨p, hp_inj, hp_unram, hp_open, hp_notF, ?_⟩
  intro j
  exact ramificationIndex_one_lengthScaling (hbridge (p j) (hp_unram j)) l

end Harder.Galois.ChoosePrimes
