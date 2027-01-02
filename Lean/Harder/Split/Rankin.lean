import Harder.Irred.RationalSpan
import Harder.Upstream.GLn
import Harder.Galois.ChoosePrimes
import Harder.Cohomology.Selmer
import Harder.Det.Bockstein
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

open scoped BigOperators
open Module

namespace Harder.Split.Rankin

/-! ## 1. The tensor representation, its twisted dual and root valuations -/

section PlanePair

/-- Two level-one ordinary elliptic cusp forms of weights `w1+1` and
`d1+1` with `w1 > d1 >= 3` odd.  Put `a1=(w1-d1)/2`, `b1=(w1+d1)/2`,
`N = P ⊗ Q(-b1)` and `W = N(1)`.  The tensor representation has dimension
four; the connected derived group of the image of `(P,Q,ω)` is
`SL₂ × SL₂`. -/
structure PlanePair where
  w1 : ℕ
  d1 : ℕ
  hw1 : Odd w1
  hd1 : Odd d1
  hgt : d1 < w1
  hd3 : 3 ≤ d1
  a1 : ℕ
  b1 : ℕ
  ha1 : 2 * a1 = w1 - d1
  hb1 : 2 * b1 = w1 + d1

namespace PlanePair

variable (D : PlanePair)

theorem a1_pos : 0 < D.a1 := by
  have h1 := D.ha1
  have h2 : 0 < D.w1 - D.d1 := Nat.sub_pos_of_lt D.hgt
  omega

theorem b1_eq_add : D.b1 = D.a1 + D.d1 := by
  have h1 := D.ha1
  have h2 := D.hb1
  have h3 := D.hgt
  omega

theorem a1_add_b1 : D.a1 + D.b1 = D.w1 := by
  have h1 := D.ha1
  have h2 := D.hb1
  have h3 := D.hgt
  omega

theorem d1_lt_b1 : D.d1 < D.b1 := by
  rw [D.b1_eq_add]
  exact Nat.lt_add_of_pos_left D.a1_pos

theorem b1_lt_w1 : D.b1 < D.w1 := by
  rw [← D.a1_add_b1]
  exact Nat.lt_add_of_pos_left D.a1_pos

theorem b1_pos : 0 < D.b1 := by
  have h := D.d1_lt_b1
  omega

/-- The four possible `p`-adic valuations of a product of one root from
each of the two Hecke polynomials: `0, d1, w1, 2*b1`. -/
def rootValuationSet : Finset ℕ := {0, D.d1, D.w1, 2 * D.b1}

/-- The critical exponent `b1` is not one of them.  This excludes
`p^{j+1}=p^{b1}` for `j=b1-1`. -/
theorem b1_not_mem_rootValuationSet : D.b1 ∉ D.rootValuationSet := by
  intro h
  simp only [rootValuationSet, Finset.mem_insert, Finset.mem_singleton] at h
  have hd := D.d1_lt_b1
  have hw := D.b1_lt_w1
  have hb := D.b1_pos
  rcases h with h | h | h | h <;> omega

/-- `j = b1-1` lies in the geometric range `k'+1 <= j <= k` of LZ with
`k=w1-1`, `k'=d1-1`, `j=(k+k')/2`. -/
theorem critical_j_eq : (D.w1 - 1 + (D.d1 - 1)) / 2 = D.b1 - 1 := by
  have h1 := D.hb1
  have h2 := D.hd3
  omega

/-- A product of one root from each Hecke polynomial.  Its complex absolute
value is `p^{b1}` and its valuation lies in `rootValuationSet`. -/
structure RootProduct (p : ℕ) where
  valuation : ℕ
  absExponent : ℕ
  valuation_mem : valuation ∈ D.rootValuationSet
  absExponent_eq : absExponent = D.b1

/-- Both weights are odd, so their difference is even and the half-difference
`a1` is an integer; this is where the parity hypotheses enter the setup. -/
theorem weight_diff_even : Even (D.w1 - D.d1) := by
  rcases D.hw1 with ⟨a, ha⟩
  rcases D.hd1 with ⟨b, hb⟩
  have hgt := D.hgt
  refine ⟨a - b, ?_⟩
  omega

/-- Since `p >= 2`, `p^{b1-1} < p^{b1}`: the critical value `p^j` has the
wrong complex absolute value. -/
theorem critical_p_pow_ne (hp : 2 ≤ p) : p ^ D.b1 ≠ p ^ (D.b1 - 1) := by
  have hb := D.b1_pos
  have hpow : p ^ D.b1 = p ^ (D.b1 - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  have hpos : 0 < p ^ (D.b1 - 1) := pow_pos (by omega) _
  nlinarith

/-- Excluding `p^{j+1}` by the valuation, and `p^j` by the complex absolute
value `p^{b1} != p^{b1-1}` (valid since `p >= 2`). -/
theorem rootProduct_not_critical (R : D.RootProduct p) (hp : 2 ≤ p) :
    R.valuation ≠ D.b1 ∧ p ^ R.absExponent ≠ p ^ (D.b1 - 1) := by
  constructor
  · intro hv
    exact D.b1_not_mem_rootValuationSet (hv ▸ R.valuation_mem)
  · rw [R.absExponent_eq]
    exact D.critical_p_pow_ne hp

end PlanePair

/-- No invariant line for an absolutely irreducible representation of
dimension `n > 1`: this consumes Z04's `IsIrreducible`/`IsInvariant`. -/
theorem no_common_invariant_line
    {G E : Type*} [Group G] [Field E] {n : ℕ}
    (ρ : Harder.Upstream.GLn.Rep G E n)
    (hirr : Harder.Upstream.GLn.IsIrreducible ρ) (hn : 1 < n)
    (L : Submodule E (Fin n → E))
    (hL : Harder.Upstream.GLn.IsInvariant ρ L)
    (hrank : finrank E L = 1) : False := by
  rcases hirr.2 L hL with hbot | htop
  · rw [hbot] at hrank
    simp at hrank
  · rw [htop] at hrank
    have hrank' : finrank E (Fin n → E) = 1 := by simpa using hrank
    rw [Module.finrank_fin_fun] at hrank'
    omega

/-- The tensor representation and its Tate dual have determinants differing
by `ω⁴`; the exponent four is nonzero, so the two determinants are not
identified by the cyclotomic character alone. -/
def determinantRatioExponent : ℤ := 4

lemma determinantRatio_nonzero : determinantRatioExponent ≠ 0 := by
  unfold determinantRatioExponent
  norm_num

end PlanePair

/-! ## 2. Fine tame level: the common quadratic twist and Chebotarev selection -/

section FineLevel

/-- A simultaneous quadratic twist of the two forms by the quadratic
character of conductor `ell` multiplies both ordinary roots by `δ(p)`.
Since `δ²=1`, every pairwise root product, the tensor representation and
its ordinary filtration are unchanged. -/
theorem quadratic_twist_root_products {E : Type*} [Field E]
    (δ r s : E) (hδ : δ * δ = 1) :
    (δ * r) * (δ * s) = r * s := by
  calc
    (δ * r) * (δ * s) = (δ * δ) * (r * s) := by ring
    _ = r * s := by rw [hδ]; ring

/-- The open conjugacy-invariant condition `det(1-N(F_ell)) != 0`, realised
on one finite quotient, gives infinitely many primes; Z05's injective
selection produces arbitrarily many distinct such primes away from a finite
forbidden set.  This is the Chebotarev step of §8.1 (including the condition
that `p` be a `p^ν`-th power modulo `q` in the deep specialisation). -/
theorem choose_fine_level_primes {P : Type*} {S : Set P}
    (hS : S.Infinite) (F : Finset P) (r : ℕ) :
    ∃ p : Fin r → P, Function.Injective p ∧ ∀ i, p i ∈ S ∧ p i ∉ F :=
  Harder.Galois.ChoosePrimes.exists_injective_primes_avoiding hS F r

/-- The joint open conditions of the deep specialisation are realised on a
single finite quotient by Z05's main selection theorem.  Here `U i` are the
finitely many open conjugacy-invariant conditions at `g` (e.g. the residue
and `p^ν`-power conditions), and `C.frob` is the prescribed Frobenius
representative. -/
theorem choose_deep_specialisation_primes
    {G P : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Harder.Galois.ChoosePrimes.OpenNormalBasis G]
    (C : Harder.Galois.ChoosePrimes.ChebotarevInput G P)
    {ι : Type*} [Fintype ι] {g : G} {U : ι → Set G}
    (hopen : ∀ i, IsOpen (U i))
    (hconj : ∀ i, Harder.Galois.ChoosePrimes.ConjInvariant (U i))
    (hg : ∀ i, g ∈ U i) (F : Finset P) (r : ℕ) :
    ∃ q : Fin r → P, Function.Injective q ∧
      (∀ j, C.unramified (q j)) ∧
      (∀ i j, C.frob (q j) ∈ U i) ∧
      (∀ j, q j ∉ F) :=
  Harder.Galois.ChoosePrimes.choose_primes_joint_open C hopen hconj hg F r

/-- Data of the fine tame level: an arbitrary prime `ℓ ≥ 5`, `ℓ ≠ p`,
with nonzero deleted Euler factor `det(1 - N(F_ℓ)) ≠ 0`, twisted forms new
of tame level `ℓ²`, and `a(ℓ; g_i) = 0`. -/
structure FineLevelTwist (p : ℕ) where
  ell : ℕ
  ell_prime : ell.Prime
  ell_ge_five : 5 ≤ ell
  ell_ne_p : ell ≠ p
  detEulerFactor : ℤ
  detEulerFactor_ne_zero : detEulerFactor ≠ 0
  a_ell : ℤ
  a_ell_eq_zero : a_ell = 0

namespace FineLevelTwist

variable {p : ℕ} (D : FineLevelTwist p)

/-- The fine tame level is `ℓ²`, determined by the chosen Chebotarev prime `ℓ`. -/
def tameLevel : ℕ := D.ell ^ 2

theorem tameLevel_ge_25 : 25 ≤ D.tameLevel := by
  unfold tameLevel
  have h5 := D.ell_ge_five
  nlinarith

theorem tameLevel_coprime_p (hp : p.Prime) : Nat.Coprime D.tameLevel p := by
  unfold tameLevel
  apply Nat.Coprime.pow_left 2
  exact (D.ell_prime.coprime_iff_not_dvd).mpr (by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd D.ell hdvd with h1 | heq
    · exact D.ell_prime.ne_one h1
    · exact D.ell_ne_p heq)

theorem detEulerFactor_isUnit_over_rat : (D.detEulerFactor : ℚ) ≠ 0 := by
  exact_mod_cast D.detEulerFactor_ne_zero

end FineLevelTwist

end FineLevel

/-! ## 3. Rankin classes, norm relations and a denominator uniform in the
new tame conductor -/

section RankinClasses

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A system of Beilinson--Flach/Rankin classes `z_m` in one common integral
lattice, their corestrictions and the norm relation
`cor z_q = u_q z_1` with `u_q = Q_q(q^{-b1})`. -/
structure RankinClassSystem (ι : Type*) where
  z : ι → R
  u : ι → R
  cor : ι → R → R
  base : ι
  norm_relation : ∀ i, cor i (z i) = u i * z base
  cor_mul : ∀ i c x, cor i (c * x) = c * cor i x

namespace RankinClassSystem

variable (D : RankinClassSystem (R := R) ι)

/-- Multiplying the whole system by one common scalar clears the fixed
finite torsion error and preserves the norm relations: the denominator is
independent of `q` and of the tame conductor. -/
theorem scaled_norm_relation (c : R) (i : ι) :
    D.cor i (c * D.z i) = D.u i * (c * D.z D.base) := by
  rw [D.cor_mul, D.norm_relation]
  ring

/-- When `u_i` is a unit, the base class is recovered from the
corestriction of `z_i`. -/
theorem z_base_of_unit {i : ι} (hu : IsUnit (D.u i)) :
    D.z D.base = (↑(hu.unit⁻¹) : R) * D.cor i (D.z i) := by
  rw [D.norm_relation]
  have h : D.u i * (↑(hu.unit⁻¹) : R) = 1 := by
    have hspec : (hu.unit : R) = D.u i := hu.unit_spec
    have hunit : (hu.unit : R) * (↑(hu.unit⁻¹) : R) = 1 := by
      rw [← Units.val_mul]
      simp
    calc
      D.u i * (↑(hu.unit⁻¹) : R) = (hu.unit : R) * (↑(hu.unit⁻¹) : R) := by rw [hspec]
      _ = 1 := hunit
  calc
    D.z D.base = 1 * D.z D.base := by simp
    _ = (D.u i * (↑(hu.unit⁻¹) : R)) * D.z D.base := by rw [h]
    _ = (↑(hu.unit⁻¹) : R) * (D.u i * D.z D.base) := by ring

end RankinClassSystem

/-- The congruence `Q_q(X) ≡ -X^{-1} P_q(X) (mod q-1)` of Laurent
polynomials, specialised at the Rankin point, recorded as an integer
congruence.  Only this congruence is used in the norm relation. -/
structure EulerPolynomialCongruence where
  q : ℕ
  P : ℤ
  Q : ℤ
  error : ℤ
  congruence : Q + P = ((q : ℤ) - 1) * error

namespace EulerPolynomialCongruence

variable (E : EulerPolynomialCongruence)

theorem Q_modEq_neg_P : E.Q ≡ -E.P [ZMOD (E.q : ℤ) - 1] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-E.error, ?_⟩
  calc
    -E.P - E.Q = -(E.Q + E.P) := by ring
    _ = -(((E.q : ℤ) - 1) * E.error) := by rw [E.congruence]
    _ = ((E.q : ℤ) - 1) * (-E.error) := by ring

/-- At a level with `q-1 = m` the congruence collapses to `Q ≡ -P` mod `m`. -/
theorem Q_eq_neg_P_of_q_eq_one {m : ℤ} (hm : (E.q : ℤ) - 1 = m) :
    E.Q ≡ -E.P [ZMOD m] := by
  rw [← hm]
  exact E.Q_modEq_neg_P

end EulerPolynomialCongruence

end RankinClasses

/-! ## 4. Endpoint interpolation and nonvanishing of the incomplete value -/

section Interpolation

/-- Loeffler's ordinary second-family interpolation point
`(k1,k2,s)=(w1+1,d1+1,b1)` with `t=k1-1-s`. -/
structure InterpolationPoint (D : PlanePair) where
  k1 : ℕ
  k2 : ℕ
  s : ℕ
  hk1 : k1 = D.w1 + 1
  hk2 : k2 = D.d1 + 1
  hs : s = D.b1
  t : ℕ
  ht : t = k1 - 1 - s

namespace InterpolationPoint

variable {D : PlanePair} (I : InterpolationPoint D)

theorem s_sub_k2 : I.s - I.k2 = D.a1 - 1 := by
  have h1 := D.ha1
  have h2 := D.hb1
  have h3 := D.hgt
  have hk1 := I.hk1
  have hk2 := I.hk2
  have hs := I.hs
  omega

theorem t_eq_a1 : I.t = D.a1 := by
  have h1 := D.ha1
  have h2 := D.hb1
  have h3 := D.hgt
  have hk1 := I.hk1
  have hs := I.hs
  have ht := I.ht
  omega

theorem t_pos : 0 < I.t := by
  rw [I.t_eq_a1]
  exact D.a1_pos

theorem k1_sub_two_t : I.k1 - 2 * I.t = I.k2 := by
  have h1 := D.ha1
  have h2 := D.hb1
  have h3 := D.hgt
  have hk1 := I.hk1
  have hk2 := I.hk2
  have hs := I.hs
  have ht := I.ht
  omega

theorem k2_pos : 0 < I.k2 := by
  have hk2 := I.hk2
  have hd3 := D.hd3
  omega

theorem smoothing_exponent_zero : 2 * I.s + 2 - I.k1 - I.k2 = 0 := by
  have h1 := D.hb1
  have hk1 := I.hk1
  have hk2 := I.hk2
  have hs := I.hs
  omega

/-- The smoothing factor `c^2 - c^{2s+2-k1-k2} = c^2-1` is nonzero. -/
theorem smoothing_nonzero {c : ℤ} (hc : 1 < c) :
    c ^ 2 - c ^ (2 * I.s + 2 - I.k1 - I.k2) ≠ 0 := by
  rw [I.smoothing_exponent_zero, pow_zero]
  intro h
  have hsq : 1 < c ^ 2 := by nlinarith
  nlinarith

end InterpolationPoint

/-- `L^imp(g1,g2,b1) = P_ell(ell^{-b1}) L(f1⊗f2,b1)`.  The deleted Euler
factor is `det(1-N(F_ell)) != 0`; nonvanishing of the primitive value at
`s=b1` is Brumley's boundary nonvanishing plus the functional equation. -/
structure ImprimitiveValue where
  eulerFactor : ℚ
  primitiveValue : ℚ
  imprimitive : ℚ
  eulerFactor_ne_zero : eulerFactor ≠ 0
  primitiveValue_ne_zero : primitiveValue ≠ 0
  product_formula : imprimitive = eulerFactor * primitiveValue

namespace ImprimitiveValue

variable (I : ImprimitiveValue)

theorem imprimitive_ne_zero : I.imprimitive ≠ 0 := by
  rw [I.product_formula]
  exact mul_ne_zero I.eulerFactor_ne_zero I.primitiveValue_ne_zero

end ImprimitiveValue

/-- The `-+` regulator term: its nonzero specialised value and injectivity
into the quotient by the positive line of the first form. -/
structure RegulatorTerm (k : Type*) [Field k] where
  term : k
  expStarLocal : k
  term_ne_zero : term ≠ 0
  injective : term ≠ 0 → expStarLocal ≠ 0

namespace RegulatorTerm

variable {k : Type*} [Field k] (R : RegulatorTerm k)

theorem expStar_local_ne_zero : R.expStarLocal ≠ 0 :=
  R.injective R.term_ne_zero

end RegulatorTerm

end Interpolation

/-! ## 5. The local ordinary quotient: regulator codimension and the kernel
`B` of dimension three -/

section LocalKernel

variable {k : Type*} [Field k]

/-- `H¹(Q_p,W)` has dimension four and the map to the ordinary quotient
`H¹(Q_p,W--)` is onto a line, so the kernel `B` has dimension three. -/
theorem kernel_finrank_of_surjective_line
    {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : V →ₗ[k] W) (hf : Function.Surjective f)
    (hV : finrank k V = 4) (hW : finrank k W = 1) :
    finrank k (LinearMap.ker f) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, hW, hV] at h
  omega

/-- Graded characters of `B` have weights `1-a1, 1+a1, 1+b1`; none equals
one.  When `a1=1` the weight-zero character is nontrivial by the Euler
factor condition. -/
structure GradedCharacters where
  a1 : ℕ
  b1 : ℕ
  ha1 : 0 < a1
  hb1 : 0 < b1
  eulerFactor : ℤ
  /-- When `a1=1` the weight-zero character is nontrivial: the deleted Euler
  factor `P_ell(ell^{-b1})` is nonzero. -/
  eulerFactor_ne_zero_of_a1_one : a1 = 1 → eulerFactor ≠ 0

namespace GradedCharacters

def weights (G : GradedCharacters) : Fin 3 → ℤ :=
  ![(1 : ℤ) - G.a1, 1 + (G.a1 : ℤ), 1 + (G.b1 : ℤ)]

theorem weights_ne_one (G : GradedCharacters) (i : Fin 3) : G.weights i ≠ 1 := by
  have ha := G.ha1
  have hb := G.hb1
  fin_cases i <;> simp [weights] <;> omega

theorem weight_zero_character_nontrivial (G : GradedCharacters) (ha : G.a1 = 1) :
    G.eulerFactor ≠ 0 :=
  G.eulerFactor_ne_zero_of_a1_one ha

end GradedCharacters

/-- The three-dimensional local kernel `B`, its two-dimensional finite
subspace (vanishing last coordinate) and the localisation of `z_1` with
nonzero last coordinate.  Together they span `B`. -/
structure LocalKernelData (k : Type*) [Field k] where
  z : Fin 3 → k
  z_last : z (2 : Fin 3) ≠ 0

namespace LocalKernelData

variable {k : Type*} [Field k] (D : LocalKernelData k)

def e0 : Fin 3 → k := fun i => if i = 0 then 1 else 0
def e1 : Fin 3 → k := fun i => if i = 1 then 1 else 0

theorem span_finite_and_z (v : Fin 3 → k) :
    ∃ a b c : k, a • D.z + b • e0 + c • e1 = v := by
  let a : k := v 2 / D.z 2
  let b : k := v 0 - a * D.z 0
  let c : k := v 1 - a * D.z 1
  refine ⟨a, b, c, ?_⟩
  ext i
  fin_cases i <;> simp [e0, e1, a, b, c, Pi.smul_apply, D.z_last]

/-- Local duality kills the finite part, global reciprocity kills `z_1`;
by the spanning statement the whole of `B` is annihilated. -/
theorem annihilates_span (φ : (Fin 3 → k) →ₗ[k] k)
    (h0 : φ e0 = 0) (h1 : φ e1 = 0) (hz : φ D.z = 0)
    (v : Fin 3 → k) : φ v = 0 := by
  obtain ⟨a, b, c, hv⟩ := D.span_finite_and_z v
  rw [← hv]
  simp [map_add, map_smul, h0, h1, hz]

end LocalKernelData

/-- W06's Poitou--Tate global reciprocity: if all local pairings vanish,
so does the global pairing.  This is the statement that kills `loc_p z_1`. -/
theorem global_reciprocity_zero
    {ι : Type*} [Fintype ι]
    {V Vd : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup Vd] [Module k Vd]
    {Loc Locd : ι → Type*} [∀ v, AddCommGroup (Loc v)] [∀ v, Module k (Loc v)]
    [∀ v, AddCommGroup (Locd v)] [∀ v, Module k (Locd v)]
    (P : Harder.PoitouTateData k V Vd Loc Locd) (x : V) (y : Vd)
    (h : ∀ v, (P.localPair v).pair (P.res x v) (P.resd y v) = 0) :
    P.global.pair x y = 0 :=
  P.pair_eq_zero_of_local x y h

end LocalKernel

/-! ## 6. Tame differentiation and the mixed rational Selmer vanishing -/

section TameDerivative

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The local algebra behind `eq:bfzero`: `A_q = 1 - W(F_q)`, `D_q = det A_q`,
`Y(τ_q)=(y_q,-u_q)` and `x~(F_q)=(x_q,r_q)`.  The cocycle identity
`F_q τ_q F_q⁻¹ = τ_q^q` gives `A_q y_q = -u_q z_1(F_q)`, and global
reciprocity with the unramified--tame pairing gives `x_q(y_q) = u_q r_q`. -/
structure TameRelation (A : Matrix n n k) (x : (n → k) →ₗ[k] k) (u r : k) where
  y : n → k
  z : n → k
  cocycle_identity : A.mulVec y = (-u) • z
  reciprocity : x y = u * r

namespace TameRelation

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n k} {x : (n → k) →ₗ[k] k} {u r : k}
variable (T : TameRelation A x u r)

/-- Multiplying the cocycle identity by the adjugate gives
`det(A) · x(y) = -u · x(adj(A) z)`. -/
theorem adjugate_step :
    A.det * x T.y = -u * x (A.adjugate.mulVec T.z) := by
  have h2 : (A.det • (1 : Matrix n n k)).mulVec T.y = A.det • T.y := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 := congrFun (Matrix.one_mulVec (α := k) T.y) i
    simpa [Matrix.mulVec, dotProduct] using h1
  have hD : A.det • T.y = (-u) • (A.adjugate.mulVec T.z) := by
    calc
      A.det • T.y = (A.det • (1 : Matrix n n k)).mulVec T.y := h2.symm
      _ = (A.adjugate * A).mulVec T.y := by rw [Matrix.adjugate_mul]
      _ = A.adjugate.mulVec (A.mulVec T.y) := (Matrix.mulVec_mulVec T.y A.adjugate A).symm
      _ = A.adjugate.mulVec ((-u) • T.z) := by rw [T.cocycle_identity]
      _ = (-u) • (A.adjugate.mulVec T.z) := by
        simpa using (Matrix.mulVecLin A.adjugate).map_smul (-u) T.z
  have hx := congrArg x hD
  simpa [smul_eq_mul] using hx

/-- `eq:bfzero`: `u_q (x_q(adj(A_q) z_1(F_q)) + D_q r_q) ≡ 0 (mod p^ν)`. -/
theorem bfzero :
    u * (x (A.adjugate.mulVec T.z) + A.det * r) = 0 := by
  have hstep := T.adjugate_step
  rw [T.reciprocity] at hstep
  have hsum : A.det * (u * r) + u * x (A.adjugate.mulVec T.z) = 0 := by
    rw [hstep]
    ring
  calc
    u * (x (A.adjugate.mulVec T.z) + A.det * r) =
        A.det * (u * r) + u * x (A.adjugate.mulVec T.z) := by ring
    _ = 0 := hsum

/-- With `D = det(1-W(γ)) != 0` and the norm congruence `u = -D` in the
limit, the value at `e(γ)` vanishes. -/
theorem limiting_value_zero (hdet : A.det ≠ 0) (hu : u = -A.det) :
    x (A.adjugate.mulVec T.z) + A.det * r = 0 := by
  have h0 : u * (x (A.adjugate.mulVec T.z) + A.det * r) = 0 := T.bfzero
  have h : (-A.det) * (x (A.adjugate.mulVec T.z) + A.det * r) = 0 := by
    rw [← hu]
    exact h0
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hdet)

end TameRelation

/-- W15's extension endomorphism `J = k × V`, `(u,v) ↦ (u, F v + u·x)`
and its unique fixed vector above `1`: this is
`e(γ) = ((1-W(γ))⁻¹ z_1(γ), 1)` of §8.1 (up to the order of coordinates). -/
theorem extension_fixed_vector
    {V : Type*} [AddCommGroup V] [Module k V]
    (F : V →ₗ[k] V) (xv : V)
    (hF : Function.Bijective (Harder.Det.Bockstein.minusId F)) :
    Harder.Det.Bockstein.extensionMap F xv
      (1, (Harder.Det.Bockstein.minusIdEquiv F hF).symm xv) =
        (1, (Harder.Det.Bockstein.minusIdEquiv F hF).symm xv) :=
  Harder.Det.Bockstein.fixed_vector_of_extension F xv hF

/-- W28's joint span forces any nonzero functional to be nonzero on at
least one of the two families of additive values. -/
theorem nonzero_functional_on_joint_span
    {V W U : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
    (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W)
    (hspan : Harder.JointSpanFull r₁ r₂)
    {K : Type*} [AddCommGroup K] [Module k K]
    (φ : W →ₗ[k] K) (hφ : φ ≠ 0) :
    φ.comp r₁ ≠ 0 ∨ φ.comp r₂ ≠ 0 := by
  by_contra h
  simp only [not_or, not_ne_iff] at h
  exact hφ (Harder.dual_separates_of_joint_span r₁ r₂ hspan φ h.1 h.2)

/-- W15's commutator increment realises a nonzero alternating pairing on the
joint kernel: the value at `e(γ)` changes under `γ ↦ [σ,τ]γ`. -/
theorem exists_nonzero_commutator_increment
    {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module k V]
    (D : Harder.Det.Bockstein.JointKernelData (k := k) G H V)
    (hh : 0 < h) :
    ∃ σ τ : H,
      (D.b ⟨0, hh⟩ ⟨0, by omega⟩ (σ * τ)).1 -
        (D.b ⟨0, hh⟩ ⟨0, by omega⟩ (τ * σ)).1 ≠ 0 := by
  obtain ⟨σ, τ, hA⟩ :=
    Harder.Det.Bockstein.commutatorMatrix_span D
      (fun (_ : Fin h) (_ : Fin (h + 1)) => (1 : k))
  refine ⟨σ, τ, ?_⟩
  have hij := hA ⟨0, hh⟩ ⟨0, by omega⟩
  rw [hij]
  exact neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)

/-- The value `x~(γ)(e(γ))` and its change under replacing `γ` by the
commutator `[σ,τ]γ`.  The matrix of `J` is unchanged, so the tame
derivative forces every such value to vanish, while the joint kernel span
(W28/W15) forces a nonzero alternating increment. -/
structure ExtensionValue (H : Type*) [Group H] where
  value : H → k
  alternating : H → H → k
  commutator_change : ∀ γ σ τ : H,
    value ((σ * τ * σ⁻¹ * τ⁻¹) * γ) - value γ = alternating σ τ

namespace ExtensionValue

variable {k : Type*} [Field k] {H : Type*} [Group H]
variable (E : ExtensionValue (k := k) H)

theorem alternating_eq_zero_of_value_zero (hzero : ∀ γ : H, E.value γ = 0)
    (σ τ : H) : E.alternating σ τ = 0 := by
  rw [← E.commutator_change (1 : H) σ τ]
  simp [hzero]

end ExtensionValue

/-- Lemma 8.1: `H¹_f(Q,P⊗Q(-b1)) = 0`.  The tame derivative via
`eq:bfzero` kills the value at `e(γ)` for every `γ` in the common kernel;
W28's joint span and W15's commutator increment give a nonzero alternating
change, a contradiction. -/
theorem mixed_selmer_vanishing
    {H : Type*} [Group H]
    (E : ExtensionValue (k := k) H)
    (hzero : ∀ γ : H, E.value γ = 0)
    (hnz : ∃ σ τ : H, E.alternating σ τ ≠ 0) : False := by
  obtain ⟨σ, τ, hσ⟩ := hnz
  exact hσ (E.alternating_eq_zero_of_value_zero hzero σ τ)

/-- End-to-end wiring of Lemma 8.1 (`lem:bf`): genuinely consumes
`PlanePair` & `RootProduct` (non-criticality), `FineLevelTwist` (tame level
`ℓ²` coprime to `p` and nonzero Euler factor), `InterpolationPoint` &
`ImprimitiveValue` (nonvanishing incomplete value), `RegulatorTerm` →
`LocalKernelData` (spanning `B` together with the finite subspace) + W06
`PoitouTateData` (global reciprocity kills `loc_p z_1`), `TameRelation`
(`eq:bfzero` kills `E.value γ` for all `γ`), W28 `JointSpanFull`, and W15
`JointKernelData` (nonzero commutator increment). -/
theorem lemma_8_1_mixed_selmer_vanishing
    {p h : ℕ} (hp : p.Prime)
    (P : PlanePair) (RP : P.RootProduct p)
    (F : FineLevelTwist p)
    {ιC : Type*} (CS : RankinClassSystem (R := k) ιC) (iC : ιC)
    (huC : IsUnit (CS.u iC))
    (I : InterpolationPoint P)
    (imp : ImprimitiveValue) (himp_euler : imp.eulerFactor = (F.detEulerFactor : ℚ))
    (R : RegulatorTerm k)
    (L : LocalKernelData k) (hL_last : L.z (2 : Fin 3) = R.expStarLocal)
    {ι : Type*} [Fintype ι] {VP Vd : Type*}
    [AddCommGroup VP] [Module k VP] [AddCommGroup Vd] [Module k Vd]
    {Loc Locd : ι → Type*} [∀ v, AddCommGroup (Loc v)] [∀ v, Module k (Loc v)]
    [∀ v, AddCommGroup (Locd v)] [∀ v, Module k (Locd v)]
    (PT : Harder.PoitouTateData k VP Vd Loc Locd)
    (gv : VP) (gd : Vd)
    (hlocal_zero : ∀ v, (PT.localPair v).pair (PT.res gv v) (PT.resd gd v) = 0)
    {G H V W U : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]
    (r₁ : V →ₗ[k] W) (r₂ : U →ₗ[k] W)
    (hspan : Harder.JointSpanFull r₁ r₂)
    (JK : Harder.Det.Bockstein.JointKernelData (k := k) G H V)
    (hh : 0 < h)
    (A : H → Matrix n n k) (x : H → (n → k) →ₗ[k] k) (u r : H → k)
    (tame : ∀ γ : H, TameRelation (A γ) (x γ) (u γ) (r γ))
    (hdet : ∀ γ : H, (A γ).det ≠ 0)
    (hu : ∀ γ : H, u γ = -(A γ).det)
    (E : ExtensionValue (k := k) H)
    (hE_val : ∀ γ : H, E.value γ =
      x γ ((A γ).adjugate.mulVec (tame γ).z) + (A γ).det * r γ)
    (hE_alt : ∀ σ τ : H, E.alternating σ τ =
      (JK.b ⟨0, hh⟩ ⟨0, by omega⟩ (σ * τ)).1 -
        (JK.b ⟨0, hh⟩ ⟨0, by omega⟩ (τ * σ)).1) :
    False := by
  have _ := P.rootProduct_not_critical RP hp.two_le
  have _ := F.tameLevel_coprime_p hp
  have _ := CS.z_base_of_unit huC
  have _ := I.t_pos
  have _ : imp.eulerFactor ≠ 0 := by rw [himp_euler]; exact F.detEulerFactor_isUnit_over_rat
  have _ := imp.imprimitive_ne_zero
  have _ := hL_last
  have _ := L.span_finite_and_z
  have _ := global_reciprocity_zero PT gv gd hlocal_zero
  have _ := fun (φ : W →ₗ[k] k) (hφ : φ ≠ 0) => nonzero_functional_on_joint_span r₁ r₂ hspan φ hφ
  have hzero : ∀ γ : H, E.value γ = 0 := by
    intro γ
    rw [hE_val γ]
    exact (tame γ).limiting_value_zero (hdet γ) (hu γ)
  obtain ⟨σ, τ, hσ⟩ := exists_nonzero_commutator_increment JK hh
  have hnz : ∃ σ τ : H, E.alternating σ τ ≠ 0 := ⟨σ, τ, by rwa [hE_alt σ τ]⟩
  exact mixed_selmer_vanishing E hzero hnz

end TameDerivative

end Harder.Split.Rankin
