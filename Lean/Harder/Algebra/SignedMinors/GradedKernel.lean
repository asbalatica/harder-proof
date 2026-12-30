import Mathlib

import Harder.Algebra.SignedMinors.Basic

open scoped BigOperators Matrix

namespace Harder

/-! # Graded kernel and the fixed uniformizer initial form

This module formalises item 4 of W02 (§3.1 of the project plan): after extending
the independent linear terms to a basis of the degree-one part while fixing the
initial form `in(ϖ)` of the uniformizer, the initial matrix is obtained from the
generic matrix by a linear change of variables, and its graded kernel is the
span of its signed maximal minors.

Variables are indexed by `InitialVar h E = Option (Fin h × Fin h.succ) ⊕ E`:
`Sum.inl none` is `in(ϖ)`, `Sum.inl (some (i,j))` is the `(i,j)` matrix entry,
and `Sum.inr` collects the extra variables. -/

section LinearSubstitution

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear polynomial with coefficient vector `v`. -/
noncomputable def linPoly (v : ι → K) : MvPolynomial ι K :=
  ∑ j, MvPolynomial.C (v j) * MvPolynomial.X j

lemma linPoly_single (i : ι) (c : K) :
    linPoly (c • Pi.single i (1 : K)) = MvPolynomial.C c * MvPolynomial.X i := by
  unfold linPoly
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    simp at hi

lemma linPoly_X (i : ι) : linPoly (Pi.single i (1 : K)) = MvPolynomial.X i := by
  simpa using linPoly_single (K := K) i (1 : K)

/-- Every vector is the sum of its scalar coordinates times the coordinate vectors. -/
lemma sum_coord_single (v : ι → K) :
    (∑ j, v j • Pi.single j (1 : K)) = v := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hkj : k ≠ j := Ne.symm hjk
    simp [hkj]
  · intro hk
    simp at hk

/-- Substitution of linear polynomials composes with the underlying linear map. -/
lemma aeval_lin_linearMap (M : (ι → K) →ₗ[K] (ι → K)) (v : ι → K) :
    MvPolynomial.aeval (fun j => linPoly (M (Pi.single j (1 : K)))) (linPoly v) =
      linPoly (M v) := by
  unfold linPoly
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hMk : ∀ k : ι, (M v) k = ∑ j, v j * M (Pi.single j (1 : K)) k := by
    intro k
    have hv := sum_coord_single v
    calc
      (M v) k = (M (∑ j, v j • Pi.single j (1 : K))) k := by rw [hv]
      _ = (∑ j, v j • M (Pi.single j (1 : K))) k := by simp
      _ = ∑ j, v j * M (Pi.single j (1 : K)) k := by simp [smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul]
  simp_rw [← map_mul]
  rw [← map_sum, hMk]

/-- A linear equivalence of the variable space induces a degree-preserving algebra
automorphism of the polynomial ring. -/
noncomputable def linAlgEquiv (L : (ι → K) ≃ₗ[K] (ι → K)) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  { (MvPolynomial.aeval (fun i => linPoly (L (Pi.single i (1 : K))))) with
    invFun := MvPolynomial.aeval (fun i => linPoly (L.symm (Pi.single i (1 : K))))
    left_inv := fun p => by
      have heq : (MvPolynomial.aeval (fun i => linPoly (L.symm (Pi.single i (1 : K))))).comp
          (MvPolynomial.aeval (fun i => linPoly (L (Pi.single i (1 : K))))) =
          AlgHom.id K (MvPolynomial ι K) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
        simpa [linPoly_X] using
          (aeval_lin_linearMap (M := (L.symm : (ι → K) →ₗ[K] (ι → K)))
            (v := L (Pi.single i (1 : K))))
      exact AlgHom.congr_fun heq p
    right_inv := fun p => by
      have heq : (MvPolynomial.aeval (fun i => linPoly (L (Pi.single i (1 : K))))).comp
          (MvPolynomial.aeval (fun i => linPoly (L.symm (Pi.single i (1 : K))))) =
          AlgHom.id K (MvPolynomial ι K) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
        simpa [linPoly_X] using
          (aeval_lin_linearMap (M := (L : (ι → K) →ₗ[K] (ι → K)))
            (v := L.symm (Pi.single i (1 : K))))
      exact AlgHom.congr_fun heq p }

lemma linAlgEquiv_X (L : (ι → K) ≃ₗ[K] (ι → K)) (i : ι) :
    linAlgEquiv L (MvPolynomial.X i) = linPoly (L (Pi.single i (1 : K))) := by
  simp [linAlgEquiv]

omit [DecidableEq ι] in
lemma linPoly_add (v w : ι → K) :
    linPoly (v + w) = linPoly v + linPoly w := by
  unfold linPoly
  simp [add_mul, Finset.sum_add_distrib]

end LinearSubstitution

section Shear

variable {K : Type*} [Field K] {E : Type*} [Fintype E] [DecidableEq E]

/-- Variables of the initial (associated graded) matrix: `in(ϖ)`, the `h(h+1)`
independent matrix entries, and the extra variables. -/
abbrev InitialVar (h : ℕ) (E : Type*) := Option (Fin h × Fin h.succ) ⊕ E

/-- Embedding the ordinary generic variables into `InitialVar`, skipping `in(ϖ)`. -/
def initialEmbed (h : ℕ) (E : Type*) : GenVar h E → InitialVar h E
  | Sum.inl p => Sum.inl (some p)
  | Sum.inr e => Sum.inr e

lemma initialEmbed_injective (h : ℕ) (E : Type*) :
    Function.Injective (initialEmbed h E) := by
  intro a b hab
  cases a with
  | inl pa =>
      cases b with
      | inl pb =>
          simp [initialEmbed] at hab
          exact congrArg Sum.inl hab
      | inr eb => simp [initialEmbed] at hab
  | inr ea =>
      cases b with
      | inl pb => simp [initialEmbed] at hab
      | inr eb =>
          simp [initialEmbed] at hab
          exact congrArg Sum.inr hab

/-- The generic matrix on the `some` variables of `InitialVar`. -/
noncomputable def initialGenericMatrix (h : ℕ) :
    Matrix (Fin h) (Fin h.succ) (MvPolynomial (InitialVar h E) K) :=
  fun i j => MvPolynomial.X (Sum.inl (some (i, j)))

/-- The initial matrix whose entries are `in(A_{ij}) = a_{ij} · in(ϖ) + X_{ij}`. -/
noncomputable def initialMatrix (h : ℕ) (a : Fin h × Fin h.succ → K) :
    Matrix (Fin h) (Fin h.succ) (MvPolynomial (InitialVar h E) K) :=
  fun i j => MvPolynomial.C (a (i, j)) * MvPolynomial.X (Sum.inl none) +
    MvPolynomial.X (Sum.inl (some (i, j)))

/-- The square-zero nilpotent part of the shear fixing `in(ϖ)`. -/
noncomputable def shearNil (h : ℕ) (a : Fin h × Fin h.succ → K) :
    (InitialVar h E → K) →ₗ[K] (InitialVar h E → K) where
  toFun v w :=
    if w = Sum.inl none then
      ∑ p : Fin h × Fin h.succ, a p * v (Sum.inl (some p))
    else 0
  map_add' v₁ v₂ := by
    funext w
    by_cases hw : w = Sum.inl none
    · simp [hw, mul_add, Finset.sum_add_distrib]
    · simp [hw]
  map_smul' c v := by
    funext w
    by_cases hw : w = Sum.inl none
    · simp [hw, Finset.mul_sum, mul_left_comm]
    · simp [hw]

lemma shearNil_comp_self (h : ℕ) (a : Fin h × Fin h.succ → K) :
    (shearNil (K := K) (E := E) h a).comp (shearNil (K := K) (E := E) h a) = 0 := by
  ext v w
  by_cases hw : w = Sum.inl none
  · simp [LinearMap.comp_apply, shearNil, hw]
  · simp [shearNil, hw]

private lemma shear_mul (h : ℕ) (a : Fin h × Fin h.succ → K) :
    (1 + shearNil (K := K) (E := E) h a : Module.End K (InitialVar h E → K)) *
        (1 - shearNil (K := K) (E := E) h a) = 1 := by
  apply LinearMap.ext
  intro v
  apply funext
  intro w
  have hNN := congrFun (LinearMap.congr_fun (shearNil_comp_self (K := K) (E := E) h a) v) w
  simp only [LinearMap.comp_apply] at hNN
  simp at hNN
  simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply]
  have hlin : shearNil (K := K) (E := E) h a (v - shearNil (K := K) (E := E) h a v) =
      shearNil (K := K) (E := E) h a v -
        shearNil (K := K) (E := E) h a (shearNil (K := K) (E := E) h a v) := by
    rw [map_sub]
  rw [hlin]
  simp only [Pi.sub_apply] at hNN ⊢
  rw [hNN, sub_zero]
  ring

private lemma shear_mul' (h : ℕ) (a : Fin h × Fin h.succ → K) :
    (1 - shearNil (K := K) (E := E) h a : Module.End K (InitialVar h E → K)) *
        (1 + shearNil (K := K) (E := E) h a) = 1 := by
  apply LinearMap.ext
  intro v
  apply funext
  intro w
  have hNN := congrFun (LinearMap.congr_fun (shearNil_comp_self (K := K) (E := E) h a) v) w
  simp only [LinearMap.comp_apply] at hNN
  simp at hNN
  simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply]
  have hlin : shearNil (K := K) (E := E) h a (v + shearNil (K := K) (E := E) h a v) =
      shearNil (K := K) (E := E) h a v +
        shearNil (K := K) (E := E) h a (shearNil (K := K) (E := E) h a v) := by
    rw [map_add]
  rw [hlin]
  simp only [Pi.add_apply] at hNN ⊢
  rw [hNN, add_zero]
  ring

/-- The shear linear equivalence fixing `in(ϖ)` and shifting the matrix variables
by multiples of `in(ϖ)`. -/
noncomputable def shearEquiv (h : ℕ) (a : Fin h × Fin h.succ → K) :
    (InitialVar h E → K) ≃ₗ[K] (InitialVar h E → K) :=
  { (1 + shearNil (K := K) (E := E) h a : (InitialVar h E → K) →ₗ[K] (InitialVar h E → K)) with
    invFun := (1 - shearNil (K := K) (E := E) h a :
      (InitialVar h E → K) →ₗ[K] (InitialVar h E → K))
    left_inv := fun v => by
      have heq := congrArg (fun f : Module.End K (InitialVar h E → K) => f v) (shear_mul' h a)
      simpa [Module.End.mul_apply, Module.End.one_apply] using heq
    right_inv := fun v => by
      have heq := congrArg (fun f : Module.End K (InitialVar h E → K) => f v) (shear_mul h a)
      simpa [Module.End.mul_apply, Module.End.one_apply] using heq }

omit [Fintype E] in
lemma shearNil_single_none (h : ℕ) (a : Fin h × Fin h.succ → K) :
    shearNil (K := K) (E := E) h a (Pi.single (Sum.inl none) (1 : K)) = 0 := by
  ext w
  by_cases hw : w = Sum.inl none
  · simp [shearNil, hw]
  · simp [shearNil, hw]

omit [Fintype E] in
lemma shearNil_single_some (h : ℕ) (a : Fin h × Fin h.succ → K)
    (p : Fin h × Fin h.succ) :
    shearNil (K := K) (E := E) h a (Pi.single (Sum.inl (some p)) (1 : K)) =
      a p • Pi.single (Sum.inl none) (1 : K) := by
  ext w
  by_cases hw : w = Sum.inl none
  · subst w
    change (∑ x : Fin h × Fin h.succ,
        a x * ((Pi.single (Sum.inl (some p) : InitialVar h E) (1 : K)) :
          InitialVar h E → K) (Sum.inl (some x) : InitialVar h E)) =
      (a p • ((Pi.single (Sum.inl none : InitialVar h E) (1 : K)) :
        InitialVar h E → K)) (Sum.inl none : InitialVar h E)
    rw [Finset.sum_eq_single p]
    · simp
    · intro x _ hxp
      simp [hxp]
    · intro hp
      simp at hp
  · simp [shearNil, hw]

omit [Fintype E] in
lemma shearNil_single_inr (h : ℕ) (a : Fin h × Fin h.succ → K) (e : E) :
    shearNil (K := K) (E := E) h a (Pi.single (Sum.inr e) (1 : K)) = 0 := by
  ext w
  by_cases hw : w = Sum.inl none
  · simp [shearNil, hw]
  · simp [shearNil, hw]

lemma shearEquiv_none (h : ℕ) (a : Fin h × Fin h.succ → K) :
    shearEquiv (K := K) (E := E) h a (Pi.single (Sum.inl none) (1 : K)) =
      Pi.single (Sum.inl none) (1 : K) := by
  ext w
  simp [shearEquiv, shearNil_single_none]

lemma shearEquiv_some (h : ℕ) (a : Fin h × Fin h.succ → K)
    (p : Fin h × Fin h.succ) :
    shearEquiv (K := K) (E := E) h a (Pi.single (Sum.inl (some p)) (1 : K)) =
      Pi.single (Sum.inl (some p)) (1 : K) + a p • Pi.single (Sum.inl none) (1 : K) := by
  ext w
  simp [shearEquiv, shearNil_single_some]

/-- The induced algebra automorphism fixes `in(ϖ)` and sends the independent
variables to the entries of the initial matrix. -/
lemma initialMatrix_eq_mapMatrix (h : ℕ) (a : Fin h × Fin h.succ → K) :
    initialMatrix (K := K) (E := E) h a =
      (initialGenericMatrix (K := K) (E := E) h).map
        (linAlgEquiv (shearEquiv (K := K) (E := E) h a)).toRingHom := by
  apply Matrix.ext
  intro i j
  change initialMatrix (K := K) (E := E) h a i j =
    linAlgEquiv (shearEquiv (K := K) (E := E) h a)
      (MvPolynomial.X (Sum.inl (some (i, j))))
  rw [linAlgEquiv_X, shearEquiv_some, linPoly_add, linPoly_X, linPoly_single]
  simp only [initialMatrix]
  rw [add_comm]

end Shear

section GenericEmbedding

variable {K : Type*} [Field K] {E : Type*} [Fintype E] [DecidableEq E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generic matrix with entries `X (emb (i,j))` for an injective embedding
of the generic variables into an arbitrary variable set. -/
noncomputable def genericMatrixEmb (emb : GenVar h E → ι) :
    Matrix (Fin h) (Fin h.succ) (MvPolynomial ι K) :=
  fun i j => MvPolynomial.X (emb (Sum.inl (i, j)))

omit [Fintype E] [DecidableEq E] in
lemma initialGenericMatrix_eq_genericMatrixEmb :
    initialGenericMatrix (K := K) (E := E) h =
      genericMatrixEmb (K := K) (initialEmbed h E) := by
  ext i j
  rfl

/-- Evaluation used to detect a single maximal minor of `genericMatrixEmb`. -/
noncomputable def evalMinorEmb (emb : GenVar h E → ι) (_hinj : Function.Injective emb)
    (j : Fin h.succ) (w : ι) : K :=
  if hw : ∃ v : GenVar h E, emb v = w then
    match Classical.choose hw with
    | Sum.inl (r, c) =>
        if c = j then 0
        else if hc : ∃ r' : Fin h, j.succAbove r' = c then
          if Classical.choose hc = r then 1 else 0
        else 0
    | Sum.inr _ => 0
  else 0

omit [DecidableEq E] [Fintype ι] in
lemma evalMinorEmb_X_succAbove (emb : GenVar h E → ι) (hinj : Function.Injective emb)
    (j : Fin h.succ) (r c : Fin h) :
    evalMinorEmb (K := K) emb hinj j (emb (Sum.inl (r, j.succAbove c))) =
      if c = r then 1 else 0 := by
  have hne : j.succAbove c ≠ j := Fin.succAbove_ne j c
  have hchoose : ∀ hc : ∃ v : GenVar h E, emb v = emb (Sum.inl (r, j.succAbove c)),
      Classical.choose hc = Sum.inl (r, j.succAbove c) :=
    fun hc => hinj (Classical.choose_spec hc)
  have hchoose' : ∀ hc : ∃ r' : Fin h, j.succAbove r' = j.succAbove c,
      Classical.choose hc = c := fun hc =>
    (Fin.succAbove_right_injective (p := j)) (Classical.choose_spec hc)
  simp [evalMinorEmb, hchoose, hne, eq_comm]

/-- Evaluation ring hom used to detect a single maximal minor of `genericMatrixEmb`. -/
noncomputable def evalMinorEmbHom (emb : GenVar h E → ι) (hinj : Function.Injective emb)
    (j : Fin h.succ) : MvPolynomial ι K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (evalMinorEmb (K := K) emb hinj j)

omit [DecidableEq E] [Fintype ι] in
private lemma generic_submatrix_evalMinorEmb (emb : GenVar h E → ι)
    (_hinj : Function.Injective emb) (j : Fin h.succ) :
    ((genericMatrixEmb (K := K) emb).submatrix id j.succAbove).map
      (evalMinorEmbHom (K := K) emb _hinj j) = 1 := by
  classical
  ext r c
  simp [Matrix.map_apply, Matrix.submatrix_apply, genericMatrixEmb,
    evalMinorEmbHom, evalMinorEmb_X_succAbove, Matrix.one_apply, eq_comm]

omit [DecidableEq E] [Fintype ι] in
lemma genericMatrixEmb_signedMinor_ne_zero (emb : GenVar h E → ι)
    (hinj : Function.Injective emb) (j : Fin h.succ) :
    signedMinor (genericMatrixEmb (K := K) emb) j ≠ 0 := by
  intro hz
  let φ := evalMinorEmbHom (K := K) emb hinj j
  have hsub : ((genericMatrixEmb (K := K) emb).map φ).submatrix id j.succAbove =
      ((genericMatrixEmb (K := K) emb).submatrix id j.succAbove).map φ := by
    ext r c
    rfl
  have hdet : φ (signedMinor (genericMatrixEmb (K := K) emb) j) = (-1 : K) ^ j.val := by
    rw [← signedMinor_map φ (genericMatrixEmb (K := K) emb) j]
    unfold signedMinor
    rw [hsub, generic_submatrix_evalMinorEmb]
    simp
  rw [hz, map_zero] at hdet
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hdet.symm

omit [Fintype E] [DecidableEq E] [Fintype ι] in
private lemma degreeOf_signedMinor_emb_of_eq (emb : GenVar h E → ι)
    (hinj : Function.Injective emb) (i : Fin h) (j : Fin h.succ) :
    MvPolynomial.degreeOf (emb (Sum.inl (i, j)))
      (signedMinor (genericMatrixEmb (K := K) emb) j) = 0 := by
  unfold signedMinor
  refine le_antisymm ?_ (Nat.zero_le _)
  refine (MvPolynomial.degreeOf_mul_le (R := K) (σ := ι)
    (emb (Sum.inl (i, j))) _ _).trans ?_
  have hC : MvPolynomial.degreeOf (emb (Sum.inl (i, j)))
      ((-1 : MvPolynomial ι K) ^ j.val) = 0 := by
    simpa using (MvPolynomial.degreeOf_C (R := K) ((-1 : K) ^ j.val)
      (emb (Sum.inl (i, j))))
  rw [hC, zero_add]
  have hdet0 : MvPolynomial.degreeOf (emb (Sum.inl (i, j)))
      (((genericMatrixEmb (K := K) emb).submatrix id j.succAbove).det) = 0 := by
    apply degreeOf_det_eq_zero_of_entries
    intro r c
    have hne : emb (Sum.inl (i, j)) ≠ emb (Sum.inl (r, j.succAbove c)) := by
      intro heq
      have hp : (i, j) = (r, j.succAbove c) := Sum.inl.inj (hinj heq)
      exact Fin.succAbove_ne j c (congrArg Prod.snd hp).symm
    simp [genericMatrixEmb, MvPolynomial.degreeOf_X (R := K), hne]
  rw [hdet0]

omit [Fintype E] [DecidableEq E] [Fintype ι] in
private lemma degreeOf_signedMinor_emb_of_not_mem (emb : GenVar h E → ι) (v : ι)
    (hv : ∀ i : Fin h, ∀ j : Fin h.succ, v ≠ emb (Sum.inl (i, j))) :
    MvPolynomial.degreeOf v (signedMinor (genericMatrixEmb (K := K) emb) 0) = 0 := by
  unfold signedMinor
  refine le_antisymm ?_ (Nat.zero_le _)
  refine (MvPolynomial.degreeOf_mul_le (R := K) (σ := ι) v _ _).trans ?_
  have hC : MvPolynomial.degreeOf v
      ((-1 : MvPolynomial ι K) ^ (0 : Fin h.succ).val) = 0 := by
    simp
  rw [hC, zero_add]
  have hdet0 : MvPolynomial.degreeOf v
      (((genericMatrixEmb (K := K) emb).submatrix id (0 : Fin h.succ).succAbove).det) = 0 := by
    apply degreeOf_det_eq_zero_of_entries
    intro r c
    simp [genericMatrixEmb, MvPolynomial.degreeOf_X (R := K), hv]
  rw [hdet0]

omit [DecidableEq E] in
/-- The signed maximal minors of `genericMatrixEmb` have no common nonunit factor. -/
lemma genericMatrixEmb_signedMinors_isUnit_of_dvd (emb : GenVar h E → ι)
    (hinj : Function.Injective emb) {q : MvPolynomial ι K}
    (hq : ∀ j : Fin h.succ, q ∣ signedMinor (genericMatrixEmb (K := K) emb) j) :
    IsUnit q := by
  by_contra hnu
  have hq0 : q ≠ 0 := by
    intro hz
    subst q
    have h0 := hq 0
    rw [zero_dvd_iff] at h0
    exact genericMatrixEmb_signedMinor_ne_zero emb hinj 0 h0
  obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq0
  have hpdvdMinors : ∀ j : Fin h.succ,
      p ∣ signedMinor (genericMatrixEmb (K := K) emb) j :=
    fun j => dvd_trans hpdvd (hq j)
  have hpdeg : ∀ v : ι, MvPolynomial.degreeOf v p = 0 := by
    intro v
    by_cases hv : ∃ i : Fin h, ∃ j : Fin h.succ, v = emb (Sum.inl (i, j))
    · rcases hv with ⟨i, j, rfl⟩
      obtain ⟨q', hq'⟩ := hpdvdMinors j
      have hp0 : p ≠ 0 := by
        intro hpz
        rw [hpz, zero_mul] at hq'
        exact genericMatrixEmb_signedMinor_ne_zero emb hinj j hq'
      have hq'0 : q' ≠ 0 := by
        intro hqz
        rw [hqz, mul_zero] at hq'
        exact genericMatrixEmb_signedMinor_ne_zero emb hinj j hq'
      have hdeg := MvPolynomial.degreeOf_mul_eq (n := emb (Sum.inl (i, j))) hp0 hq'0
      rw [← hq'] at hdeg
      rw [degreeOf_signedMinor_emb_of_eq emb hinj i j] at hdeg
      omega
    · obtain ⟨q', hq'⟩ := hpdvdMinors 0
      have hp0 : p ≠ 0 := by
        intro hpz
        rw [hpz, zero_mul] at hq'
        exact genericMatrixEmb_signedMinor_ne_zero emb hinj 0 hq'
      have hq'0 : q' ≠ 0 := by
        intro hqz
        rw [hqz, mul_zero] at hq'
        exact genericMatrixEmb_signedMinor_ne_zero emb hinj 0 hq'
      have hdeg := MvPolynomial.degreeOf_mul_eq (n := v) hp0 hq'0
      rw [← hq'] at hdeg
      rw [degreeOf_signedMinor_emb_of_not_mem emb v (fun i j hij => hv ⟨i, j, hij⟩)] at hdeg
      omega
  have hpC : p = MvPolynomial.C (σ := ι) (R := K) (p.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · subst m
      rfl
    · have hmne : m ≠ 0 := Ne.symm hm
      obtain ⟨v, hv⟩ : ∃ v, 0 < m v := by
        by_contra hall
        push Not at hall
        have hzero : m = 0 := by
          ext v
          exact Nat.eq_zero_of_le_zero (hall v)
        exact hmne hzero
      have hnot : m ∉ p.support :=
        MvPolynomial.notMem_support_of_degreeOf_lt (p := p) v (by simpa [hpdeg v] using hv)
      exact MvPolynomial.notMem_support_iff.mp hnot
  have hp0' : p ≠ 0 := by
    intro hpz
    subst p
    rcases hpirr.isUnit_or_isUnit
        (by simp : (0 : MvPolynomial ι K) = 0 * 0) with hunit | hunit
    · exact not_isUnit_zero hunit
    · exact not_isUnit_zero hunit
  have hconstUnit : IsUnit (MvPolynomial.C (σ := ι) (R := K) (p.coeff 0)) := by
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp0'
      rw [hpC, hc, map_zero]
    exact (isUnit_iff_ne_zero.mpr hc0).map (MvPolynomial.C : K →+* MvPolynomial ι K)
  exact hpirr.not_isUnit (hpC ▸ hconstUnit)

private lemma map_map_symm (L : (ι → K) ≃ₗ[K] (ι → K))
    (A : Matrix (Fin h) (Fin h.succ) (MvPolynomial ι K)) :
    (A.map (linAlgEquiv L).toRingHom).map (linAlgEquiv L).symm.toRingHom = A := by
  apply Matrix.ext
  intro i j
  change (linAlgEquiv L).symm ((linAlgEquiv L) (A i j)) = A i j
  simp

lemma initialMatrix_signedMinor_ne_zero (h : ℕ) (a : Fin h × Fin h.succ → K)
    (j : Fin h.succ) :
    signedMinor (initialMatrix (K := K) (E := E) h a) j ≠ 0 := by
  let Φ := linAlgEquiv (shearEquiv (K := K) (E := E) h a)
  have hA := initialMatrix_eq_mapMatrix (K := K) (E := E) h a
  have hsm : Φ.symm.toRingHom (signedMinor (initialMatrix (K := K) (E := E) h a) j) =
      signedMinor (initialGenericMatrix (K := K) (E := E) h) j := by
    dsimp only [Φ]
    rw [← signedMinor_map (linAlgEquiv (shearEquiv (K := K) (E := E) h a)).symm.toRingHom
      (initialMatrix (K := K) (E := E) h a) j, hA]
    exact congrArg (fun M => signedMinor M j)
      (map_map_symm (shearEquiv (K := K) (E := E) h a)
        (initialGenericMatrix (K := K) (E := E) h))
  intro hz
  have hz' : Φ.symm.toRingHom (signedMinor (initialMatrix (K := K) (E := E) h a) j) = 0 := by
    rw [hz, map_zero]
  rw [hsm] at hz'
  rw [initialGenericMatrix_eq_genericMatrixEmb] at hz'
  exact genericMatrixEmb_signedMinor_ne_zero (K := K) (initialEmbed h E)
    (initialEmbed_injective h E) j hz'

/-- Graded kernel of the initial matrix: after fixing `in(ϖ)` and extending the
independent linear terms, the kernel is generated by the signed-minor column. -/
lemma initialMatrix_graded_ker (h : ℕ) (a : Fin h × Fin h.succ → K)
    {z : Fin h.succ → MvPolynomial (InitialVar h E) K}
    (hz : (initialMatrix (K := K) (E := E) h a) *ᵥ z = 0) :
    ∃ c : MvPolynomial (InitialVar h E) K,
      z = c • signedMinorVec (initialMatrix (K := K) (E := E) h a) := by
  let Φ := linAlgEquiv (shearEquiv (K := K) (E := E) h a)
  let A := initialMatrix (K := K) (E := E) h a
  let G := initialGenericMatrix (K := K) (E := E) h
  have hA : A = G.map Φ.toRingHom := initialMatrix_eq_mapMatrix (K := K) (E := E) h a
  have hsm : ∀ j, Φ.symm.toRingHom (signedMinor A j) = signedMinor G j := by
    intro j
    dsimp only [Φ, A, G] at *
    rw [← signedMinor_map (linAlgEquiv (shearEquiv (K := K) (E := E) h a)).symm.toRingHom
      (initialMatrix (K := K) (E := E) h a) j, hA]
    exact congrArg (fun M => signedMinor M j)
      (map_map_symm (shearEquiv (K := K) (E := E) h a)
        (initialGenericMatrix (K := K) (E := E) h))
  have hcop : ∀ q : MvPolynomial (InitialVar h E) K,
      (∀ j : Fin h.succ, q ∣ signedMinor A j) → IsUnit q := by
    intro q hq
    have hq' : ∀ j : Fin h.succ, Φ.symm q ∣ signedMinor G j := by
      intro j
      rw [← hsm j]
      exact map_dvd Φ.symm.toRingHom (hq j)
    have hG : G = genericMatrixEmb (K := K) (initialEmbed h E) := by
      dsimp [G]
      exact initialGenericMatrix_eq_genericMatrixEmb
    rw [hG] at hq'
    have hu' := genericMatrixEmb_signedMinors_isUnit_of_dvd (K := K)
      (initialEmbed h E) (initialEmbed_injective h E) hq'
    have hu : IsUnit (Φ (Φ.symm q)) := hu'.map Φ.toRingHom
    simpa using hu
  have hj0 : signedMinor A 0 ≠ 0 := initialMatrix_signedMinor_ne_zero (K := K) (E := E) h a 0
  exact integral_ker_eq_span_signedMinor hcop 0 hj0 hz

end GenericEmbedding

end Harder
