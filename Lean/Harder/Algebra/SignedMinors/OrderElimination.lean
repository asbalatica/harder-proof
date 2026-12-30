import Mathlib

import Harder.Algebra.SignedMinors.GradedKernel

open scoped BigOperators Matrix

namespace Harder

noncomputable section

/-! # Order-by-order elimination of the signed-minor kernel

This module formalises the second half of item 5 of W02 (§3.1 of the project
plan): if `A z ≡ 0` to order `ν+1`, where `A` is the initial matrix with
independent linear terms and `D` is its signed-minor column, then `z ≡ G D` to
order `ν`. The proof proceeds by induction on the order, subtracting at each
step a homogeneous multiple of `D` killing the leading homogeneous component. -/

section Filtration

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `orderAtLeast n p` means that `p` has no monomials of total degree `< n`. -/
def orderAtLeast (n : ℕ) (p : MvPolynomial ι K) : Prop :=
  ∀ d : ι →₀ ℕ, d.degree < n → p.coeff d = 0

omit [Fintype ι] [DecidableEq ι] in
lemma orderAtLeast_zero (n : ℕ) : orderAtLeast n (0 : MvPolynomial ι K) := by
  intro d hd
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma orderAtLeast_add {n : ℕ} {p q : MvPolynomial ι K}
    (hp : orderAtLeast n p) (hq : orderAtLeast n q) :
    orderAtLeast n (p + q) := by
  intro d hd
  simp [hp d hd, hq d hd]

omit [Fintype ι] [DecidableEq ι] in
lemma orderAtLeast_sub {n : ℕ} {p q : MvPolynomial ι K}
    (hp : orderAtLeast n p) (hq : orderAtLeast n q) :
    orderAtLeast n (p - q) := by
  intro d hd
  simp [hp d hd, hq d hd]

omit [Fintype ι] [DecidableEq ι] in
lemma orderAtLeast_C_mul {n : ℕ} (c : K) {p : MvPolynomial ι K}
    (hp : orderAtLeast n p) :
    orderAtLeast n (MvPolynomial.C c * p) := by
  intro d hd
  simp [hp d hd]

omit [Fintype ι] [DecidableEq ι] in
lemma orderAtLeast_of_isHomogeneous {d : ℕ} {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous d) :
    orderAtLeast d p := by
  intro m hm
  exact hp.coeff_eq_zero (ne_of_lt hm)

omit [Fintype ι] [DecidableEq ι] in
lemma orderAtLeast_succ_iff (n : ℕ) (p : MvPolynomial ι K) :
    orderAtLeast (n + 1) p ↔
      orderAtLeast n p ∧ MvPolynomial.homogeneousComponent n p = 0 := by
  constructor
  · intro hp
    refine ⟨fun d hd => hp d (by omega), ?_⟩
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hdn
    · exact hp d (by omega)
    · rfl
  · rintro ⟨hp, hcomp⟩ d hd
    by_cases hdn : d.degree = n
    · have hc := congrArg (fun f : MvPolynomial ι K => f.coeff d) hcomp
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hc
      simp [hdn] at hc
      exact hc
    · exact hp d (by omega)

omit [Fintype ι] in
lemma coeff_mul_eq_zero_of_orderAtLeast {a b : ℕ} {p q : MvPolynomial ι K}
    (hp : orderAtLeast a p) (hq : orderAtLeast b q)
    {d : ι →₀ ℕ} (hd : d.degree < a + b) :
    (p * q).coeff d = 0 := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = d.degree := by
    rw [← hx, map_add]
  by_cases h1 : a ≤ x.1.degree
  · have h2 : x.2.degree < b := by omega
    rw [hq x.2 h2, mul_zero]
  · have h1' : x.1.degree < a := by omega
    rw [hp x.1 h1', zero_mul]

omit [Fintype ι] in
lemma orderAtLeast_mul {a b : ℕ} {p q : MvPolynomial ι K}
    (hp : orderAtLeast a p) (hq : orderAtLeast b q) :
    orderAtLeast (a + b) (p * q) := by
  intro d hd
  exact coeff_mul_eq_zero_of_orderAtLeast hp hq hd

omit [Fintype ι] in
lemma homogeneousComponent_mul_of_orderAtLeast {a b : ℕ} {p q : MvPolynomial ι K}
    (hp : orderAtLeast a p) (hq : orderAtLeast b q) :
    MvPolynomial.homogeneousComponent (a + b) (p * q) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : d.degree = a + b
  · simp only [hd, ↓reduceIte, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by
      rw [← hx, map_add]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = a
    · have h2 : x.2.degree = b := by omega
      simp [h1, h2]
    · have hvan : p.coeff x.1 = 0 ∨ q.coeff x.2 = 0 := by
        by_cases h1lt : x.1.degree < a
        · exact Or.inl (hp x.1 h1lt)
        · exact Or.inr (hq x.2 (by omega))
      rcases hvan with hvan | hvan
      · simp [hvan, h1]
      · simp [hvan]
  · simp only [hd, ↓reduceIte]
    have hhom : (MvPolynomial.homogeneousComponent a p *
        MvPolynomial.homogeneousComponent b q).IsHomogeneous (a + b) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous a p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous b q)
    exact (hhom.coeff_eq_zero hd).symm

end Filtration

section GradedElimination

variable {K : Type*} [Field K] {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private lemma det_isHomogeneous_of_entries (B : Matrix (Fin h) (Fin h)
    (MvPolynomial (InitialVar h E) K))
    (hB : ∀ r c, (B r c).IsHomogeneous 1) :
    B.det.IsHomogeneous h := by
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin h => B (σ i) i) (fun _ => 1) (by
        intro i _
        simpa using hB (σ i) i)
  have hsign : (MvPolynomial.C (σ := InitialVar h E) (R := K)
      (((Equiv.Perm.sign σ : ℤ) : K)) : MvPolynomial (InitialVar h E) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  simpa [Nat.zero_add] using hsign.mul hprod

omit [Fintype E] [DecidableEq E] in
lemma initialMatrix_entry_isHomogeneous_one (h : ℕ) (a : Fin h × Fin h.succ → K)
    (i : Fin h) (j : Fin h.succ) :
    (initialMatrix (K := K) (E := E) h a i j).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.add
  · simpa using (MvPolynomial.isHomogeneous_C_mul_X
      (a (i, j)) (Sum.inl none : InitialVar h E))
  · exact MvPolynomial.isHomogeneous_X (R := K) _

omit [Fintype E] [DecidableEq E] in
lemma signedMinorVec_initialMatrix_isHomogeneous (h : ℕ) (a : Fin h × Fin h.succ → K)
    (j : Fin h.succ) :
    (signedMinorVec (initialMatrix (K := K) (E := E) h a) j).IsHomogeneous h := by
  unfold signedMinorVec signedMinor
  have hdet := det_isHomogeneous_of_entries
    (B := (initialMatrix (K := K) (E := E) h a).submatrix id j.succAbove)
    (fun r c => initialMatrix_entry_isHomogeneous_one (K := K) (E := E) h a r (j.succAbove c))
  have hsign : ((-1 : MvPolynomial (InitialVar h E) K) ^ j.val).IsHomogeneous 0 := by
    simpa using (MvPolynomial.isHomogeneous_C (σ := InitialVar h E) (R := K)
      ((-1 : K) ^ j.val))
  simpa using hsign.mul hdet

omit [Fintype E] in
/-- If a product `c * q` is homogeneous of degree `d` and `q` is homogeneous of
degree `h`, then `c` may be replaced by its homogeneous component of degree
`d - h`. -/
private lemma exists_homogeneous_of_mul_eq_homogeneous
    {p q c : MvPolynomial (InitialVar h E) K} {d : ℕ}
    (hq : q.IsHomogeneous h) (hp : p.IsHomogeneous d) (hc : p = c * q) :
    ∃ c', c'.IsHomogeneous (d - h) ∧ p = c' * q := by
  by_cases hle : h ≤ d
  · refine ⟨MvPolynomial.homogeneousComponent (d - h) c,
      MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
    rw [hc]
    calc
      c * q = MvPolynomial.homogeneousComponent d (c * q) := by
        rw [← hc, MvPolynomial.homogeneousComponent_eq_self hp]
      _ = MvPolynomial.homogeneousComponent (d - h) c * q := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent c, Finset.sum_mul, map_sum]
        trans MvPolynomial.homogeneousComponent d
            (MvPolynomial.homogeneousComponent (d - h) c * q)
        · apply Finset.sum_eq_single (d - h)
          · intro n _ hne
            have hhom : (MvPolynomial.homogeneousComponent n c * q).IsHomogeneous (n + h) :=
              (MvPolynomial.homogeneousComponent_isHomogeneous n c).mul hq
            rw [MvPolynomial.homogeneousComponent_of_mem hhom]
            have hneq : d ≠ n + h := by
              intro heq
              apply hne
              omega
            simp [hneq]
          · intro hnot
            simp only [Finset.mem_range, not_lt] at hnot
            have hcomp0 : MvPolynomial.homogeneousComponent (d - h) c = 0 :=
              MvPolynomial.homogeneousComponent_eq_zero (d - h) c (by omega)
            simp [hcomp0]
        · rw [MvPolynomial.homogeneousComponent_of_mem
            ((MvPolynomial.homogeneousComponent_isHomogeneous (d - h) c).mul hq)]
          simp [Nat.sub_add_cancel hle]
  · refine ⟨0, MvPolynomial.isHomogeneous_zero (InitialVar h E) K (d - h), ?_⟩
    have hq_ord : orderAtLeast h q := orderAtLeast_of_isHomogeneous hq
    have hc_ord : orderAtLeast 0 c := by
      intro m hm
      omega
    have hcq_ord : orderAtLeast h (c * q) := by
      simpa using (orderAtLeast_mul (K := K) (ι := InitialVar h E)
        (a := 0) (b := h) hc_ord hq_ord)
    have hpzero : p = 0 := by
      ext m
      by_cases hmd : m.degree = d
      · rw [hc]
        exact hcq_ord m (by omega)
      · exact hp.coeff_eq_zero hmd
    rw [hpzero, zero_mul]

lemma graded_kernel_component (h : ℕ) (a : Fin h × Fin h.succ → K) (d : ℕ)
    {w : Fin h.succ → MvPolynomial (InitialVar h E) K}
    (hw : ∀ j, (w j).IsHomogeneous d)
    (hAw : (initialMatrix (K := K) (E := E) h a) *ᵥ w = 0) :
    ∃ g : MvPolynomial (InitialVar h E) K,
      g.IsHomogeneous (d - h) ∧
      ∀ j, w j = g * signedMinorVec (initialMatrix (K := K) (E := E) h a) j := by
  let A := initialMatrix (K := K) (E := E) h a
  let D := signedMinorVec A
  obtain ⟨c, hc⟩ := initialMatrix_graded_ker (K := K) (E := E) h a hAw
  have hD0hom : (D 0).IsHomogeneous h :=
    signedMinorVec_initialMatrix_isHomogeneous (K := K) (E := E) h a 0
  have hw0 : w 0 = c * D 0 := by
    simpa [D, smul_eq_mul] using congrFun hc 0
  obtain ⟨g, hghom, hg0⟩ := exists_homogeneous_of_mul_eq_homogeneous
    (K := K) (E := E) (h := h) (d := d) (q := D 0) (p := w 0) (c := c)
    hD0hom (hw 0) hw0
  have hD0ne : D 0 ≠ 0 := initialMatrix_signedMinor_ne_zero (K := K) (E := E) h a 0
  have hmul : (c - g) * D 0 = 0 := by
    rw [sub_mul, ← hw0, ← hg0, sub_self]
  have hcg : c = g := by
    have hdiff : c - g = 0 := (mul_eq_zero.mp hmul).resolve_right hD0ne
    exact sub_eq_zero.mp hdiff
  refine ⟨g, hghom, ?_⟩
  intro j
  have hwj : w j = c * D j := by
    simpa [D, smul_eq_mul] using congrFun hc j
  simpa [D, hcg] using hwj

/-- Order-by-order elimination: if `A z` vanishes to order `ν + 1`, then `z`
agrees with a scalar multiple of the signed-minor column `D` modulo order `ν`. -/
lemma orderElimination (h : ℕ) (a : Fin h × Fin h.succ → K) (ν : ℕ)
    {z : Fin h.succ → MvPolynomial (InitialVar h E) K}
    (hz : ∀ i, orderAtLeast (ν + 1)
      (∑ j, initialMatrix (K := K) (E := E) h a i j * z j)) :
    ∃ G : MvPolynomial (InitialVar h E) K,
      ∀ j, orderAtLeast ν
        (z j - G * signedMinorVec (initialMatrix (K := K) (E := E) h a) j) := by
  let A := initialMatrix (K := K) (E := E) h a
  let D := signedMinorVec A
  have hAD : A *ᵥ D = 0 := signedMinor_mulVec_eq_zero A
  have hentry : ∀ i j, orderAtLeast 1 (A i j) := fun i j =>
    orderAtLeast_of_isHomogeneous
      (initialMatrix_entry_isHomogeneous_one (K := K) (E := E) h a i j)
  have hentry_hom : ∀ i j, (A i j).IsHomogeneous 1 := fun i j =>
    initialMatrix_entry_isHomogeneous_one (K := K) (E := E) h a i j
  have hmain : ∀ n ≤ ν, ∃ G : MvPolynomial (InitialVar h E) K,
      ∀ j, orderAtLeast n (z j - G * D j) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨0, ?_⟩
        intro j d hd
        omega
    | succ n ih =>
        intro hn
        obtain ⟨G, hG⟩ := ih (by omega)
        let z' : Fin h.succ → MvPolynomial (InitialVar h E) K :=
          fun j => z j - G * D j
        let w : Fin h.succ → MvPolynomial (InitialVar h E) K :=
          fun j => MvPolynomial.homogeneousComponent n (z' j)
        have hG' : ∀ j, orderAtLeast n (z' j) := by
          intro j
          simpa [z'] using hG j
        have hw_hom : ∀ j, (w j).IsHomogeneous n := fun j =>
          MvPolynomial.homogeneousComponent_isHomogeneous n (z' j)
        have hz'_succ_order : ∀ j, orderAtLeast (n + 1) (z' j - w j) := by
          intro j
          rw [orderAtLeast_succ_iff]
          refine ⟨orderAtLeast_sub (hG' j)
            (orderAtLeast_of_isHomogeneous (hw_hom j)), ?_⟩
          change MvPolynomial.homogeneousComponent n
            (z' j - MvPolynomial.homogeneousComponent n (z' j)) = 0
          rw [map_sub, MvPolynomial.homogeneousComponent_eq_self (hw_hom j), sub_self]
        have hrow0 : ∀ i, ∑ j, A i j * D j = 0 := by
          intro i
          have hrow := congrFun hAD i
          simpa [Matrix.mulVec, dotProduct, A, D] using hrow
        have hAw : A *ᵥ w = 0 := by
          funext i
          change ∑ j, A i j * w j = 0
          have hGD : (∑ j, A i j * (G * D j)) = 0 := by
            calc
              ∑ j, A i j * (G * D j) = ∑ j, G * (A i j * D j) := by
                apply Finset.sum_congr rfl
                intro j _
                ring
              _ = G * (∑ j, A i j * D j) := by rw [Finset.mul_sum]
              _ = 0 := by rw [hrow0 i, mul_zero]
          have hz'_eq : (∑ j, A i j * z' j) = ∑ j, A i j * z j := by
            simp only [z', mul_sub, Finset.sum_sub_distrib, hGD, sub_zero]
          have hcomp : MvPolynomial.homogeneousComponent (n + 1)
              (∑ j, A i j * z' j) = ∑ j, A i j * w j := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro j _
            simpa [w, Nat.add_comm 1 n,
              MvPolynomial.homogeneousComponent_eq_self (hentry_hom i j)]
              using homogeneousComponent_mul_of_orderAtLeast (hentry i j) (hG' j)
          have hord : orderAtLeast (ν + 1) (∑ j, A i j * z' j) := by
            rw [hz'_eq]
            exact hz i
          have hzero : MvPolynomial.homogeneousComponent (n + 1)
              (∑ j, A i j * z' j) = 0 := by
            ext d
            rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
            split_ifs with hdn
            · exact hord d (by omega)
            · rfl
          exact hcomp.symm.trans hzero
        obtain ⟨g, _hghom, hgw⟩ :=
          graded_kernel_component (K := K) (E := E) h a n hw_hom hAw
        refine ⟨G + g, ?_⟩
        intro j
        have hzfinal : orderAtLeast (n + 1) (z' j - g * D j) := by
          rw [orderAtLeast_succ_iff]
          refine ⟨?_, ?_⟩
          · apply orderAtLeast_sub (hG' j)
            rw [← hgw j]
            exact orderAtLeast_of_isHomogeneous (hw_hom j)
          · rw [map_sub, ← hgw j,
              MvPolynomial.homogeneousComponent_eq_self (hw_hom j), sub_self]
        convert hzfinal using 1
        simp [z']
        ring
  exact hmain ν le_rfl

end GradedElimination

end
end Harder
