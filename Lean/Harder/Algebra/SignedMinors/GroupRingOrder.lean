import Mathlib

open scoped BigOperators

namespace Harder

noncomputable section

/-! # Order bound for the finite group-ring defining relations

This module formalises the first half of item 5 of W02 (§3.1 of the project plan):
every defining relation `(1 + Y_i)^(p^ν) - 1` of the truncated group ring lies in
the `(ν+1)`-st power of the ideal `(p, Y)`. The proof uses the `p`-adic valuation
of binomial coefficients `p^ν.choose k` (Kummer's theorem): it is at least
`ν - padicValNat p k`, and `k - padicValNat p k ≥ 1` for `k ≥ 1`. -/

section PadicBound

lemma padicValNat_choose_pow_ge (p : ℕ) [Fact p.Prime] (ν k : ℕ)
    (hk : 0 < k) (hkn : k ≤ p ^ ν) :
    ν - padicValNat p k ≤ padicValNat p ((p ^ ν).choose k) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [padicValNat_choose (b := ν + 1) hkn (by rw [Nat.log_pow hp1 ν]; omega)]
  let S := Finset.Ico 1 (ν + 1)
  let D := S.filter (fun i => ¬ p ^ i ∣ k)
  let C := S.filter (fun i => p ^ i ≤ k % p ^ i + (p ^ ν - k) % p ^ i)
  have hDC : D ⊆ C := by
    intro i hi
    simp only [C, D, Finset.mem_filter, S, Finset.mem_Ico] at hi ⊢
    rcases hi with ⟨⟨hi1, hi2⟩, hndiv⟩
    have hiν : i ≤ ν := by omega
    have hbmod : k % p ^ i ≠ 0 := fun h => hndiv (Nat.dvd_of_mod_eq_zero h)
    have hpdiv : p ^ i ∣ p ^ ν := pow_dvd_pow p hiν
    have hmod : (k % p ^ i + (p ^ ν - k) % p ^ i) % p ^ i = 0 := by
      rw [← Nat.add_mod, add_comm, Nat.sub_add_cancel hkn, Nat.mod_eq_zero_of_dvd hpdiv]
    have hdvdsum : p ^ i ∣ k % p ^ i + (p ^ ν - k) % p ^ i :=
      Nat.dvd_of_mod_eq_zero hmod
    have hsumpos : 0 < k % p ^ i + (p ^ ν - k) % p ^ i := by
      by_contra hnot
      have hz : k % p ^ i + (p ^ ν - k) % p ^ i = 0 := Nat.eq_zero_of_not_pos hnot
      have hk0 : k % p ^ i = 0 := (Nat.add_eq_zero_iff.mp hz).1
      exact hbmod hk0
    exact ⟨⟨hi1, hi2⟩, Nat.le_of_dvd hsumpos hdvdsum⟩
  have ha : padicValNat p k ≤ ν :=
    (padicValNat_le_nat_log k).trans (by
      simpa [Nat.log_pow hp1 ν] using (Nat.log_mono_right (b := p) hkn))
  have hcardD : D.card = ν - padicValNat p k := by
    have hfilter : D = Finset.Ico (padicValNat p k + 1) (ν + 1) := by
      ext i
      simp only [D, S, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨_hi1, hi2⟩, hndiv⟩
        have hnle : ¬ i ≤ padicValNat p k := by
          intro hle
          exact hndiv ((padicValNat_dvd_iff_le (Nat.ne_of_gt hk)).mpr hle)
        exact ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hnle), hi2⟩
      · rintro ⟨hi1, hi2⟩
        refine ⟨⟨by omega, hi2⟩, ?_⟩
        intro hdiv
        have hle : padicValNat p k < i := Nat.lt_of_succ_le hi1
        exact (not_le_of_gt hle) ((padicValNat_dvd_iff_le (Nat.ne_of_gt hk)).mp hdiv)
    rw [hfilter]
    simp
  exact hcardD ▸ Finset.card_le_card hDC

lemma padicValNat_lt_self (p : ℕ) {k : ℕ} (hk : 0 < k) :
    padicValNat p k < k :=
  (padicValNat_le_nat_log k).trans_lt (Nat.log_lt_self p (Nat.ne_of_gt hk))

lemma dvd_choose_pow_of_pos_le (p : ℕ) [Fact p.Prime] (ν k : ℕ)
    (hk : 0 < k) (hkn : k ≤ p ^ ν) :
    p ^ (ν - padicValNat p k) ∣ (p ^ ν).choose k := by
  have hc0 : (p ^ ν).choose k ≠ 0 := Nat.choose_ne_zero hkn
  exact (padicValNat_dvd_iff_le hc0).mpr (padicValNat_choose_pow_ge p ν k hk hkn)

end PadicBound

section RelationBound

variable {ι : Type*} [DecidableEq ι]

/-- The maximal ideal `(p, Y_i)` of the polynomial ring over `ℤ`. -/
def groupIdeal (p : ℕ) : Ideal (MvPolynomial ι ℤ) :=
  Ideal.span (Set.range (fun w : Option ι =>
    Option.elim w (MvPolynomial.C (p : ℤ)) MvPolynomial.X))

omit [DecidableEq ι] in
lemma C_p_mem_groupIdeal (p : ℕ) :
    MvPolynomial.C (p : ℤ) ∈ groupIdeal (ι := ι) p :=
  Ideal.subset_span ⟨none, rfl⟩

omit [DecidableEq ι] in
lemma X_mem_groupIdeal (p : ℕ) (i : ι) :
    MvPolynomial.X i ∈ groupIdeal (ι := ι) p :=
  Ideal.subset_span ⟨some i, rfl⟩

omit [DecidableEq ι] in
private lemma monomial_one_mem_groupIdeal_pow (p : ℕ) (d : ι →₀ ℕ) :
    MvPolynomial.monomial d (1 : ℤ) ∈ (groupIdeal (ι := ι) p) ^ d.degree := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a n d ha h ih =>
      simp only [map_add, Finsupp.degree_single]
      have hX : MvPolynomial.X a ^ n ∈ (groupIdeal (ι := ι) p) ^ n :=
        Ideal.pow_mem_pow (X_mem_groupIdeal (ι := ι) p a) n
      have hmul := Ideal.mul_mem_mul hX ih
      simpa [MvPolynomial.monomial_add_single, pow_add, add_comm, add_left_comm, add_assoc,
        mul_comm] using hmul

omit [DecidableEq ι] in
private lemma monomial_C_pow_mem_groupIdeal_pow (p : ℕ) (s : ℕ) (d : ι →₀ ℕ) :
    MvPolynomial.C ((p : ℤ) ^ s) * MvPolynomial.monomial d (1 : ℤ) ∈
      (groupIdeal (ι := ι) p) ^ (s + d.degree) := by
  have hC : MvPolynomial.C ((p : ℤ) ^ s) ∈ (groupIdeal (ι := ι) p) ^ s := by
    rw [map_pow]
    exact Ideal.pow_mem_pow (C_p_mem_groupIdeal (ι := ι) p) s
  have hmul := Ideal.mul_mem_mul hC (monomial_one_mem_groupIdeal_pow (ι := ι) p d)
  simpa [pow_add] using hmul

omit [DecidableEq ι] in
lemma binomial_term_mem_groupIdeal_pow (p : ℕ) [Fact p.Prime] (ν k : ℕ)
    (hk : 0 < k) (hkn : k ≤ p ^ ν) (i : ι) :
    MvPolynomial.C ((((p ^ ν).choose k : ℕ) : ℤ)) * (MvPolynomial.X i) ^ k ∈
      (groupIdeal (ι := ι) p) ^ (ν + 1) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ := dvd_choose_pow_of_pos_le p ν k hk hkn
  have hvν : padicValNat p k ≤ ν :=
    (padicValNat_le_nat_log k).trans (by
      simpa [Nat.log_pow hp1 ν] using (Nat.log_mono_right (b := p) hkn))
  have hsdeg : ν + 1 ≤ (ν - padicValNat p k) + k := by
    have hlt := padicValNat_lt_self p hk
    omega
  have hbase : MvPolynomial.C ((p : ℤ) ^ (ν - padicValNat p k)) *
      MvPolynomial.monomial (Finsupp.single i k) (1 : ℤ) ∈
      (groupIdeal (ι := ι) p) ^ ((ν - padicValNat p k) + k) := by
    simpa [Finsupp.degree_single] using
      (monomial_C_pow_mem_groupIdeal_pow (ι := ι) p (ν - padicValNat p k)
        (Finsupp.single i k))
  have hmem := Ideal.mul_mem_left ((groupIdeal (ι := ι) p) ^ (ν + 1))
    (MvPolynomial.C (c : ℤ)) ((Ideal.pow_le_pow_right hsdeg) hbase)
  rw [← MvPolynomial.X_pow_eq_monomial] at hmem
  simpa [hc, map_mul, mul_comm, mul_left_comm, mul_assoc] using hmem

omit [DecidableEq ι] in
/-- Every defining relation of the truncated group ring lies in `(p, Y)^(ν+1)`. -/
theorem groupRing_relation_mem_groupIdeal_pow (p : ℕ) [Fact p.Prime] (ν : ℕ) (i : ι) :
    ((1 + MvPolynomial.X i) ^ (p ^ ν) - 1 : MvPolynomial ι ℤ) ∈
      (groupIdeal (ι := ι) p) ^ (ν + 1) := by
  let term : ℕ → MvPolynomial ι ℤ := fun k =>
    MvPolynomial.C ((((p ^ ν).choose k : ℕ) : ℤ)) * (MvPolynomial.X i) ^ k
  have hexpand : ((1 + MvPolynomial.X i) ^ (p ^ ν) : MvPolynomial ι ℤ) =
      ∑ k ∈ Finset.range (p ^ ν + 1), term k := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro k hk
    simp [term, mul_comm]
  have hterm0 : term 0 = 1 := by simp [term]
  have hsplit : (∑ k ∈ Finset.range (p ^ ν + 1), term k) =
      term 0 + ∑ k ∈ Finset.Ico 1 (p ^ ν + 1), term k := by
    rw [Finset.range_eq_Ico]
    have hins : Finset.Ico 0 (p ^ ν + 1) = insert 0 (Finset.Ico 1 (p ^ ν + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert]
    simp
  rw [hexpand, hsplit, hterm0, add_sub_cancel_left]
  apply Submodule.sum_mem
  intro k hk
  simp only [Finset.mem_Ico] at hk
  exact binomial_term_mem_groupIdeal_pow p ν k (by omega) (by omega) i

end RelationBound

end
end Harder
