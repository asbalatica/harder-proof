import Harder.Torus.Detect.Rational
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Z09 · 幂零邻域检测与有限商中的平衡单项式

本文件对应 §8.4 的"不能丢失幂零方向"部分：

* **忠实检测（Krull 交定理）**：诺特整环中非零元素在某个有限阶邻域 `A ⧸ I^n` 中非零；
  诺特局部环上的有限模同样如此。非零元的零化理想含于闭轨道理想时，闭轨道之外的元素
  都不能杀死它，即局部化后仍非零。
* **幂零加厚**：商环 `A ⧸ I^n` 中 `I` 的像幂零，幂零因子个数有界，
  从而所有幂级数展开截断为有限和。
* **有限商中的平衡单项式**：取权 `w : ι → (κ → ℤ)`，单项式 `x^d` 的权为 `∑ dᵢ • wᵢ`。
  权为 `χ` 的分支由权为 `χ` 的单项式张成，乘法把权相加；取闭轨道为原点，其理想 `J` 由坐标生成，
  次数不小于 `n` 的单项式落在 `J^n` 中，而支撑次数 `≤ n` 的非零多项式不落在 `J^{n+1}` 中——
  有限商 `A ⧸ J^{n+1}` 的分次分支由权为 `χ`、次数 `≤ n` 的单项式的像重构（自由模），
  非约化点的低次部分与约化点一致。
-/

open scoped BigOperators

namespace Harder

section Detect

/-! ### Krull 交定理：忠实检测 -/

variable {R : Type*} [CommRing R]

/-- 诺特整环中的忠实检测：非零元素在某个有限阶邻域中非零。 -/
theorem exists_notMem_pow_of_ne_zero [IsDomain R] [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤)
    {f : R} (hf : f ≠ 0) : ∃ n : ℕ, f ∉ I ^ n := by
  by_contra hcon
  have hmem : f ∈ ⨅ i : ℕ, I ^ i := by
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    by_contra hne
    exact hcon ⟨i, hne⟩
  rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI] at hmem
  exact hf ((Submodule.eq_bot_iff _).mp rfl f hmem)

/-- 有限商族 `A ⧸ I^n` 是忠实的：每个非零元素在某个商中非零。 -/
theorem exists_quotient_ne_zero_of_ne_zero [IsDomain R] [IsNoetherianRing R] (I : Ideal R)
    (hI : I ≠ ⊤) {f : R} (hf : f ≠ 0) : ∃ n : ℕ, Ideal.Quotient.mk (I ^ n) f ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_notMem_pow_of_ne_zero I hI hf
  exact ⟨n, fun h => hn (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩

/-- 诺特局部环上有限模的忠实检测：非零元素在某个幂零邻域中非零。 -/
theorem exists_notMem_smul_pow_of_ne_zero [IsLocalRing R] [IsNoetherianRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R) (hI : I ≠ ⊤) {m : M}
    (hm : m ≠ 0) : ∃ n : ℕ, m ∉ I ^ n • (⊤ : Submodule R M) := by
  by_contra hcon
  have hmem : m ∈ ⨅ i : ℕ, (I ^ i • ⊤ : Submodule R M) := by
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    by_contra hne
    exact hcon ⟨i, hne⟩
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hI] at hmem
  exact hm ((Submodule.eq_bot_iff _).mp rfl m hmem)

/-! ### 零化子与局部化非零 -/

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `m` 的零化子理想。 -/
def annihilator (m : M) : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M m)

lemma mem_annihilator {m : M} {a : R} : a ∈ annihilator m ↔ a • m = 0 := by
  rw [annihilator, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]

/-- 非零元的零化理想含于闭轨道理想时，闭轨道之外的元素都不能杀死它（局部化后仍非零）。 -/
theorem smul_ne_zero_of_annihilator_le {I : Ideal R} {m : M} (h : annihilator m ≤ I) {s : R}
    (hs : s ∉ I) : s • m ≠ 0 := by
  intro hzero
  exact hs (h (mem_annihilator.mpr hzero))

/-- 在素理想处的局部化中该元素仍非零。 -/
theorem localizedModule_mk_ne_zero_of_annihilator_le {I : Ideal R} (hI : I.IsPrime) {m : M}
    (h : annihilator m ≤ I) : LocalizedModule.mk (S := I.primeCompl) m 1 ≠ 0 := by
  let _ := hI
  intro hzero
  have h0 : LocalizedModule.mk (S := I.primeCompl) (0 : M) 1 = 0 := by simp
  obtain ⟨u, hu⟩ := (LocalizedModule.mk_eq (S := I.primeCompl) (M := M)).mp
    (hzero.trans h0.symm)
  rw [one_smul, one_smul, smul_zero, Submonoid.smul_def] at hu
  exact u.2 (h (mem_annihilator.mpr hu))

/-! ### 幂零加厚 -/

/-- 商环中理想的像幂零。 -/
theorem nilpotent_ideal_quotient (I : Ideal R) (n : ℕ) :
    (I.map (Ideal.Quotient.mk (I ^ n))) ^ n = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_mk_eq_bot_of_le (le_refl _)]

/-- 幂零因子个数有界：`N^m = ⊥` 时任意 `m` 个 `N` 中元素之积为零。 -/
theorem prod_eq_zero_of_mem_of_pow_eq_bot {m : ℕ} (N : Ideal R) (hN : N ^ m = ⊥) (ν : Fin m → R)
    (hν : ∀ j, ν j ∈ N) : ∏ j, ν j = 0 := by
  have hmain : ∀ (m : ℕ) (ν : Fin m → R), (∀ j, ν j ∈ N) → ∏ j, ν j ∈ N ^ m := by
    intro m
    induction m with
    | zero => intro ν _; simp
    | succ m ih =>
        intro ν hν
        rw [Fin.prod_univ_castSucc, pow_succ', mul_comm]
        exact Ideal.mul_mem_mul (ih _ fun j => hν _) (hν _)
  have hmem := hmain m ν hν
  rw [hN] at hmem
  exact ((Submodule.eq_bot_iff _).mp rfl _ hmem)

/-- 幂零截断：若 `ν^m = 0`，则幂级数在第 `m` 项后消失。 -/
theorem sum_range_eq_of_pow_eq_zero (a : ℕ → R) {ν : R} {m : ℕ} (hν : ν ^ m = 0) {N : ℕ}
    (hm : m ≤ N) : (∑ n ∈ Finset.range N, a n * ν ^ n) = ∑ n ∈ Finset.range m, a n * ν ^ n := by
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hm) ?_).symm
  intro n _ hn
  have hmn : m ≤ n := le_of_not_gt fun hlt => hn (Finset.mem_range.mpr hlt)
  have : ν ^ n = 0 := pow_eq_zero_of_le hmn hν
  simp [this]

end Detect

section Balanced

open MvPolynomial

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}

/-- 单项式 `x^d` 的权 `∑ dᵢ • wᵢ`。 -/
def weightOf (w : ι → (κ → ℤ)) (d : ι →₀ ℕ) : κ → ℤ := ∑ i, d i • w i

omit [DecidableEq ι] in
lemma weightOf_add (w : ι → (κ → ℤ)) (d e : ι →₀ ℕ) :
    weightOf w (d + e) = weightOf w d + weightOf w e := by
  simp [weightOf, add_mul, Finset.sum_add_distrib]

/-- 权为 `χ` 的分支：权为 `χ` 的单项式张成的子模。 -/
noncomputable def gradedPiece (K : Type*) [Field K] (w : ι → (κ → ℤ))
    (χ : κ → ℤ) : Submodule K (MvPolynomial ι K) :=
  Submodule.span K
    (Set.range (fun d : {d : ι →₀ ℕ // weightOf w d = χ} =>
      MvPolynomial.monomial (d : ι →₀ ℕ) (1 : K)))

omit [DecidableEq ι] in
lemma monomial_mem_gradedPiece (w : ι → (κ → ℤ)) (χ : κ → ℤ) {d : ι →₀ ℕ}
    (hd : weightOf w d = χ) : MvPolynomial.monomial d 1 ∈ gradedPiece k w χ := by
  have h : MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k) ∈
      Set.range (fun d : {d : ι →₀ ℕ // weightOf w d = χ} =>
        MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) :=
    Set.mem_range_self (⟨d, hd⟩ : {d : ι →₀ ℕ // weightOf w d = χ})
  exact Submodule.subset_span h

/-- 到有限商 `A ⧸ J` 的商映射，视为 `K`-线性映射。 -/
noncomputable def quotientMap (K : Type*) [CommRing K] (A : Type*) [CommRing A] [Algebra K A]
    (J : Ideal A) : A →ₗ[K] (A ⧸ J) :=
  LinearMap.restrictScalars K (Submodule.mkQ J)

lemma quotientMap_eq_zero_iff {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {J : Ideal A}
    {x : A} : quotientMap K A J x = 0 ↔ x ∈ J := by
  show (LinearMap.restrictScalars K (Submodule.mkQ J)) x = 0 ↔ x ∈ J
  rw [← LinearMap.mem_ker, LinearMap.ker_restrictScalars, Submodule.ker_mkQ,
    Submodule.restrictScalars_mem]

omit [DecidableEq ι] in
/-- 权在乘法下可加：权 `χ`、`ψ` 的元素之积属于权 `χ + ψ` 的分支。 -/
theorem mem_gradedPiece_mul (w : ι → (κ → ℤ)) (χ ψ : κ → ℤ) {f g : MvPolynomial ι k}
    (hf : f ∈ gradedPiece k w χ) (hg : g ∈ gradedPiece k w ψ) :
    f * g ∈ gradedPiece k w (χ + ψ) := by
  have key : ∀ e : ι →₀ ℕ, weightOf w e = ψ → ∀ z ∈ gradedPiece k w χ,
      z * MvPolynomial.monomial e (1 : k) ∈ gradedPiece k w (χ + ψ) := by
    intro e he z hz
    refine Submodule.span_induction
      (p := fun z _ => z * MvPolynomial.monomial e (1 : k) ∈ gradedPiece k w (χ + ψ))
      ?_ ?_ ?_ ?_ hz
    · intro y hy
      obtain ⟨d, hd⟩ := Set.mem_range.mp hy
      subst hd
      have hw : weightOf w ((d : ι →₀ ℕ) + e) = χ + ψ := by rw [weightOf_add, d.2, he]
      show MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k) * MvPolynomial.monomial e (1 : k) ∈ _
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
      exact monomial_mem_gradedPiece (k := k) w (χ + ψ) hw
    · simp
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [add_mul]
      exact Submodule.add_mem _ hy₁ hy₂
    · intro c y _ hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c hy
  induction hg using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨e, he⟩ := Set.mem_range.mp hy
      subst he
      exact key e e.2 f hf
  | zero => simp
  | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
  | smul c y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy

omit [Fintype ι] [DecidableEq ι] in
/-- 支撑次数不超过 `n` 的非零多项式不落在原点理想的 `n+1` 次幂中：
  有限商族 `A ⧸ J^{n+1}` 在分次分支上忠实。 -/
theorem notMem_pow_idealOfVars_of_support_degreeLE (n : ℕ) {f : MvPolynomial ι k} (hf : f ≠ 0)
    (hle : ∀ d ∈ f.support, d.degree ≤ n) :
    f ∉ MvPolynomial.idealOfVars ι k ^ (n + 1) := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff]
  intro h
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hf
  have h1 := h d hd
  have h2 := hle d hd
  omega

omit [DecidableEq ι] in
set_option maxHeartbeats 1000000 in
/-- 有限商中分支的像由截断单项式张成：群表示（分次）由平衡单项式重构。 -/
theorem gradedPiece_map_eq_span (w : ι → (κ → ℤ)) (n : ℕ) (χ : κ → ℤ) :
    Submodule.map (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
      (gradedPiece k w χ)
      = Submodule.span k
        (Set.range (fun d : {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n} =>
          quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
            (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)))) := by
  rw [gradedPiece, ← Submodule.span_image]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨d, rfl⟩ := Set.mem_range.mp hy
    by_cases hd : (d : ι →₀ ℕ).degree ≤ n
    · have h : quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
          (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) ∈
          Set.range (fun d : {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n} =>
            quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
              (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k))) :=
        Set.mem_range_self
          (⟨d, d.2, hd⟩ : {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n})
      exact Submodule.subset_span h
    · rw [show quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
        (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) = 0 from
        quotientMap_eq_zero_iff.mpr ((MvPolynomial.monomial_mem_pow_idealOfVars_iff (n + 1)
          (d : ι →₀ ℕ) one_ne_zero).mpr (by simpa using hd))]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, rfl⟩
    have hi : MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k) ∈
        Set.range (fun d : {d : ι →₀ ℕ // weightOf w d = χ} =>
          MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) :=
      Set.mem_range_self (⟨d, d.2.1⟩ : {d : ι →₀ ℕ // weightOf w d = χ})
    have hi' : quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
        (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) ∈
        (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))) ''
          Set.range (fun d : {d : ι →₀ ℕ // weightOf w d = χ} =>
            MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) :=
      Set.mem_image_of_mem (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
        hi
    exact Submodule.subset_span hi'

set_option maxHeartbeats 1000000 in
/-- 截断单项式的像在有限商中线性无关：非约化点的低次部分与约化点一致。 -/
theorem linearIndependent_monomial_quotient (w : ι → (κ → ℤ)) (n : ℕ) (χ : κ → ℤ) :
    LinearIndependent k (fun d : {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n} =>
      quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
        (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k))) := by
  rw [linearIndependent_iff']
  intro s g hg d₀ hd₀
  set p : MvPolynomial ι k := ∑ d ∈ s, g d • MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k) with hp
  have hmap : quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)) p = 0 := by
    rw [hp, map_sum]
    simpa using hg
  have hpJ : p ∈ MvPolynomial.idealOfVars ι k ^ (n + 1) := quotientMap_eq_zero_iff.mp hmap
  have hcoef : p.coeff (d₀ : ι →₀ ℕ) = g d₀ := by
    rw [hp, MvPolynomial.coeff_sum]
    have hne : ∀ b ∈ s, b ≠ d₀ → (b : ι →₀ ℕ) ≠ (d₀ : ι →₀ ℕ) :=
      fun b _ hb h => hb (Subtype.ext h)
    rw [Finset.sum_eq_single_of_mem d₀ hd₀ (fun b hb hbne => by
      simp [hne b hb hbne])]
    simp
  have hzero : p.coeff (d₀ : ι →₀ ℕ) = 0 :=
    (MvPolynomial.mem_pow_idealOfVars_iff' (n + 1) p).mp hpJ (d₀ : ι →₀ ℕ) (by
      have := d₀.2.2
      simpa using this)
  rw [← hcoef, hzero]


set_option maxHeartbeats 1000000 in
/-- 有限商中的表示重构：权 `χ` 的分支在 `A ⧸ J^{n+1}` 中的像是自由模，
基为权 `χ`、次数 `≤ n` 的单项式的像。 -/
theorem exists_quotientBasis (w : ι → (κ → ℤ)) (n : ℕ) (χ : κ → ℤ) :
    Nonempty (Module.Basis {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n} k
      (Submodule.map (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
        (gradedPiece k w χ))) := by
  classical
  have hmem : ∀ d : {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n},
      quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
        (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) ∈
        Submodule.map (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
          (gradedPiece k w χ) :=
    fun d => Submodule.mem_map_of_mem (monomial_mem_gradedPiece (k := k) (d := (d : ι →₀ ℕ)) w χ d.2.1)
  have hli : LinearIndependent k
      (fun d : {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n} =>
        (⟨quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
            (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)), hmem d⟩ :
          (Submodule.map (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
            (gradedPiece k w χ)))) := by
    rw [linearIndependent_iff']
    intro s g hg d hd
    refine (linearIndependent_iff'.mp (linearIndependent_monomial_quotient w n χ)) s g ?_ d hd
    have h := congrArg (Submodule.subtype _) hg
    simpa [map_sum, LinearMap.map_smul, Submodule.subtype_apply] using h
  refine ⟨Module.Basis.mk hli ?_⟩
  rw [top_le_iff, Submodule.eq_top_iff']
  intro x
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp x.2
  have hy' : y ∈ Submodule.span k
      (Set.range (fun d : {d : ι →₀ ℕ // weightOf w d = χ} =>
        MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k))) := hy
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy'
  have hc' : (∑ d ∈ c.support, c d • MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) = y := hc
  have hmem' : ∀ d : {d : ι →₀ ℕ // weightOf w d = χ},
      quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
        (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) ∈
        Submodule.map (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
          (gradedPiece k w χ) :=
    fun d => Submodule.mem_map_of_mem (monomial_mem_gradedPiece (k := k) (d := (d : ι →₀ ℕ)) w χ d.2)
  have hx' : x = ∑ d ∈ c.support, c d • (⟨quotientMap k (MvPolynomial ι k)
      (MvPolynomial.idealOfVars ι k ^ (n + 1)) (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)),
      hmem' d⟩ :
      (Submodule.map (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
        (gradedPiece k w χ))) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rw [show (∑ d ∈ c.support, c d • quotientMap k (MvPolynomial ι k)
        (MvPolynomial.idealOfVars ι k ^ (n + 1)) (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k))) =
        quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
          (∑ d ∈ c.support, c d • MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) from by
      rw [map_sum]
      exact Finset.sum_congr rfl fun d _ => (map_smul _ _ _).symm]
    rw [hc', hyx]
  rw [hx']
  refine Submodule.sum_mem _ fun d _ => ?_
  by_cases hdeg : (d : ι →₀ ℕ).degree ≤ n
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Set.mem_range_self
      (⟨d, d.2, hdeg⟩ :
        {d : ι →₀ ℕ // weightOf w d = χ ∧ (d : ι →₀ ℕ).degree ≤ n})
  · have hz : quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
        (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)) = 0 :=
      quotientMap_eq_zero_iff.mpr ((MvPolynomial.monomial_mem_pow_idealOfVars_iff (n + 1)
        (d : ι →₀ ℕ) one_ne_zero).mpr (by simpa using hdeg))
    have hz' : (⟨quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1))
        (MvPolynomial.monomial (d : ι →₀ ℕ) (1 : k)), hmem' d⟩ :
        (Submodule.map (quotientMap k (MvPolynomial ι k) (MvPolynomial.idealOfVars ι k ^ (n + 1)))
          (gradedPiece k w χ))) = 0 := Subtype.ext hz
    rw [hz', smul_zero]
    exact Submodule.zero_mem _

end Balanced

end Harder
