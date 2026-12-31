import Mathlib

set_option linter.style.haveILetI false

open scoped TensorProduct

namespace Harder

noncomputable section

/-! # W05: continuous cochains, perfect complexes and derived base change

External sources checked (plan §01): TauCeti `3bed7e37f3c504a99e8c07e9f309540812a7aa90`
`ContCohomology` (Lean 4.36) and DeepMind PaperLib `e40841e338ca701766205118b02a9f4339ceef94`
`Selmer/Complex.lean` (Lean 4.36); neither is directly importable into the fixed
4.34.1 project. The geometric input is therefore recorded as explicit proposition
parameters (`HasPerfectModel`, `HasDerivedBaseChange`, `LowDegreeComparison`),
while the homological algebra is proved outright. -/

namespace Cohomology.Continuous

universe u v v' w w'

variable {R : Type u} [CommRing R]

/-! ## 1. Cochain complexes, shifts with signs, and mapping fibers -/

/-- A ℕ-graded cochain complex of `R`-modules. -/
structure CochainComplex (X : ℕ → Type w) [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] where
  d : ∀ n : ℕ, X n →ₗ[R] X (n + 1)
  d_sq : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0

/-- A chain map between cochain complexes. -/
structure CochainMap {X : ℕ → Type w} [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] {Y : ℕ → Type w'} [∀ n, AddCommGroup (Y n)]
    [∀ n, Module R (Y n)] (C : CochainComplex (R := R) X)
    (D : CochainComplex (R := R) Y) where
  f : ∀ n : ℕ, X n →ₗ[R] Y n
  comm : ∀ n : ℕ, (f (n + 1)).comp (C.d n) = (D.d n).comp (f n)

/-- Cohomology in degree `n + 1`: cycles modulo boundaries. -/
def cohomology {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (C : CochainComplex (R := R) X) (n : ℕ) : Type w :=
  (C.d (n + 1)).ker ⧸ ((C.d n).range.comap (C.d (n + 1)).ker.subtype)

instance cohomologyAddCommGroup {X : ℕ → Type w} [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] (C : CochainComplex (R := R) X) (n : ℕ) :
    AddCommGroup (cohomology C n) := by
  dsimp [cohomology]
  infer_instance

instance cohomologyModule {X : ℕ → Type w} [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] (C : CochainComplex (R := R) X) (n : ℕ) :
    Module R (cohomology C n) := by
  change Module R ((C.d (n + 1)).ker ⧸ ((C.d n).range.comap (C.d (n + 1)).ker.subtype))
  exact Submodule.Quotient.module ((C.d n).range.comap (C.d (n + 1)).ker.subtype)

/-- The cohomological shift `[1]`, with differential `-d`. -/
def shiftCochain {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (C : CochainComplex (R := R) X) :
    CochainComplex (R := R) (fun n => X (n + 1)) where
  d n := -C.d (n + 1)
  d_sq n := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun (C.d_sq (n + 1)) x
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_neg,
      LinearMap.zero_apply, Nat.add_assoc] using h

/-- The mapping fiber of a cochain map, with differential
`d(c, y) = (d_C c, f c - d_D y)`. -/
def mappingFiber {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {Y : ℕ → Type w'} [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
    (C : CochainComplex (R := R) X) (D : CochainComplex (R := R) Y)
    (φ : CochainMap C D) :
    CochainComplex (R := R) (fun n => X (n + 1) × Y n) where
  d n :=
    { toFun := fun p => (C.d (n + 1) p.1, (φ.f (n + 1)) p.1 - (D.d n) p.2)
      map_add' := by
        intro p q
        ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      map_smul' := by
        intro a p
        ext <;> simp [smul_sub] }
  d_sq n := by
    apply LinearMap.ext
    intro p
    ext
    · change C.d (n + 1 + 1) (C.d (n + 1) p.1) = 0
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Nat.add_assoc]
        using LinearMap.congr_fun (C.d_sq (n + 1)) p.1
    · change (φ.f (n + 1 + 1)) (C.d (n + 1) p.1) -
        (D.d (n + 1)) ((φ.f (n + 1)) p.1 - (D.d n) p.2) = 0
      have hC := LinearMap.congr_fun (φ.comm (n + 1)) p.1
      have hD := LinearMap.congr_fun (D.d_sq n) p.2
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hC hD
      calc
        (φ.f (n + 1 + 1)) (C.d (n + 1) p.1) -
            (D.d (n + 1)) ((φ.f (n + 1)) p.1 - (D.d n) p.2)
            = (D.d (n + 1)) ((φ.f (n + 1)) p.1) -
                (D.d (n + 1)) ((φ.f (n + 1)) p.1 - (D.d n) p.2) := by rw [hC]
        _ = (D.d (n + 1)) ((D.d n) p.2) := by rw [map_sub, hD, sub_sub_self]
        _ = 0 := hD

/-- A continuous subcomplex cut out by degreewise stable submodules. -/
def ContinuousSubcomplex {X : ℕ → Type w} [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] (C : CochainComplex (R := R) X)
    (Cont : ∀ n, Submodule R (X n))
    (cont_d : ∀ n {x}, x ∈ Cont n → C.d n x ∈ Cont (n + 1)) :
    CochainComplex (R := R) (fun n => Cont n) where
  d n :=
    { toFun := fun x => ⟨C.d n x.1, cont_d n x.2⟩
      map_add' := by intro x y; ext; exact map_add _ _ _
      map_smul' := by intro a x; ext; exact map_smul _ _ _ }
  d_sq n := by
    apply LinearMap.ext
    intro x
    ext
    exact LinearMap.congr_fun (C.d_sq n) x.1

/-! ## 2. Inverse limit exactness for surjective towers -/

/-- The submodule of compatible towers. -/
def towerSubmodule (A : ℕ → Type v) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (π : ∀ n, A (n + 1) →ₗ[R] A n) :
    Submodule R (∀ n, A n) where
  carrier := { a | ∀ n, π n (a (n + 1)) = a n }
  zero_mem' := by intro n; simp
  add_mem' := by intro x y hx hy n; simp only [Pi.add_apply]; rw [map_add, hx n, hy n]
  smul_mem' := by intro c x hx n; simp only [Pi.smul_apply]; rw [map_smul, hx n]

/-- Compatible towers as a module. -/
abbrev Tower (A : ℕ → Type v) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (π : ∀ n, A (n + 1) →ₗ[R] A n) : Type v :=
  ↥(towerSubmodule (R := R) A π)

/-- For a tower with surjective transition maps, the projection to degree zero
is surjective (Mittag-Leffler vanishing `lim¹ = 0`). -/
lemma tower_proj_zero_surjective (A : ℕ → Type v) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (π : ∀ n, A (n + 1) →ₗ[R] A n)
    (hsurj : ∀ n, Function.Surjective (π n)) :
    Function.Surjective (fun a : Tower (R := R) A π => a.1 0) := by
  intro a0
  let lift : ∀ n, A n := fun n =>
    Nat.rec a0 (fun n prev => Classical.choose (hsurj n prev)) n
  have hcompat : ∀ n, π n (lift (n + 1)) = lift n := by
    intro n
    exact Classical.choose_spec (hsurj n (lift n))
  exact ⟨⟨lift, hcompat⟩, rfl⟩

/-- The induced map on compatible towers. -/
def towerMap {A : ℕ → Type v} {B : ℕ → Type v'} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    {πA : ∀ n, A (n + 1) →ₗ[R] A n} {πB : ∀ n, B (n + 1) →ₗ[R] B n}
    (f : ∀ n, A n →ₗ[R] B n)
    (hcomm : ∀ n, (f n).comp (πA n) = (πB n).comp (f (n + 1))) :
    Tower (R := R) A πA →ₗ[R] Tower (R := R) B πB where
  toFun a := ⟨fun n => f n (a.1 n), by
    intro n
    simpa only [LinearMap.comp_apply, a.2 n] using
      (LinearMap.congr_fun (hcomm n) (a.1 (n + 1))).symm⟩
  map_add' := by intro a b; ext n; simp
  map_smul' := by intro c a; ext n; simp

lemma towerMap_injective {A : ℕ → Type v} {B : ℕ → Type v'} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    {πA : ∀ n, A (n + 1) →ₗ[R] A n} {πB : ∀ n, B (n + 1) →ₗ[R] B n}
    (f : ∀ n, A n →ₗ[R] B n)
    (hcomm : ∀ n, (f n).comp (πA n) = (πB n).comp (f (n + 1)))
    (hinj : ∀ n, Function.Injective (f n)) :
    Function.Injective (towerMap f hcomm) := by
  intro a b hab
  ext n
  apply hinj n
  exact congrArg (fun t : Tower (R := R) B πB => t.1 n) hab

/-- Levelwise Shapiro compatibility: compatible tower morphisms compose level
by level, and the induced map on inverse limits is exactly the composite. -/
lemma towerMap_comp {A B C : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {πA : ∀ n, A (n + 1) →ₗ[R] A n} {πB : ∀ n, B (n + 1) →ₗ[R] B n}
    {πC : ∀ n, C (n + 1) →ₗ[R] C n}
    (f : ∀ n, A n →ₗ[R] B n) (g : ∀ n, B n →ₗ[R] C n)
    (hf : ∀ n, (f n).comp (πA n) = (πB n).comp (f (n + 1)))
    (hg : ∀ n, (g n).comp (πB n) = (πC n).comp (g (n + 1))) :
    towerMap (fun n => (g n).comp (f n)) (fun n => by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply]
      have h₁ := LinearMap.congr_fun (hg n) (f (n + 1) x)
      have h₂ := LinearMap.congr_fun (hf n) x
      simp only [LinearMap.comp_apply] at h₁ h₂
      rw [h₂, h₁]) =
      (towerMap g hg).comp (towerMap f hf) := by
  ext a n
  rfl

/-- The map on kernels induced by a compatible tower morphism. -/
def kerTowerMap {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    {πA : ∀ n, A (n + 1) →ₗ[R] A n} {πB : ∀ n, B (n + 1) →ₗ[R] B n}
    (f : ∀ n, A n →ₗ[R] B n)
    (hf : ∀ n, (f n).comp (πA n) = (πB n).comp (f (n + 1))) (n : ℕ) :
    (f (n + 1)).ker →ₗ[R] (f n).ker where
  toFun x := ⟨πA n x.1, by
    have h' : f n (πA n x.1) = πB n (f (n + 1) x.1) := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (hf n) x.1
    rw [LinearMap.mem_ker, h', x.2, map_zero]⟩
  map_add' := by intro x y; ext; exact map_add _ _ _
  map_smul' := by intro c x; ext; exact map_smul _ _ _

/-- Exactness of the inverse limit of short exact sequences of towers with
surjective transitions and surjective kernel transition (the Mittag-Leffler
condition eliminating `lim¹`). -/
lemma tower_exact {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {πA : ∀ n, A (n + 1) →ₗ[R] A n}
    {πB : ∀ n, B (n + 1) →ₗ[R] B n}
    {πC : ∀ n, C (n + 1) →ₗ[R] C n}
    (f : ∀ n, A n →ₗ[R] B n) (g : ∀ n, B n →ₗ[R] C n)
    (hf : ∀ n, (f n).comp (πA n) = (πB n).comp (f (n + 1)))
    (hg : ∀ n, (g n).comp (πB n) = (πC n).comp (g (n + 1)))
    (hsurjA : ∀ n, Function.Surjective (πA n))
    (hsurjKer : ∀ n, Function.Surjective (kerTowerMap (R := R) f hf n))
    (hsurjG : ∀ n, Function.Surjective (g n))
    (hexact : ∀ n, Function.Exact (f n) (g n)) :
    Function.Exact (towerMap f hf) (towerMap g hg) ∧
      Function.Surjective (towerMap g hg) := by
  constructor
  · intro b
    constructor
    · intro hb
      have hpre : ∀ n, ∃ a : A n, f n a = b.1 n := by
        intro n
        exact (hexact n (b.1 n)).mp
          (congrArg (fun t : Tower (R := R) C πC => t.1 n) hb)
      let step : ∀ n (prev : { a : A n // f n a = b.1 n }),
          { a : A (n + 1) // πA n a = prev.1 ∧ f (n + 1) a = b.1 (n + 1) } := by
        intro n prev
        have hex : ∃ a : A (n + 1), f (n + 1) a = b.1 (n + 1) := hpre (n + 1)
        let a0 := Classical.choose hex
        have ha0 : f (n + 1) a0 = b.1 (n + 1) := Classical.choose_spec hex
        have hgap : πA n a0 - prev.1 ∈ (f n).ker := by
          rw [LinearMap.mem_ker, map_sub]
          have h' : f n (πA n a0) = πB n (f (n + 1) a0) := by
            simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (hf n) a0
          rw [h', ha0, b.2 n, prev.2, sub_self]
        let δex : ∃ δ : (f (n + 1)).ker, kerTowerMap (R := R) f hf n δ =
            ⟨πA n a0 - prev.1, hgap⟩ := hsurjKer n ⟨πA n a0 - prev.1, hgap⟩
        let δ := Classical.choose δex
        have hδ : πA n δ.1 = πA n a0 - prev.1 := by
          exact congrArg Subtype.val (Classical.choose_spec δex)
        refine ⟨a0 - δ.1, ?_, ?_⟩
        · rw [map_sub, hδ, sub_sub_cancel]
        · rw [map_sub, ha0, δ.2, sub_zero]
      let state : (n : ℕ) → { a : A n // f n a = b.1 n } := fun n =>
        Nat.rec (motive := fun n => { a : A n // f n a = b.1 n })
          ⟨Classical.choose (hpre 0), Classical.choose_spec (hpre 0)⟩
          (fun n prev => ⟨(step n prev).1, (step n prev).2.2⟩) n
      have hstate : ∀ n, πA n (state (n + 1)).1 = (state n).1 := by
        intro n
        change πA n (step n (state n)).1 = (state n).1
        exact (step n (state n)).2.1
      exact ⟨⟨fun n => (state n).1, hstate⟩, by
        ext n
        exact (state n).2⟩
    · rintro ⟨a, rfl⟩
      ext n
      exact (hexact n (f n (a.1 n))).mpr ⟨a.1 n, rfl⟩
  · intro c
    let step : ∀ n (prev : { b : B n // g n b = c.1 n }),
        { b' : B (n + 1) // πB n b' = prev.1 ∧ g (n + 1) b' = c.1 (n + 1) } := by
      intro n prev
      have hbex : ∃ b : B (n + 1), g (n + 1) b = c.1 (n + 1) := hsurjG _ _
      let b' := Classical.choose hbex
      have hb' : g (n + 1) b' = c.1 (n + 1) := Classical.choose_spec hbex
      have hgap : πB n b' - prev.1 ∈ (f n).range :=
        (hexact n (πB n b' - prev.1)).mp (by
          rw [map_sub]
          have h' : g n (πB n b') = πC n (g (n + 1) b') := by
            simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (hg n) b'
          rw [h', hb', c.2 n, prev.2, sub_self])
      let a := Classical.choose hgap
      have ha : f n a = πB n b' - prev.1 := Classical.choose_spec hgap
      let a' := Classical.choose (hsurjA n a)
      have ha' : πA n a' = a := Classical.choose_spec (hsurjA n a)
      refine ⟨b' - f (n + 1) a', ?_, ?_⟩
      · have h' : f n (πA n a') = πB n (f (n + 1) a') := by
          simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (hf n) a'
        rw [map_sub, ← h', ha', ha, sub_sub_cancel]
      · rw [map_sub, hb', (hexact (n + 1) (f (n + 1) a')).mpr ⟨a', rfl⟩, sub_zero]
    let state : (n : ℕ) → { b : B n // g n b = c.1 n } := fun n =>
      Nat.rec (motive := fun n => { b : B n // g n b = c.1 n })
        ⟨Classical.choose (hsurjG 0 (c.1 0)), Classical.choose_spec (hsurjG 0 (c.1 0))⟩
        (fun n prev => ⟨(step n prev).1, (step n prev).2.2⟩) n
    have hstate : ∀ n, πB n (state (n + 1)).1 = (state n).1 := by
      intro n
      change πB n (step n (state n)).1 = (state n).1
      exact (step n (state n)).2.1
    exact ⟨⟨fun n => (state n).1, hstate⟩, by
      ext n
      exact (state n).2⟩

/-! ## 3. Perfect models and non-flat derived base change -/

/-- A finite projective model of amplitude `[0,2]` quasi-isomorphic to `C`. -/
def HasPerfectModel {X : ℕ → Type w} [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] (C : CochainComplex (R := R) X) : Prop :=
  ∃ (P : ℕ → Type u) (hA : ∀ n, AddCommGroup (P n)) (hM : ∀ n, Module R (P n)),
    letI : ∀ n, AddCommGroup (P n) := hA
    letI : ∀ n, Module R (P n) := hM
    ∃ Q : CochainComplex (R := R) P,
      (∀ n, Module.Finite R (P n)) ∧
      (∀ n, Module.Projective R (P n)) ∧
      (∀ n, 2 < n → Subsingleton (P n)) ∧
      (∀ n, Nonempty (cohomology Q n ≃ₗ[R] cohomology C n))

/-- Tensor base change of a complex along `R → S`. -/
def baseChange {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (C : CochainComplex (R := R) X) (S : Type u) [CommRing S] [Algebra R S] :
    CochainComplex (R := S) (fun n => S ⊗[R] X n) where
  d n := (show S ⊗[R] X n →ₗ[S] S ⊗[R] X (n + 1) from
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) (C.d n))
  d_sq n := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s x =>
        have h := LinearMap.congr_fun (C.d_sq n) x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
        change (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) (C.d (n + 1)))
          ((TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) (C.d n))
            (s ⊗ₜ[R] x)) = 0
        simpa using congrArg (fun y => s ⊗ₜ[R] y) h
    | add z1 z2 hz1 hz2 =>
        simp only [map_add, LinearMap.comp_apply, LinearMap.zero_apply] at hz1 hz2 ⊢
        rw [hz1, hz2, add_zero]

/-- Non-flat derived base change in degrees `≤ 2` as an explicit proposition. -/
def HasDerivedBaseChange {X : ℕ → Type w} [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] (C : CochainComplex (R := R) X)
    (S : Type u) [CommRing S] [Algebra R S] : Prop :=
  HasPerfectModel C ∧
  ∀ n : ℕ, n ≤ 2 → Nonempty (S ⊗[R] cohomology C n ≃ₗ[S] cohomology (baseChange C S) n)

/-! ## 4. Low-degree étale vs. Galois comparison -/

/-- Comparison input after inverting the ramified primes: isomorphisms in
degrees 0 and 1 and injection in degree 2. -/
def LowDegreeComparison
    {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {Y : ℕ → Type w'} [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
    (C : CochainComplex (R := R) X) (D : CochainComplex (R := R) Y) : Prop :=
  Nonempty (cohomology C 0 ≃ₗ[R] cohomology D 0) ∧
  Nonempty (cohomology C 1 ≃ₗ[R] cohomology D 1) ∧
  ∃ φ : cohomology C 2 →ₗ[R] cohomology D 2, Function.Injective φ

/-- The amplitude `[0,2]` condition of a perfect model forces the cohomology
of `C` to be a subsingleton above degree 2. -/
theorem hasPerfectModel_cohomology_subsingleton_above_two
    {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (C : CochainComplex (R := R) X) (h : HasPerfectModel C) (n : ℕ) (hn : 2 < n) :
    Subsingleton (cohomology C n) := by
  rcases h with ⟨P, hA, hM, Q, _hfin, _hproj, hvan, hcoh⟩
  letI : ∀ m, AddCommGroup (P m) := hA
  letI : ∀ m, Module R (P m) := hM
  letI : Subsingleton (P (n + 1)) := hvan (n + 1) (by omega)
  haveI : Subsingleton (cohomology Q n) := by
    dsimp [cohomology]
    infer_instance
  rcases hcoh n with ⟨e⟩
  refine ⟨fun x y => ?_⟩
  apply e.symm.injective
  exact Subsingleton.elim _ _

/-- `HasDerivedBaseChange` is consumed: it supplies the tensor cohomology
isomorphism in every degree `≤ 2`. -/
theorem hasDerivedBaseChange_iso
    {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (C : CochainComplex (R := R) X) (S : Type u) [CommRing S] [Algebra R S]
    (h : HasDerivedBaseChange C S) (n : ℕ) (hn : n ≤ 2) :
    Nonempty (S ⊗[R] cohomology C n ≃ₗ[S] cohomology (baseChange C S) n) :=
  h.2 n hn

/-- `LowDegreeComparison` is consumed: the injective degree-2 comparison
transports vanishing from the target back to the source. -/
theorem lowDegreeComparison_subsingleton_of_target
    {X : ℕ → Type w} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {Y : ℕ → Type w'} [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
    (C : CochainComplex (R := R) X) (D : CochainComplex (R := R) Y)
    (h : LowDegreeComparison C D) (hD : Subsingleton (cohomology D 2)) :
    Subsingleton (cohomology C 2) := by
  rcases h.2.2 with ⟨φ, hφ⟩
  exact ⟨fun x y => hφ (Subsingleton.elim (φ x) (φ y))⟩

end Cohomology.Continuous

end
end Harder
