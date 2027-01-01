import Mathlib

open scoped BigOperators Matrix

open IsDedekindDomain NumberField

namespace Harder

noncomputable section

/-! # Z04: geometric reciprocity, local compatibility and the unique cuspidal member

Upstream reference (fixed commit `9924a353b78b2920c20fdf585ae0e302d6206451`):
* `Results/Main.lean`, `Results.words` and `Results.galois_to_automorphic`;
* `Challenge.lean`, `LocalCorrespondence.LLC` (line 8289),
  `MainClauses.ArithmeticGeometry.Model.Geometric` (line 23677),
  `Matching` (line 23713), `Field.GeometricRepresentations` (line 24287),
  `Place.IsCompatible` (line 31992), `Field.Compatibility` (line 32017),
  `Gs.IsAutomorphic` (line 33769) and `Gs.Automorphy` (line 33803).

As in `Upstream/BSD.lean`, the large analytic and arithmetic conclusions of the
upstream formalisation are represented by explicit mathematical predicate
parameters.  They are never introduced as axioms or as empty fields with no
instances.  On top of these parameters this file proves the local interface
statements that the project actually consumes:

1. extracting one common tuple `(a, epsilon, rec)` together with an additive
   character from `Results.words`;
2. instantiating a geometric representation, producing a matching isobaric
   family and extracting purity in the irreducible case;
3. exporting semisimplicity, purity, finite-place Weil–Deligne/semistable
   data and infinite-place Hodge–Tate compatibility;
4. proving, from the block decomposition supplied by automorphy and from
   irreducibility, that there is a unique nonzero cuspidal constituent and that
   it is isomorphic to the original representation;
5. packaging the resulting interface over an arbitrary number field and
   arbitrary finite dimension.
-/

namespace Upstream.GLn

/-! ## 1. Finite-dimensional representations and block decomposition -/

/-- A finite-dimensional representation of a group on `Fin n → E`. -/
abbrev Rep (G E : Type*) [Group G] [Field E] (n : ℕ) := G →* GL (Fin n) E

/-- Invariance of a subspace under a representation. -/
def IsInvariant {G E : Type*} [Group G] [Field E] {n : ℕ} (ρ : Rep G E n)
    (W : Submodule E (Fin n → E)) : Prop :=
  ∀ g : G, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W

/-- Semisimplicity: every invariant subspace has an invariant complement. -/
def IsSemisimple {G E : Type*} [Group G] [Field E] {n : ℕ} (ρ : Rep G E n) : Prop :=
  ∀ W : Submodule E (Fin n → E), IsInvariant ρ W →
    ∃ W' : Submodule E (Fin n → E), IsInvariant ρ W' ∧ IsCompl W W'

/-- Irreducibility in the same form as `Challenge.lean`, line 19494. -/
def IsIrreducible {G E : Type*} [Group G] [Field E] {n : ℕ} (ρ : Rep G E n) : Prop :=
  0 < n ∧ ∀ W : Submodule E (Fin n → E), IsInvariant ρ W → W = ⊥ ∨ W = ⊤

/-- The block-triangular notion of `Challenge.lean`, line 33745. -/
def Blocks {n s : ℕ} {d : Fin s → ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n)
    {E : Type*} [Field E] (A : Matrix (Fin n) (Fin n) E)
    (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) E) : Prop :=
  A.BlockTriangular (fun a => (e.symm a).1) ∧
    ∀ i a b, A (e ⟨i, a⟩) (e ⟨i, b⟩) = B i a b

/-- `HasPieces` exactly as in `Challenge.lean`, line 33751. -/
def HasPieces {G E : Type*} [Group G] [Field E] {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin n) (ρ : Rep G E n) (τ : ∀ i, Rep G E (d i)) : Prop :=
  ∃ T : GL (Fin n) E, ∀ g : G,
    Blocks e (T * ρ g * T⁻¹).val (fun i => (τ i g).val)

/-- A representation `σ` embeds into `ρ` if there is an injective intertwining
linear map from the space of `σ` to the space of `ρ`. -/
def IsFactorOf {G E : Type*} [Group G] [Field E] {n m : ℕ}
    (ρ : Rep G E n) (σ : Rep G E m) : Prop :=
  ∃ f : (Fin m → E) →ₗ[E] (Fin n → E), Function.Injective f ∧
    ∀ g v, f ((σ g).val *ᵥ v) = (ρ g).val *ᵥ (f v)

/-- An isomorphism of finite-dimensional representations. -/
def IsEquivalent {G E : Type*} [Group G] [Field E] {n m : ℕ}
    (ρ : Rep G E n) (σ : Rep G E m) : Prop :=
  ∃ Φ : (Fin n → E) ≃ₗ[E] (Fin m → E), ∀ g v,
    Φ ((ρ g).val *ᵥ v) = (σ g).val *ᵥ (Φ v)

lemma val_inv_mul {E : Type*} [Field E] {n : ℕ} (T : GL (Fin n) E) :
    T.val * T⁻¹.val = 1 := by
  have h := congrArg (fun x : GL (Fin n) E => x.val) (mul_inv_cancel T)
  simpa [Units.val_mul] using h

lemma inv_val_mul {E : Type*} [Field E] {n : ℕ} (T : GL (Fin n) E) :
    T⁻¹.val * T.val = 1 := by
  have h := congrArg (fun x : GL (Fin n) E => x.val) (inv_mul_cancel T)
  simpa [Units.val_mul] using h

lemma val_mul_eq {G E : Type*} [Group G] [Field E] {n : ℕ} (T : GL (Fin n) E)
    (ρ : Rep G E n) (g : G) :
    T.val * (ρ g).val = (T * ρ g * T⁻¹).val * T.val := by
  have hGL : (T * ρ g * T⁻¹) * T = T * ρ g := by group
  have h := congrArg (fun x : GL (Fin n) E => x.val) hGL
  simpa [Units.val_mul] using h.symm

/-- The space of vectors whose coordinates vanish in blocks strictly larger
than `j`.  These are the initial block sums in the block-triangular basis. -/
def initialSubmodule {E : Type*} [Field E] {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin n) (j : Fin s) : Submodule E (Fin n → E) where
  carrier := {v | ∀ k : Fin n, j < (e.symm k).1 → v k = 0}
  zero_mem' := by intro k hk; rfl
  add_mem' := by intro a b ha hb k hk; simp [ha k hk, hb k hk]
  smul_mem' := by intro c v hv k hk; simp [hv k hk]

/-- Pull back a subspace along the invertible linear map defined by `T`. -/
def preimageSubmodule {E : Type*} [Field E] {n : ℕ} (T : GL (Fin n) E)
    (W : Submodule E (Fin n → E)) : Submodule E (Fin n → E) where
  carrier := {v | T.val *ᵥ v ∈ W}
  zero_mem' := by simpa using W.zero_mem
  add_mem' := by
    intro a b ha hb
    change T.val *ᵥ (a + b) ∈ W
    rw [Matrix.mulVec_add]
    exact W.add_mem ha hb
  smul_mem' := by
    intro c v hv
    change T.val *ᵥ (c • v) ∈ W
    rw [Matrix.mulVec_smul]
    exact W.smul_mem c hv

lemma initialSubmodule_invariant {G E : Type*} [Group G] [Field E]
    {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin n) (ρ : Rep G E n) (τ : ∀ i, Rep G E (d i))
    (T : GL (Fin n) E) (hblocks : ∀ g : G,
      Blocks e (T * ρ g * T⁻¹).val (fun i => (τ i g).val))
    (j : Fin s) :
    IsInvariant ρ (preimageSubmodule T (initialSubmodule e j)) := by
  intro g v hv k hk
  have hbt := (hblocks g).1
  have hmat := val_mul_eq (G := G) (E := E) T ρ g
  have hstep : T.val *ᵥ ((ρ g).val *ᵥ v) =
      (T * ρ g * T⁻¹).val *ᵥ (T.val *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hmat, Matrix.mulVec_mulVec]
  have hw : T.val *ᵥ v ∈ initialSubmodule e j := hv
  have hout : (T.val *ᵥ ((ρ g).val *ᵥ v)) k = 0 := by
    rw [hstep, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hcol : j < (e.symm l).1
    · have hvl : (T.val *ᵥ v) l = 0 := hw l hcol
      simp [hvl]
    · have hlt : (e.symm l).1 < (e.symm k).1 :=
        lt_of_le_of_lt (le_of_not_gt hcol) hk
      have hAl : (T * ρ g * T⁻¹).val k l = 0 := hbt (i := k) (j := l) hlt
      simp [hAl]
  exact hout

/-- The standard coordinate vector at a basis index. -/
def coordVec {E : Type*} [Field E] {n : ℕ} (i : Fin n) : Fin n → E :=
  Pi.single i 1

lemma coordVec_mem_initial {E : Type*} [Field E] {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin n) (j : Fin s) (a : Fin (d j)) :
    coordVec (E := E) (e ⟨j, a⟩) ∈ initialSubmodule e j := by
  intro k hk
  by_cases hk_eq : k = e ⟨j, a⟩
  · subst hk_eq
    exfalso
    simpa using hk
  · simp [coordVec, hk_eq]

lemma coordVec_ne_zero {E : Type*} [Field E] {n : ℕ} (i : Fin n) :
    coordVec (E := E) i ≠ 0 := by
  intro h
  have h1 := congrFun h i
  simp [coordVec] at h1

lemma coordVec_not_mem_initial_of_lt {E : Type*} [Field E] {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin n) {j i0 : Fin s} (h : j < i0) (a : Fin (d i0)) :
    coordVec (E := E) (e ⟨i0, a⟩) ∉ initialSubmodule e j := by
  intro hmem
  have hk := hmem (e ⟨i0, a⟩) (by simpa using h)
  simp [coordVec] at hk

/-- From `HasPieces` and irreducibility, at most one block is nonzero. -/
lemma unique_positive_block {G E : Type*} [Group G] [Field E]
    {n s : ℕ} {d : Fin s → ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin n) (ρ : Rep G E n) (τ : ∀ i, Rep G E (d i))
    (hirr : IsIrreducible ρ) (hp : HasPieces e ρ τ) :
    ∃ i0 : Fin s, 0 < d i0 ∧ ∀ j : Fin s, j ≠ i0 → d j = 0 := by
  rcases hp with ⟨T, hblocks⟩
  have hn : 0 < n := hirr.1
  let k0 : Fin n := ⟨0, hn⟩
  let iwit : Fin s := (e.symm k0).1
  have hiwit : 0 < d iwit := by
    have hlt := (e.symm k0).2.isLt
    exact lt_of_le_of_lt (Nat.zero_le _) hlt
  let S : Finset (Fin s) := Finset.univ.filter (fun i => 0 < d i)
  have hS : S.Nonempty := ⟨iwit, by simp [S, hiwit]⟩
  let i0 : Fin s := S.max' hS
  have hi0 : 0 < d i0 := by
    have hm := Finset.max'_mem S hS
    simpa [S] using hm
  refine ⟨i0, hi0, ?_⟩
  intro j hjne
  by_contra hdj
  have hdjpos : 0 < d j := Nat.pos_of_ne_zero hdj
  have hle : j ≤ i0 := Finset.le_max' S j (by simp [S, hdjpos])
  have hlt : j < i0 := lt_of_le_of_ne hle hjne
  let W := preimageSubmodule T (initialSubmodule e j)
  have hWinv : IsInvariant ρ W :=
    initialSubmodule_invariant e ρ τ T hblocks j
  have hW_ne_bot : W ≠ ⊥ := by
    let w : Fin n → E := coordVec (E := E) (e ⟨j, ⟨0, hdjpos⟩⟩)
    have hwmem : w ∈ initialSubmodule e j := coordVec_mem_initial e j ⟨0, hdjpos⟩
    have hwne : w ≠ 0 := coordVec_ne_zero (e ⟨j, ⟨0, hdjpos⟩⟩)
    let v : Fin n → E := T⁻¹.val *ᵥ w
    have hTv : T.val *ᵥ v = w := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, val_inv_mul, Matrix.one_mulVec]
    have hvmem : v ∈ W := by
      change T.val *ᵥ v ∈ initialSubmodule e j
      rw [hTv]
      exact hwmem
    have hvne : v ≠ 0 := by
      intro hv0
      apply hwne
      rw [← hTv, hv0]
      simp
    intro hbot
    have hvbot : v ∈ (⊥ : Submodule E (Fin n → E)) := by
      rw [← hbot]
      exact hvmem
    rw [Submodule.mem_bot] at hvbot
    exact hvne hvbot
  have hW_ne_top : W ≠ ⊤ := by
    let w0 : Fin n → E := coordVec (E := E) (e ⟨i0, ⟨0, hi0⟩⟩)
    have hw0not : w0 ∉ initialSubmodule e j :=
      coordVec_not_mem_initial_of_lt e hlt ⟨0, hi0⟩
    let v0 : Fin n → E := T⁻¹.val *ᵥ w0
    have hTv0 : T.val *ᵥ v0 = w0 := by
      dsimp [v0]
      rw [Matrix.mulVec_mulVec, val_inv_mul, Matrix.one_mulVec]
    have hv0not : v0 ∉ W := by
      intro hv0
      apply hw0not
      change T.val *ᵥ v0 ∈ initialSubmodule e j at hv0
      rwa [hTv0] at hv0
    intro htop
    have : v0 ∈ W := by
      rw [htop]
      exact Submodule.mem_top
    exact hv0not this
  rcases hirr.2 W hWinv with hbot | htop
  · exact hW_ne_bot hbot
  · exact hW_ne_top htop

/-- Reindexing a function space along an equivalence of finite index sets. -/
def reindexLinear (E : Type*) [Field E] {m n : ℕ} (e : Fin m ≃ Fin n) :
    (Fin n → E) ≃ₗ[E] (Fin m → E) where
  toFun v a := v (e a)
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl
  invFun w k := w (e.symm k)
  left_inv := by intro v; funext k; simp
  right_inv := by intro w; funext a; simp

/-- Conjugation by an invertible matrix as a linear equivalence. -/
def matrixMulVecEquiv {E : Type*} [Field E] {n : ℕ} (T : GL (Fin n) E) :
    (Fin n → E) ≃ₗ[E] (Fin n → E) where
  toFun := Matrix.mulVec T.val
  map_add' := by intro x y; exact Matrix.mulVec_add _ _ _
  map_smul' := by intro c x; exact Matrix.mulVec_smul _ _ _
  invFun := Matrix.mulVec T⁻¹.val
  left_inv := by
    intro v
    change T⁻¹.val *ᵥ (T.val *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, inv_val_mul, Matrix.one_mulVec]
  right_inv := by
    intro v
    change T.val *ᵥ (T⁻¹.val *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, val_inv_mul, Matrix.one_mulVec]

/-- A unique nonzero block in `HasPieces` gives an isomorphism between `ρ` and
that block. -/
lemma uniqueBlock_equiv {G E : Type*} [Group G] [Field E] {n s : ℕ}
    {d : Fin s → ℕ}
    (e : (Σ i, Fin (d i)) ≃ Fin n) (ρ : Rep G E n) (τ : ∀ i, Rep G E (d i))
    (T : GL (Fin n) E) (hblocks : ∀ g : G,
      Blocks e (T * ρ g * T⁻¹).val (fun i => (τ i g).val))
    {i0 : Fin s} (hi0 : 0 < d i0) (hzero : ∀ j : Fin s, j ≠ i0 → d j = 0) :
    ∃ e0 : Fin (d i0) ≃ Fin n,
      (∀ a, e0 a = e ⟨i0, a⟩) ∧
      ∃ Φ : (Fin n → E) ≃ₗ[E] (Fin (d i0) → E), ∀ g v,
        Φ ((ρ g).val *ᵥ v) = (τ i0 g).val *ᵥ (Φ v) := by
  let f0 : Fin (d i0) → Fin n := fun a => e ⟨i0, a⟩
  have hf0_inj : Function.Injective f0 := by
    intro a b h
    have h' : (⟨i0, a⟩ : Σ i, Fin (d i)) = ⟨i0, b⟩ := by
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (by
          have h1 := congrArg e.symm h
          simp only [f0, Equiv.symm_apply_apply] at h1
          exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
    exact eq_of_heq (Sigma.mk.inj_iff.mp h' |>.2)
  have hsum : (∑ i : Fin s, d i) = d i0 := by
    exact Finset.sum_eq_single i0 (fun b _ hne => hzero b hne) (by simp)
  have hsigma : Fintype.card (Σ i, Fin (d i)) = n := by
    simpa using Fintype.card_congr e
  have hdn : d i0 = n := by
    calc
      d i0 = ∑ i : Fin s, d i := hsum.symm
      _ = Fintype.card (Σ i, Fin (d i)) := by simp [Fintype.card_sigma]
      _ = n := hsigma
  have hf0_surj : Function.Surjective f0 := by
    have hbij : Function.Bijective f0 :=
      (Fintype.bijective_iff_injective_and_card f0).2 ⟨hf0_inj, by simp [hdn]⟩
    exact hbij.2
  let e0 : Fin (d i0) ≃ Fin n := Equiv.ofBijective f0 ⟨hf0_inj, hf0_surj⟩
  have he0 : ∀ a, e0 a = e ⟨i0, a⟩ := by intro a; rfl
  refine ⟨e0, he0, ?_⟩
  let L := reindexLinear E e0
  let M := matrixMulVecEquiv (E := E) T
  let Φ : (Fin n → E) ≃ₗ[E] (Fin (d i0) → E) := M.trans L
  refine ⟨Φ, ?_⟩
  have hfull : ∀ g (a b : Fin (d i0)),
      (T * ρ g * T⁻¹).val (e0 a) (e0 b) = (τ i0 g).val a b := by
    intro g a b
    have hb := (hblocks g).2 i0 a b
    change (T * ρ g * T⁻¹).val (e ⟨i0, a⟩) (e ⟨i0, b⟩) = (τ i0 g).val a b
    exact hb
  have hrow : ∀ (g : G) (a : Fin (d i0)) (w : Fin n → E),
      L ((T * ρ g * T⁻¹).val *ᵥ w) a =
        ((τ i0 g).val *ᵥ L w) a := by
    intro g a w
    change ((T * ρ g * T⁻¹).val *ᵥ w) (e0 a) =
      ∑ b : Fin (d i0), (τ i0 g).val a b * w (e0 b)
    rw [Matrix.mulVec, dotProduct]
    calc
      ∑ x : Fin n, (T * ρ g * T⁻¹).val (e0 a) x * w x
          = ∑ b : Fin (d i0),
              (T * ρ g * T⁻¹).val (e0 a) (e0 b) * w (e0 b) := by
            exact (Equiv.sum_comp e0 (fun x : Fin n =>
              (T * ρ g * T⁻¹).val (e0 a) x * w x)).symm
      _ = ∑ b : Fin (d i0), (τ i0 g).val a b * w (e0 b) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [hfull g a b]
  intro g v
  funext a
  change L (T.val *ᵥ ((ρ g).val *ᵥ v)) a =
    ((τ i0 g).val *ᵥ L (T.val *ᵥ v)) a
  have hstep : T.val *ᵥ ((ρ g).val *ᵥ v) =
      (T * ρ g * T⁻¹).val *ᵥ (T.val *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, val_mul_eq (G := G) (E := E) T ρ g,
      Matrix.mulVec_mulVec]
  rw [hstep, ← hrow g a (T.val *ᵥ v)]

lemma IsEquivalent.isFactorOf {G E : Type*} [Group G] [Field E] {n m : ℕ}
    {ρ : Rep G E n} {σ : Rep G E m} (h : IsEquivalent ρ σ) :
    IsFactorOf ρ σ := by
  rcases h with ⟨Φ, hΦ⟩
  refine ⟨Φ.symm.toLinearMap, Φ.symm.injective, ?_⟩
  intro g v
  have h := hΦ g (Φ.symm v)
  rw [Φ.apply_symm_apply] at h
  calc
    Φ.symm ((σ g).val *ᵥ v) = Φ.symm (Φ ((ρ g).val *ᵥ (Φ.symm v))) := by rw [h]
    _ = (ρ g).val *ᵥ (Φ.symm v) := Φ.symm_apply_apply _

/-- An irreducible representation cannot have a proper nonzero subrepresentation. -/
lemma IsFactorOf.surjective_of_irreducible {G E : Type*} [Group G] [Field E]
    {n m : ℕ} {ρ : Rep G E n} {σ : Rep G E m}
    (hirr : IsIrreducible ρ) (hm : 0 < m) (hfac : IsFactorOf ρ σ) :
    ∃ f : (Fin m → E) →ₗ[E] (Fin n → E), Function.Injective f ∧
      Function.Surjective f ∧
      ∀ g v, f ((σ g).val *ᵥ v) = (ρ g).val *ᵥ (f v) := by
  rcases hfac with ⟨f, hinj, hint⟩
  refine ⟨f, hinj, ?_, hint⟩
  let W : Submodule E (Fin n → E) := LinearMap.range f
  have hWinv : IsInvariant ρ W := by
    intro g w hw
    rcases hw with ⟨v, rfl⟩
    exact ⟨(σ g).val *ᵥ v, hint g v⟩
  have hWne : W ≠ ⊥ := by
    let v : Fin m → E := coordVec (E := E) ⟨0, hm⟩
    have hvne : v ≠ 0 := coordVec_ne_zero ⟨0, hm⟩
    have hfne : f v ≠ 0 := fun h => hvne (hinj (by simpa using h))
    intro hbot
    have : f v ∈ W := ⟨v, rfl⟩
    rw [hbot] at this
    rw [Submodule.mem_bot] at this
    exact hfne this
  rcases hirr.2 W hWinv with hbot | htop
  · exact absurd hbot hWne
  · exact LinearMap.range_eq_top.mp htop

/-! ## 2. Local Langlands data extracted from `Results.words` -/

/-- The predicates and identifications appearing in `LocalCorrespondence.LLC`. -/
structure LocalLanglandsPredicates (Art Eps Rec Add : Type*) where
  isArt : Art → Prop
  isEps : Art → Eps → Prop
  isCorr : Art → Eps → Rec → Prop
  isAdditive : Add → Prop
  sameEps : Eps → Eps → Prop
  sameRec : Rec → Rec → Prop

/-- `LocalCorrespondence.IsLocalLanglandsData` (Challenge.lean, line 8273). -/
def IsLocalLanglandsData {Art Eps Rec Add : Type*}
    (LP : LocalLanglandsPredicates Art Eps Rec Add) (a : Art) (ε : Eps) (rec : Rec) : Prop :=
  LP.isArt a ∧ LP.isEps a ε ∧ LP.isCorr a ε rec

/-- The part of `LocalCorrespondence.LLC` (Challenge.lean, line 8289) used by
the project: existence of one common Langlands datum, an additive character,
uniqueness of the Artin map, and independence of the chosen epsilon factor and
reciprocity datum. -/
def LLCStatement {Art Eps Rec Add : Type*}
    (LP : LocalLanglandsPredicates Art Eps Rec Add) : Prop :=
  (∃ a ε rec, IsLocalLanglandsData LP a ε rec) ∧
  (∃ χ : Add, LP.isAdditive χ) ∧
  (∀ a a' : Art, LP.isArt a → LP.isArt a' → a = a') ∧
  (∀ a ε ε', LP.isArt a → LP.isEps a ε → LP.isEps a ε' →
    LP.sameEps ε ε') ∧
  (∀ a ε rec rec', IsLocalLanglandsData LP a ε rec →
    IsLocalLanglandsData LP a ε rec' → LP.sameRec rec rec')

/-- Extracting the Artin map, epsilon factor, reciprocity datum and additive
character from `Results.words`, all with the same Artin map. -/
theorem words_common_local_data {Art Eps Rec Add : Type*}
    {LP : LocalLanglandsPredicates Art Eps Rec Add} (h : LLCStatement LP) :
    ∃ a ε rec χ, IsLocalLanglandsData LP a ε rec ∧ LP.isAdditive χ ∧
      (∀ a', LP.isArt a' → a' = a) ∧
      (∀ ε', LP.isEps a ε' → LP.sameEps ε ε') ∧
      (∀ rec', LP.isCorr a ε rec' → LP.sameRec rec rec') := by
  rcases h with ⟨hdata, hadd, hart, heps, hrec⟩
  rcases hdata with ⟨a, ε, rec, hD⟩
  rcases hadd with ⟨χ, hχ⟩
  refine ⟨a, ε, rec, χ, hD, hχ, ?_, ?_, ?_⟩
  · intro a' ha'
    exact hart a' a ha' hD.1
  · intro ε' hε'
    exact heps a ε ε' hD.1 hD.2.1 hε'
  · intro rec' hcorr'
    exact hrec a ε rec rec' hD ⟨hD.1, hD.2.1, hcorr'⟩

/-! ## 3. Geometric representations, matching and local compatibility -/

/-- Finite local automorphic data at a place.  The submodule `inv` is the
inertia-invariant subspace and `unr` records the unramified condition. -/
structure LocalFiniteData (r : ℕ) where
  inv : Submodule ℂ (Fin r → ℂ)
  unr : Prop

/-- Hodge–Tate data at an infinite place: a basis together with the two Hodge
weight vectors `p` and `q`. -/
structure HodgeData (r : ℕ) where
  basis : Module.Basis (Fin r) ℂ (Fin r → ℂ)
  p : Fin r → ℤ
  q : Fin r → ℤ

/-- An automorphic family of rank `r`, with finite local data at every finite
place and Hodge–Tate data at every complex embedding. -/
structure Fam (F : Type*) [Field F] [NumberField F] (r : ℕ) where
  fin : HeightOneSpectrum (𝓞 F) → LocalFiniteData r
  inf : (F →+* ℂ) → HodgeData r

/-- Geometric-side predicates supplied by the upstream `gln` development. -/
structure FieldPredicates (F G E : Type*) [Field F] [NumberField F]
    [Group G] [Field E] where
  Matching : ∀ {r : ℕ}, Rep G E r → Fam F r → Prop
  Isobaric : ∀ {r : ℕ}, Fam F r → Prop
  Algebraic : ∀ {r : ℕ}, Fam F r → Prop
  Iso : ∀ {r : ℕ}, Fam F r → Fam F r → Prop
  Iso_refl : ∀ {r : ℕ} (ψ : Fam F r), Iso ψ ψ
  Geometric : ∀ {r : ℕ}, Rep G E r → Prop
  IsPure : ∀ {r : ℕ}, Rep G E r → ℤ → Prop

/-- Local predicates for the places occurring in `Place.IsCompatible`. -/
structure LocalPredicates (F : Type*) [Field F] [NumberField F]
    (G E : Type*) [Group G] [Field E] where
  WD : ℕ → Type
  IsWeilDeligneAt : ∀ {r : ℕ}, Rep G E r → HeightOneSpectrum (𝓞 F) → WD r → Prop
  SemisimplifiesAt : ∀ {r : ℕ}, Rep G E r → Fam F r →
    HeightOneSpectrum (𝓞 F) → WD r → Prop
  WeightPureAt : ∀ {r : ℕ}, Rep G E r → Fam F r →
    HeightOneSpectrum (𝓞 F) → WD r → ℤ → Prop
  IsSemistable : ∀ {r : ℕ}, Rep G E r → Prop
  IsUnramifiedOrCrystalline : ∀ {r : ℕ}, Rep G E r → Prop
  HasWeights : ∀ {r : ℕ}, Rep G E r → (F →+* ℂ) → Multiset ℤ → Prop
  HodgeBasis : ∀ {r : ℕ}, Fam F r → (F →+* ℂ) → Prop
  conj : (F →+* ℂ) → (F →+* ℂ)

/-- The `GeometricRepresentations` conclusion of `Challenge.lean`, line 24287:
every geometric representation is attached to a uniquely matching isobaric
algebraic family, and purity holds in the irreducible case. -/
def GeometricRepresentations {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E] (FP : FieldPredicates F G E) : Prop :=
  ∀ (r : ℕ) (ρ : Rep G E r), FP.Geometric ρ →
    (∃ ψ : Fam F r, FP.Isobaric ψ ∧ FP.Algebraic ψ ∧
      ∀ ψ', FP.Isobaric ψ' → (FP.Matching ρ ψ' ↔ FP.Iso ψ ψ')) ∧
    (IsIrreducible ρ → ∃ w : ℤ, FP.IsPure ρ w)

/-- The `IsCompatible` structure of `Challenge.lean`, line 31992, retaining the
four fields consumed by the project: semisimplicity, purity, finite places, and
infinite-place Hodge–Tate compatibility. -/
structure IsCompatible {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    (LP : LocalPredicates F G E) (FP : FieldPredicates F G E)
    {r : ℕ} (ρ : Rep G E r) (ψ : Fam F r) : Prop where
  semisimple : IsSemisimple ρ →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (V : LP.WD r),
      LP.IsWeilDeligneAt ρ v V → LP.SemisimplifiesAt ρ ψ v V
  pure : ∀ (w : ℤ), FP.IsPure ρ w →
    (∀ (v : HeightOneSpectrum (𝓞 F)) (V : LP.WD r),
      LP.IsWeilDeligneAt ρ v V →
        LP.SemisimplifiesAt ρ ψ v V ∧ LP.WeightPureAt ρ ψ v V w) ∧
    (∀ τ : F →+* ℂ, ∀ i : Fin r,
      (ψ.inf τ).p i + (ψ.inf τ).q i = w)
  places : ∀ (v : HeightOneSpectrum (𝓞 F)) (V : LP.WD r),
    LP.IsWeilDeligneAt ρ v V →
      (LP.IsSemistable ρ ↔ (ψ.fin v).inv = ⊤) ∧
      ((IsSemisimple ρ ∨ ∃ w : ℤ, FP.IsPure ρ w) →
        (LP.IsUnramifiedOrCrystalline ρ ↔ (ψ.fin v).unr))
  hodgeTate : ∀ τ : F →+* ℂ,
    LP.HodgeBasis ψ τ ∧
    (∀ h : Multiset ℤ,
      LP.HasWeights ρ τ h ↔ h = Finset.univ.val.map (ψ.inf τ).p) ∧
    (∀ h : Multiset ℤ,
      LP.HasWeights ρ (LP.conj τ) h ↔ h = Finset.univ.val.map (ψ.inf τ).q)

/-- `Place.Compatibility` (Challenge.lean, line 32017), in the form needed for
a geometric representation and its matching isobaric family. -/
def Compatibility {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    (LP : LocalPredicates F G E) (FP : FieldPredicates F G E) : Prop :=
  ∀ (r : ℕ) (ρ : Rep G E r) (ψ : Fam F r),
    FP.Geometric ρ → FP.Isobaric ψ → FP.Matching ρ ψ →
      IsCompatible LP FP ρ ψ

/-- Instantiate a geometric representation and extract the matching isobaric
family, its uniqueness, and purity in the irreducible case. -/
theorem geometric_representation_data {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E] {FP : FieldPredicates F G E}
    (h : GeometricRepresentations FP) {r : ℕ} {ρ : Rep G E r}
    (hgeo : FP.Geometric ρ) :
    ∃ ψ : Fam F r, FP.Isobaric ψ ∧ FP.Algebraic ψ ∧ FP.Matching ρ ψ ∧
      (∀ ψ', FP.Isobaric ψ' → (FP.Matching ρ ψ' ↔ FP.Iso ψ ψ')) ∧
      (IsIrreducible ρ → ∃ w : ℤ, FP.IsPure ρ w) := by
  rcases h r ρ hgeo with ⟨⟨ψ, hiso, halg, huniq⟩, hpure⟩
  have hmatch : FP.Matching ρ ψ := (huniq ψ hiso).2 (FP.Iso_refl ψ)
  exact ⟨ψ, hiso, halg, hmatch, huniq, hpure⟩

/-- Export the four compatibility fields of a geometric representation. -/
theorem compatibility_data {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    {LP : LocalPredicates F G E} {FP : FieldPredicates F G E}
    (hcomp : Compatibility LP FP) {r : ℕ} {ρ : Rep G E r} {ψ : Fam F r}
    (hgeo : FP.Geometric ρ) (hiso : FP.Isobaric ψ) (hmatch : FP.Matching ρ ψ) :
    IsCompatible LP FP ρ ψ :=
  hcomp r ρ ψ hgeo hiso hmatch

lemma compatibility_semisimple {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    {LP : LocalPredicates F G E} {FP : FieldPredicates F G E}
    {r : ℕ} {ρ : Rep G E r} {ψ : Fam F r} (h : IsCompatible LP FP ρ ψ)
    (hss : IsSemisimple ρ) (v : HeightOneSpectrum (𝓞 F)) (V : LP.WD r)
    (hV : LP.IsWeilDeligneAt ρ v V) :
    LP.SemisimplifiesAt ρ ψ v V :=
  h.semisimple hss v V hV

lemma compatibility_pure {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    {LP : LocalPredicates F G E} {FP : FieldPredicates F G E}
    {r : ℕ} {ρ : Rep G E r} {ψ : Fam F r} (h : IsCompatible LP FP ρ ψ)
    {w : ℤ} (hp : FP.IsPure ρ w) :
    (∀ (v : HeightOneSpectrum (𝓞 F)) (V : LP.WD r),
      LP.IsWeilDeligneAt ρ v V →
        LP.SemisimplifiesAt ρ ψ v V ∧ LP.WeightPureAt ρ ψ v V w) ∧
    (∀ τ : F →+* ℂ, ∀ i : Fin r,
      (ψ.inf τ).p i + (ψ.inf τ).q i = w) :=
  h.pure w hp

lemma compatibility_places {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    {LP : LocalPredicates F G E} {FP : FieldPredicates F G E}
    {r : ℕ} {ρ : Rep G E r} {ψ : Fam F r} (h : IsCompatible LP FP ρ ψ)
    (v : HeightOneSpectrum (𝓞 F)) (V : LP.WD r)
    (hV : LP.IsWeilDeligneAt ρ v V) :
    (LP.IsSemistable ρ ↔ (ψ.fin v).inv = ⊤) ∧
    ((IsSemisimple ρ ∨ ∃ w : ℤ, FP.IsPure ρ w) →
      (LP.IsUnramifiedOrCrystalline ρ ↔ (ψ.fin v).unr)) :=
  h.places v V hV

lemma compatibility_hodgeTate {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    {LP : LocalPredicates F G E} {FP : FieldPredicates F G E}
    {r : ℕ} {ρ : Rep G E r} {ψ : Fam F r} (h : IsCompatible LP FP ρ ψ)
    (τ : F →+* ℂ) :
    LP.HodgeBasis ψ τ ∧
    (∀ h' : Multiset ℤ,
      LP.HasWeights ρ τ h' ↔ h' = Finset.univ.val.map (ψ.inf τ).p) ∧
    (∀ h' : Multiset ℤ,
      LP.HasWeights ρ (LP.conj τ) h' ↔ h' = Finset.univ.val.map (ψ.inf τ).q) :=
  h.hodgeTate τ

/-! ## 4. Automorphy, block decomposition and the unique cuspidal member -/

/-- An automorphic representation, together with the local reciprocity relation
to a member of the automorphic family. -/
structure AutomorphicRep (F : Type*) [Field F] [NumberField F] (r : ℕ) where
  cuspidal : Prop
  isRec : Fam F r → Prop

/-- The `Gs.IsAutomorphic.series` field (Challenge.lean, line 33775): a
block decomposition of `ρ` into irreducible, semisimple, pure pieces, each
paired with a cuspidal automorphic representation and compatible. -/
structure IsAutomorphic {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    (LP : LocalPredicates F G E) (FP : FieldPredicates F G E)
    {r : ℕ} (ρ : Rep G E r) (ψ : Fam F r) : Prop where
  series : ∃ (s : ℕ) (d : Fin s → ℕ) (e : (Σ i, Fin (d i)) ≃ Fin r)
      (τ : ∀ i, Rep G E (d i)),
    HasPieces e ρ τ ∧
    ∀ i,
      IsIrreducible (τ i) ∧ IsSemisimple (τ i) ∧
      (∃ w : ℤ, FP.IsPure (τ i) w) ∧
      ∃ (π : AutomorphicRep F (d i)) (χ : Fam F (d i)),
        π.cuspidal ∧ π.isRec χ ∧ FP.Matching (τ i) χ ∧
        IsCompatible LP FP (τ i) χ

/-- The `Gs.Automorphy` conclusion of `Challenge.lean`, line 33803. -/
def Automorphy {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    (LP : LocalPredicates F G E) (FP : FieldPredicates F G E) : Prop :=
  ∀ (r : ℕ) (ρ : Rep G E r) (ψ : Fam F r),
    FP.Geometric ρ → FP.Isobaric ψ → FP.Matching ρ ψ →
      IsAutomorphic LP FP ρ ψ

/-- From automorphy, `HasPieces`, and irreducibility of `ρ`, there is a unique
nonzero constituent.  It is isomorphic to `ρ` (hence has the same dimension),
is irreducible, semisimple and pure, and is paired with a cuspidal member. -/
theorem unique_nonzero_cuspidal_member {F G E : Type*} [Field F] [NumberField F]
    [Group G] [Field E]
    {LP : LocalPredicates F G E} {FP : FieldPredicates F G E}
    {r : ℕ} {ρ : Rep G E r} {ψ : Fam F r}
    (ha : IsAutomorphic LP FP ρ ψ) (hirr : IsIrreducible ρ) :
    ∃ (s : ℕ) (d : Fin s → ℕ) (e : (Σ i, Fin (d i)) ≃ Fin r)
      (τ : ∀ i, Rep G E (d i)) (i0 : Fin s),
      HasPieces e ρ τ ∧ 0 < d i0 ∧ (∀ j : Fin s, j ≠ i0 → d j = 0) ∧
      d i0 = r ∧ IsIrreducible (τ i0) ∧ IsSemisimple (τ i0) ∧
      (∃ w : ℤ, FP.IsPure (τ i0) w) ∧
      IsEquivalent ρ (τ i0) ∧ IsFactorOf ρ (τ i0) ∧
      ∃ (π : AutomorphicRep F (d i0)) (χ : Fam F (d i0)),
        π.cuspidal ∧ π.isRec χ ∧ FP.Matching (τ i0) χ ∧
        IsCompatible LP FP (τ i0) χ := by
  rcases ha.series with ⟨s, d, e, τ, hpieces, hprops⟩
  rcases unique_positive_block e ρ τ hirr hpieces with ⟨i0, hi0, hzero⟩
  rcases hpieces with ⟨T, hblocks⟩
  rcases uniqueBlock_equiv e ρ τ T hblocks hi0 hzero with ⟨e0, _, Φ, hΦ⟩
  have hd_eq : d i0 = r := by
    have hc := Fintype.card_congr e0
    simpa using hc
  have hequiv : IsEquivalent ρ (τ i0) := ⟨Φ, hΦ⟩
  have hfactor : IsFactorOf ρ (τ i0) := hequiv.isFactorOf
  rcases hprops i0 with ⟨hirrτ, hssτ, hpureτ, π, χ, hcus, hrec, hmatchτ, hcompatτ⟩
  exact ⟨s, d, e, τ, i0, ⟨T, hblocks⟩, hi0, hzero, hd_eq, hirrτ, hssτ, hpureτ,
    hequiv, hfactor, π, χ, hcus, hrec, hmatchτ, hcompatτ⟩

/-! ## 5. The geometric reciprocity interface -/

/-- On an arbitrary number field and in arbitrary finite dimension, the
upstream locality, geometric representations, compatibility and automorphy
inputs yield: one common local Langlands datum with additive character, a
matching family for every geometric representation (with purity in the
irreducible case), all four compatibility fields, and a unique nonzero
cuspidal constituent when the geometric representation is irreducible. -/
theorem geometric_reciprocity_interface
    {Art Eps Rec Add : Type*}
    {LLP : LocalLanglandsPredicates Art Eps Rec Add}
    (hLLC : LLCStatement LLP)
    {F : Type*} [Field F] [NumberField F]
    {G E : Type*} [Group G] [Field E]
    (LP : LocalPredicates F G E) (FP : FieldPredicates F G E)
    (hGeo : GeometricRepresentations FP)
    (hComp : Compatibility LP FP)
    (hAut : Automorphy LP FP) :
    (∃ a ε rec χ, IsLocalLanglandsData LLP a ε rec ∧ LLP.isAdditive χ ∧
      (∀ a', LLP.isArt a' → a' = a) ∧
      (∀ ε', LLP.isEps a ε' → LLP.sameEps ε ε') ∧
      (∀ rec', LLP.isCorr a ε rec' → LLP.sameRec rec rec')) ∧
    (∀ (r : ℕ) (ρ : Rep G E r), FP.Geometric ρ →
      ∃ ψ : Fam F r, FP.Isobaric ψ ∧ FP.Algebraic ψ ∧ FP.Matching ρ ψ ∧
        (∀ ψ', FP.Isobaric ψ' → (FP.Matching ρ ψ' ↔ FP.Iso ψ ψ')) ∧
        (IsIrreducible ρ → ∃ w : ℤ, FP.IsPure ρ w)) ∧
    (∀ (r : ℕ) (ρ : Rep G E r) (ψ : Fam F r),
      FP.Geometric ρ → FP.Isobaric ψ → FP.Matching ρ ψ →
        IsCompatible LP FP ρ ψ) ∧
    (∀ (r : ℕ) (ρ : Rep G E r) (ψ : Fam F r),
      FP.Geometric ρ → FP.Isobaric ψ → FP.Matching ρ ψ → IsIrreducible ρ →
        ∃ (s : ℕ) (d : Fin s → ℕ) (e : (Σ i, Fin (d i)) ≃ Fin r)
          (τ : ∀ i, Rep G E (d i)) (i0 : Fin s),
          HasPieces e ρ τ ∧ 0 < d i0 ∧ (∀ j : Fin s, j ≠ i0 → d j = 0) ∧
          d i0 = r ∧ IsIrreducible (τ i0) ∧ IsSemisimple (τ i0) ∧
          (∃ w : ℤ, FP.IsPure (τ i0) w) ∧
          IsEquivalent ρ (τ i0) ∧ IsFactorOf ρ (τ i0) ∧
          ∃ (π : AutomorphicRep F (d i0)) (χ : Fam F (d i0)),
            π.cuspidal ∧ π.isRec χ ∧ FP.Matching (τ i0) χ ∧
            IsCompatible LP FP (τ i0) χ) := by
  refine ⟨words_common_local_data hLLC, ?_, ?_, ?_⟩
  · intro r ρ hgeo
    exact geometric_representation_data hGeo hgeo
  · intro r ρ ψ hgeo hiso hmatch
    exact compatibility_data hComp hgeo hiso hmatch
  · intro r ρ ψ hgeo hiso hmatch hirr
    exact unique_nonzero_cuspidal_member (hAut r ρ ψ hgeo hiso hmatch) hirr

end Upstream.GLn

end

end Harder
