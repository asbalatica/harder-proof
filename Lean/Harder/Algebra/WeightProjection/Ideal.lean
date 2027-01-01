import Harder.Algebra.WeightProjection.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Z01 · 齐次生成理想在逐权投影下的稳定性与商环上的投影

设 `A = MvPowerSeries ι R`。由齐次元素生成的理想 `I` 在每个逐权投影 `pr_γ` 下稳定
（`projWeight_mem_ideal_span`）。证明先用 `Submodule.mem_span_finite_of_mem_span` 把理想中的元素
缩到有限多个生成元，再对生成元逐个归纳：`a + c * f` 的投影拆成 `pr_γ a` 与 `pr_γ (c * f)`，
后者由齐次因子的权移 `projWeight_mul_right` 化为 `pr_{γ-δ}(c) * f`，仍在理想中。
（注意理想的 `span_induction` 中 `smul` 是用幂级数乘，而投影只对基环 `R` 线性，故不能直接归纳。）

因此当 `I` 在所有权下稳定时，投影诱导到商环 `A ⧸ I` 上的 `R`-线性自同态
（`projWeightQuotient`），与商映射交换，并保持幂等与正交。
-/

open scoped BigOperators

namespace Harder

variable {ι Γ R : Type*} [Fintype ι] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]

/-- 对有限个齐次生成元逐个归纳：由 `T ⊆ S` 生成的理想在投影下落入 `Ideal.span S`。 -/
lemma projWeight_mem_ideal_span_finset_aux (χ : ι → Γ) {S : Set (MvPowerSeries ι R)}
    (hS : ∀ f ∈ S, ∃ δ, IsHomogeneousWeight χ δ f) (γ : Γ) :
    ∀ T : Finset (MvPowerSeries ι R), ↑T ⊆ S →
      ∀ a ∈ Ideal.span (↑T : Set (MvPowerSeries ι R)), projWeight χ γ a ∈ Ideal.span S := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro _ a ha
      have ha0 : a = 0 := by simpa using ha
      rw [ha0]
      simp
  | insert f T hf ih =>
      intro hTS a ha
      rw [Finset.coe_insert] at ha
      obtain ⟨c, hc⟩ := (Ideal.mem_span_insert' a f (↑T)).mp ha
      have hfS : f ∈ S := hTS (by simp)
      obtain ⟨δ, hδ⟩ := hS f hfS
      have h1 := ih (fun x hx => hTS (by rw [Finset.coe_insert]; exact Or.inr hx)) _ hc
      have h2 : projWeight χ γ (c * f) ∈ Ideal.span S := by
        rw [projWeight_mul_right χ c f γ hδ]
        exact Ideal.mul_mem_left _ _ (Submodule.subset_span hfS)
      have h : projWeight χ γ (a + c * f) =
          projWeight χ γ a + projWeight χ γ (c * f) := projWeight_add χ γ a (c * f)
      have hsub : projWeight χ γ a = projWeight χ γ (a + c * f) - projWeight χ γ (c * f) :=
        eq_sub_of_add_eq h.symm
      rw [hsub]
      exact Ideal.sub_mem (Ideal.span S) h1 h2

/-- 由齐次元素（权任意）组成的集合所生成的理想在每个逐权投影下稳定。 -/
lemma projWeight_mem_ideal_span (χ : ι → Γ) {S : Set (MvPowerSeries ι R)}
    (hS : ∀ f ∈ S, ∃ δ, IsHomogeneousWeight χ δ f) {a : MvPowerSeries ι R}
    (ha : a ∈ Ideal.span S) (γ : Γ) : projWeight χ γ a ∈ Ideal.span S := by
  obtain ⟨T, hTS, haT⟩ := Submodule.mem_span_finite_of_mem_span ha
  exact projWeight_mem_ideal_span_finset_aux χ hS γ T hTS a haT

/-- 有限个齐次元素生成的理想在每个逐权投影下稳定。 -/
lemma projWeight_mem_ideal_span_finset (χ : ι → Γ) (s : Finset (MvPowerSeries ι R))
    (δ : MvPowerSeries ι R → Γ) (hs : ∀ f ∈ s, IsHomogeneousWeight χ (δ f) f)
    {a : MvPowerSeries ι R} (ha : a ∈ Ideal.span (s : Set (MvPowerSeries ι R))) (γ : Γ) :
    projWeight χ γ a ∈ Ideal.span (s : Set (MvPowerSeries ι R)) :=
  projWeight_mem_ideal_span χ (fun f hf => ⟨δ f, hs f hf⟩) ha γ

/-- 有限个齐次元素生成的理想满足商上投影的稳定性假设。 -/
lemma ideal_span_finset_stable (χ : ι → Γ) (s : Finset (MvPowerSeries ι R))
    (δ : MvPowerSeries ι R → Γ) (hs : ∀ f ∈ s, IsHomogeneousWeight χ (δ f) f) :
    ∀ a ∈ Ideal.span (s : Set (MvPowerSeries ι R)), ∀ γ,
      projWeight χ γ a ∈ Ideal.span (s : Set (MvPowerSeries ι R)) :=
  fun _ ha γ => projWeight_mem_ideal_span_finset χ s δ hs ha γ

/-- 逐权投影在商环 `A ⧸ I` 上诱导的 `R`-线性自同态，要求 `I` 在所有权投影下稳定。 -/
noncomputable def projWeightQuotient (χ : ι → Γ) (γ : Γ) (I : Ideal (MvPowerSeries ι R))
    (hI : ∀ a ∈ I, ∀ γ, projWeight χ γ a ∈ I) :
    (MvPowerSeries ι R) ⧸ I →ₗ[R] (MvPowerSeries ι R) ⧸ I where
  toFun := Quotient.lift (fun a => Submodule.Quotient.mk (projWeight χ γ a))
    (fun a b hab => (Submodule.Quotient.eq (↑I)).2 (by
      have hab' : a - b ∈ (↑I : Submodule (MvPowerSeries ι R) (MvPowerSeries ι R)) :=
        (Submodule.Quotient.eq (↑I)).mp (Quotient.sound hab)
      rw [← projWeight_sub χ γ a b]
      exact hI _ hab' γ))
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    show Quotient.lift _ _ (Submodule.Quotient.mk a + Submodule.Quotient.mk b) = _
    rw [← Submodule.Quotient.mk_add]
    show Submodule.Quotient.mk (projWeight χ γ (a + b)) =
      Quotient.lift _ _ (Quotient.mk (Submodule.quotientRel (↑I : Submodule _ _)) a) +
      Quotient.lift _ _ (Quotient.mk (Submodule.quotientRel (↑I : Submodule _ _)) b)
    rw [Quotient.lift_mk, Quotient.lift_mk, projWeight_add]
    exact (Submodule.Quotient.mk_add _).symm
  map_smul' := by
    intro c x
    refine Quotient.inductionOn' x (fun a => ?_)
    show Quotient.lift _ _ (c • Submodule.Quotient.mk a) = _
    rw [← Submodule.Quotient.mk_smul]
    show Submodule.Quotient.mk (projWeight χ γ (c • a)) =
      c • Quotient.lift _ _ (Quotient.mk (Submodule.quotientRel (↑I : Submodule _ _)) a)
    rw [Quotient.lift_mk, projWeight_smul]
    exact (Submodule.Quotient.mk_smul _ c _).symm

@[simp] lemma projWeightQuotient_mk (χ : ι → Γ) (γ : Γ) (I : Ideal (MvPowerSeries ι R))
    (hI : ∀ a ∈ I, ∀ γ, projWeight χ γ a ∈ I) (a : MvPowerSeries ι R) :
    projWeightQuotient χ γ I hI (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (projWeight χ γ a) :=
  rfl

/-- 商上的投影与商环同态交换。 -/
lemma projWeightQuotient_mkₐ (χ : ι → Γ) (γ : Γ) (I : Ideal (MvPowerSeries ι R))
    (hI : ∀ a ∈ I, ∀ γ, projWeight χ γ a ∈ I) (a : MvPowerSeries ι R) :
    projWeightQuotient χ γ I hI ((Ideal.Quotient.mkₐ (MvPowerSeries ι R) I) a) =
      (Ideal.Quotient.mkₐ (MvPowerSeries ι R) I) (projWeight χ γ a) :=
  rfl

/-- 良定义性的显式表述：模 `I` 相等的两个级数，其投影仍模 `I` 相等。 -/
lemma projWeightQuotient_sound (χ : ι → Γ) (γ : Γ) (I : Ideal (MvPowerSeries ι R))
    (hI : ∀ a ∈ I, ∀ γ, projWeight χ γ a ∈ I) {a b : MvPowerSeries ι R} (h : a - b ∈ I) :
    Submodule.Quotient.mk (projWeight χ γ a) =
      (Submodule.Quotient.mk (projWeight χ γ b) : (MvPowerSeries ι R) ⧸ I) := by
  have h0 : (Submodule.Quotient.mk (a - b) : (MvPowerSeries ι R) ⧸ I) = 0 := by
    rw [← Submodule.Quotient.mk_zero, Submodule.Quotient.eq (↑I)]
    simpa using h
  have h1 := congrArg (projWeightQuotient χ γ I hI) h0
  rw [projWeightQuotient_mk, projWeight_sub, map_zero, Submodule.Quotient.mk_sub] at h1
  exact sub_eq_zero.mp h1

@[simp] lemma projWeightQuotient_idem (χ : ι → Γ) (γ : Γ) (I : Ideal (MvPowerSeries ι R))
    (hI : ∀ a ∈ I, ∀ γ, projWeight χ γ a ∈ I) (x : (MvPowerSeries ι R) ⧸ I) :
    projWeightQuotient χ γ I hI (projWeightQuotient χ γ I hI x) = projWeightQuotient χ γ I hI x := by
  refine Quotient.inductionOn' x (fun a => ?_)
  show projWeightQuotient χ γ I hI (Submodule.Quotient.mk (projWeight χ γ a)) =
    projWeightQuotient χ γ I hI (Submodule.Quotient.mk a)
  rw [projWeightQuotient_mk, projWeightQuotient_mk, projWeight_idem]

lemma projWeightQuotient_orthogonal (χ : ι → Γ) {γ δ : Γ} (h : γ ≠ δ)
    (I : Ideal (MvPowerSeries ι R)) (hI : ∀ a ∈ I, ∀ γ, projWeight χ γ a ∈ I)
    (x : (MvPowerSeries ι R) ⧸ I) :
    projWeightQuotient χ γ I hI (projWeightQuotient χ δ I hI x) = 0 := by
  refine Quotient.inductionOn' x (fun a => ?_)
  show projWeightQuotient χ γ I hI (Submodule.Quotient.mk (projWeight χ δ a)) = 0
  rw [projWeightQuotient_mk, projWeight_orthogonal χ h, Submodule.Quotient.mk_zero]

/-- 有限齐次生成理想的商环上的逐权投影。 -/
noncomputable def projWeightQuotientSpan (χ : ι → Γ) (γ : Γ) (s : Finset (MvPowerSeries ι R))
    (δ : MvPowerSeries ι R → Γ) (hs : ∀ f ∈ s, IsHomogeneousWeight χ (δ f) f) :
    (MvPowerSeries ι R) ⧸ Ideal.span (s : Set (MvPowerSeries ι R)) →ₗ[R]
      (MvPowerSeries ι R) ⧸ Ideal.span (s : Set (MvPowerSeries ι R)) :=
  projWeightQuotient χ γ _ (ideal_span_finset_stable χ s δ hs)

@[simp] lemma projWeightQuotientSpan_mk (χ : ι → Γ) (γ : Γ) (s : Finset (MvPowerSeries ι R))
    (δ : MvPowerSeries ι R → Γ) (hs : ∀ f ∈ s, IsHomogeneousWeight χ (δ f) f)
    (a : MvPowerSeries ι R) :
    projWeightQuotientSpan χ γ s δ hs (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (projWeight χ γ a) :=
  rfl

end Harder
