import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.Index

/-!
# Z07 · 抛物诱导、模特征与正平移

设 `A` 为交换环，`G` 为群，`P ≤ G` 为抛物子群，`χ : P → A` 为乘性函数（特征标）。

* `inducedSubmodule P χ`：抛物诱导 `Ind_P^G(χ)`，即满足 `f (p * g) = χ p * f g` 的函数 `G → A`；
  `G` 通过右平移作用（`inducedRep`），在单位元处的取值满足 `χ p * F(p · f) = F(f)`。
  `normalizedInduction` 取 `χ · δ^{1/2}` 为诱导特征标；当 `χ` 在 `K ≤ P` 上平凡时诱导表示含 `K`-不变向量
  （`sphericalVector`）。
* 对子群 `N₀` 与 Levi 环面元 `z`：共轭 `z N₀ z⁻¹`（`conjSub`）、正性 `IsPositive z N₀`、
  模特征 `δ_P(z) = [N₀ : z N₀ z⁻¹]⁻¹`（`modularChar z N₀` 为指数 `[N₀ : zN₀z⁻¹]`），
  正元的模特征乘法（`modularChar_mul`），以及陪集代表系的基数（`card_conjReps`）。
* Hecke 算子 `heckeOp ρ c`：对右陪集代表系 `c` 求和 `∑ g ∈ c, ρ g`；在 `K`-不变向量上与代表系无关
  （`heckeOp_rightReps`）。
-/

open scoped BigOperators

namespace Harder

variable {A G : Type*} [CommRing A] [Group G]

/-! ### 抛物诱导 -/

/-- 抛物诱导：满足 `f (p * g) = χ p * f g` 的函数构成的子模。 -/
def inducedSubmodule (P : Subgroup G) (χ : ↥P → A) (_hχ : ∀ p q : ↥P, χ (p * q) = χ p * χ q) :
    Submodule A (G → A) where
  carrier := {f | ∀ (p : ↥P) (g : G), f (p.1 * g) = χ p * f g}
  add_mem' := by
    intro f g hf hg p x
    have h1 := hf p x
    have h2 := hg p x
    simp only [Pi.add_apply, h1, h2]
    ring
  zero_mem' := by
    intro p x
    simp
  smul_mem' := by
    intro c f hf p x
    have h1 := hf p x
    simp only [Pi.smul_apply, smul_eq_mul, h1]
    ring

lemma mem_inducedSubmodule_iff {P : Subgroup G} {χ : ↥P → A} {hχ} {f : G → A} :
    f ∈ inducedSubmodule P χ hχ ↔ ∀ (p : ↥P) (g : G), f (p.1 * g) = χ p * f g := Iff.rfl

/-- 右平移 `(R_g f)(x) = f (x * g)`。 -/
def rightTrans (g : G) : (G → A) →ₗ[A] (G → A) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rightTrans_apply (g : G) (f : G → A) (x : G) : rightTrans g f x = f (x * g) := rfl

lemma rightTrans_mul (g₁ g₂ : G) : rightTrans (g₁ * g₂) = LinearMap.comp (rightTrans (A := A) g₁) (rightTrans g₂) := by
  ext f x
  simp [rightTrans_apply, mul_assoc]

lemma map_rightTrans_induced {P : Subgroup G} {χ : ↥P → A} {hχ} (g : G) :
    Submodule.map (rightTrans g) (inducedSubmodule P χ hχ) ≤ inducedSubmodule P χ hχ := by
  rintro _ ⟨f, hf, rfl⟩ p x
  have h := (mem_inducedSubmodule_iff.mp hf) p (x * g)
  simp only [rightTrans_apply]
  rw [mul_assoc]
  exact h

/-- 抛物诱导上的 `G`-表示：右平移 `(g · f)(x) = f (x * g)`。 -/
def inducedRep (P : Subgroup G) (χ : ↥P → A) (hχ : ∀ p q : ↥P, χ (p * q) = χ p * χ q) :
    G →* ((inducedSubmodule P χ hχ) →ₗ[A] (inducedSubmodule P χ hχ)) where
  toFun g := LinearMap.codRestrict _ ((rightTrans g).comp (Submodule.subtype _)) (fun x => by
    have hx : (x : G → A) ∈ inducedSubmodule P χ hχ := x.2
    exact map_rightTrans_induced g (Submodule.mem_map_of_mem hx))
  map_one' := by
    ext f x
    simp [rightTrans_apply]
  map_mul' g₁ g₂ := by
    ext f x
    simp [rightTrans_apply, mul_assoc]

lemma inducedRep_apply {P : Subgroup G} {χ : ↥P → A} {hχ} (g : G)
    (f : inducedSubmodule P χ hχ) (x : G) :
    (inducedRep P χ hχ g f : G → A) x = (f : G → A) (x * g) := rfl

/-- 在单位元处的取值 `F(f) = f 1` 满足 `F(p · f) = χ p * F(f)`。 -/
lemma inducedRep_eval {P : Subgroup G} {χ : ↥P → A} {hχ} (p : ↥P)
    (f : inducedSubmodule P χ hχ) :
    (inducedRep P χ hχ p.1 f : G → A) 1 = χ p * (f : G → A) 1 := by
  rw [inducedRep_apply]
  have h := (mem_inducedSubmodule_iff.mp f.2) p 1
  simpa using h

/-- 正规化诱导：`i_P^G(χ) = Ind_P^G(χ · δ^{1/2})`，其中 `sq` 是模特征的平方根（乘性）。 -/
abbrev normalizedInduction (P : Subgroup G) (χ : ↥P → A) (sq : ↥P → A)
    (hχ : ∀ p q : ↥P, χ (p * q) = χ p * χ q) (hsq : ∀ p q : ↥P, sq (p * q) = sq p * sq q) :
    Submodule A (G → A) :=
  inducedSubmodule P (fun p => χ p * sq p) (fun p q => by simp only [hχ, hsq]; ring)

open Classical in
/-- 球面向量：`P` 的特征标函数。 -/
noncomputable def sphericalVector (P : Subgroup G) (χ : ↥P → A) : G → A :=
  fun x => if h : x ∈ P then χ ⟨x, h⟩ else 0

lemma sphericalVector_mem {P : Subgroup G} {χ : ↥P → A} (hχ : ∀ p q : ↥P, χ (p * q) = χ p * χ q) :
    sphericalVector P χ ∈ inducedSubmodule P χ hχ := by
  intro p x
  by_cases hx : x ∈ P
  · have hp : p.1 * x ∈ P := P.mul_mem p.2 hx
    simp only [sphericalVector, dite_eq_left hp, dite_eq_left hx]
    exact hχ p ⟨x, hx⟩
  · have hp : p.1 * x ∉ P := by
      intro h
      refine hx ?_
      have := P.mul_mem (P.inv_mem p.2) h
      simpa using this
    simp [sphericalVector, hp, hx]

open Classical in
lemma sphericalVector_invariant {P : Subgroup G} {χ : ↥P → A} (hχ : ∀ p q : ↥P, χ (p * q) = χ p * χ q)
    {K : Subgroup G} (hKP : K ≤ P) (hK : ∀ k : ↥K, (χ ⟨k.1, hKP k.2⟩ : A) = 1)
    (k : G) (hk : k ∈ K) :
    inducedRep P χ hχ k ⟨sphericalVector P χ, sphericalVector_mem hχ⟩ =
      ⟨sphericalVector P χ, sphericalVector_mem hχ⟩ := by
  apply Subtype.ext
  funext x
  show sphericalVector P χ (x * k) = sphericalVector P χ x
  by_cases hx : x ∈ P
  · have h1 : x * k ∈ P := P.mul_mem hx (hKP hk)
    have h2 : (χ ⟨k, hKP hk⟩ : A) = 1 := hK ⟨k, hk⟩
    have h := hχ ⟨x, hx⟩ ⟨k, hKP hk⟩
    simp only [sphericalVector, dite_eq_left h1, dite_eq_left hx]
    show χ (⟨x, hx⟩ * ⟨k, hKP hk⟩) = χ ⟨x, hx⟩
    rw [h, h2, mul_one]
  · have hk' : x * k ∉ P := by
      intro h
      refine hx ?_
      have hh := P.mul_mem h (P.inv_mem (hKP hk))
      simpa [mul_assoc] using hh
    simp [sphericalVector, hk', hx]

/-! ### 模特征 -/

/-- 共轭子群 `z N₀ z⁻¹`。 -/
def conjSub (z : G) (N₀ : Subgroup G) : Subgroup G := N₀.map (MulAut.conj z)

lemma mem_conjSub {z : G} {N₀ : Subgroup G} {x : G} :
    x ∈ conjSub z N₀ ↔ z⁻¹ * x * z ∈ N₀ := by
  constructor
  · intro hx
    rw [conjSub, Subgroup.mem_map] at hx
    obtain ⟨y, hy, h⟩ := hx
    subst h
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hy
    rw [conjSub, Subgroup.mem_map]
    exact ⟨z⁻¹ * x * z, hy, by simp [MulAut.conj_apply, mul_assoc]⟩

lemma conjSub_mul (z z' : G) (N₀ : Subgroup G) :
    conjSub (z * z') N₀ = conjSub z (conjSub z' N₀) := by
  simp only [conjSub, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

/-- 正性：`z N₀ z⁻¹ ≤ N₀`。 -/
def IsPositive (z : G) (N₀ : Subgroup G) : Prop := conjSub z N₀ ≤ N₀

lemma isPositive_iff {z : G} {N₀ : Subgroup G} :
    IsPositive z N₀ ↔ ∀ n ∈ N₀, z * n * z⁻¹ ∈ N₀ := by
  constructor
  · intro h n hn
    have hx : MulAut.conj z n ∈ conjSub z N₀ := by
      rw [conjSub, Subgroup.mem_map]
      exact ⟨n, hn, rfl⟩
    simpa [MulAut.conj_apply] using h hx
  · intro h x hx
    rw [conjSub, Subgroup.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [MulAut.conj_apply] using h y hy

/-- 模特征的指数：`[N₀ : z N₀ z⁻¹]`，于是 `δ_P(z) = (modularChar z N₀ : A)⁻¹`。 -/
noncomputable def modularChar (z : G) (N₀ : Subgroup G) : ℕ := (conjSub z N₀).relIndex N₀

lemma modularChar_eq_card (z : G) (N₀ : Subgroup G) :
    modularChar z N₀ = Nat.card (↥N₀ ⧸ (conjSub z N₀).subgroupOf N₀) := by
  unfold modularChar Subgroup.relIndex
  exact Subgroup.index_eq_card _

/-- 正元的模特征乘法。 -/
lemma modularChar_mul {z z' : G} {N₀ : Subgroup G} (hz : IsPositive z N₀)
    (hz' : IsPositive z' N₀) : modularChar (z * z') N₀ = modularChar z N₀ * modularChar z' N₀ := by
  have hN₁ : conjSub z' N₀ ≤ N₀ := hz'
  have h3 : conjSub (z * z') N₀ ≤ conjSub z N₀ := by
    rw [conjSub_mul]
    exact Subgroup.map_mono hN₁
  have h2 : conjSub z N₀ ≤ N₀ := hz
  have htower := Subgroup.relIndex_mul_relIndex _ _ _ h3 h2
  rw [conjSub_mul] at htower
  have hinj : Function.Injective (fun x : G => (MulAut.conj z : G →* G) x) := by
    intro a b h
    apply (MulAut.conj z).injective
    exact h
  have hmap := Subgroup.relIndex_map_map_of_injective (conjSub z' N₀) N₀ hinj
  unfold modularChar
  rw [conjSub_mul, ← htower, ← hmap]
  simp only [conjSub, Subgroup.map_map, mul_comm]

/-! ### 陪集代表系 -/

/-- `z N₀ z⁻¹` 在 `N₀` 中的右陪集代表系。 -/
structure ConjReps (z : G) (N₀ : Subgroup G) (Ns : Finset ↥N₀) : Prop where
  rep_exists : ∀ n₀ : ↥N₀, ∃ n ∈ Ns, ((n : G)⁻¹ * (n₀ : G)) ∈ conjSub z N₀
  unique : ∀ n₁ ∈ Ns, ∀ n₂ ∈ Ns, ((n₁ : G)⁻¹ * (n₂ : G)) ∈ conjSub z N₀ → n₁ = n₂

lemma card_conjReps {z : G} {N₀ : Subgroup G} {Ns : Finset ↥N₀} (h : ConjReps z N₀ Ns) :
    Ns.card = modularChar z N₀ := by
  classical
  let f : ↥Ns → ↥N₀ ⧸ (conjSub z N₀).subgroupOf N₀ := fun n => ⟦(n : ↥N₀)⟧
  have hinj : Function.Injective f := by
    rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hq
    have hm := QuotientGroup.eq.mp hq
    rw [Subgroup.mem_subgroupOf] at hm
    change ((n₁ : G)⁻¹ * (n₂ : G)) ∈ conjSub z N₀ at hm
    exact Subtype.ext (h.unique n₁ hn₁ n₂ hn₂ hm)
  have hsurj : Function.Surjective f := by
    rintro q
    obtain ⟨n₀, rfl⟩ := Quotient.exists_rep q
    obtain ⟨n, hn, hmem⟩ := h.rep_exists n₀
    refine ⟨⟨n, hn⟩, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf]
    exact hmem
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  have inst : Fintype (↥N₀ ⧸ (conjSub z N₀).subgroupOf N₀) := Fintype.ofBijective f hbij
  rw [modularChar_eq_card, @Nat.card_eq_fintype_card _ inst, ← Fintype.card_coe,
    Fintype.card_of_bijective (f := f) hbij]

/-! ### Hecke 算子 -/

section Hecke

variable {M : Type*} [AddCommGroup M] [Module A M] (ρ : G →* (M →ₗ[A] M))

/-- Hecke 算子：对有限代表系求和 `∑ g ∈ c, ρ g m`。 -/
def heckeOp (c : Finset G) (m : M) : M := ∑ g ∈ c, ρ g m

lemma heckeOp_const_right {K : Subgroup G} (m : M) (hm : ∀ k ∈ K, ρ k m = m) (g : G) (k : G)
    (hk : k ∈ K) : ρ (g * k) m = ρ g m := by
  rw [map_mul]
  simp only [Module.End.mul_apply, hm k hk]

/-- `K z K` 对 `K` 的右陪集代表系。 -/
structure RightReps (K : Subgroup G) (z : G) (c : Finset G) : Prop where
  mem : ∀ g ∈ c, ∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ * z * k₂ = g
  cover : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∃ g ∈ c, ∃ k ∈ K, k₁ * z * k₂ = g * k
  unique : ∀ g₁ ∈ c, ∀ g₂ ∈ c, ∀ k ∈ K, g₁ * k = g₂ → g₁ = g₂

lemma heckeOp_rightReps {K : Subgroup G} {z : G} {c c' : Finset G} (hc : RightReps K z c)
    (hc' : RightReps K z c') (m : M) (hm : ∀ k ∈ K, ρ k m = m) :
    heckeOp ρ c m = heckeOp ρ c' m := by
  classical
  have key : ∀ g : ↥c, ∃ g' : ↥c', ∃ k, k ∈ K ∧ (g' : G) * k = (g : G) := by
    rintro ⟨g, hg⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hc.mem g hg
    obtain ⟨g', hg', k, hk, h⟩ := hc'.cover k₁ hk₁ k₂ hk₂
    exact ⟨⟨g', hg'⟩, k, hk, h.symm⟩
  choose f k h2 h3 using key
  unfold heckeOp
  rw [← Finset.sum_attach c, ← Finset.sum_attach c']
  refine Finset.sum_nbij f (fun g _ => Finset.mem_attach _ _) ?_ ?_ ?_
  · intro g₁ _ g₂ _ heq
    have hk' : (k g₁)⁻¹ * (k g₂) ∈ K := K.mul_mem (K.inv_mem (h2 _)) (h2 _)
    apply Subtype.ext
    refine hc.unique (g₁ : G) g₁.2 (g₂ : G) g₂.2 ((k g₁)⁻¹ * (k g₂)) hk' ?_
    calc (g₁ : G) * ((k g₁)⁻¹ * (k g₂))
        = ((f g₁ : G) * k g₁) * ((k g₁)⁻¹ * (k g₂)) := by rw [h3 _]
      _ = ((f g₂ : G) * k g₁) * ((k g₁)⁻¹ * (k g₂)) := by rw [heq]
      _ = (f g₂ : G) * ((k g₁ * (k g₁)⁻¹) * k g₂) := by simp only [mul_assoc]
      _ = (f g₂ : G) * (1 * k g₂) := by rw [mul_inv_cancel]
      _ = (f g₂ : G) * k g₂ := by rw [one_mul]
      _ = (g₂ : G) := h3 _
  · intro g' _
    obtain ⟨k₁, hk₁, k₂, hk₂, hmem⟩ := hc'.mem g' g'.2
    obtain ⟨g, hg, k₀, hk₀, h⟩ := hc.cover k₁ hk₁ k₂ hk₂
    refine ⟨⟨g, hg⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    have hk' : (k ⟨g, hg⟩) * k₀ ∈ K := K.mul_mem (h2 _) hk₀
    refine hc'.unique (f ⟨g, hg⟩) (f ⟨g, hg⟩).2 (g' : G) g'.2 ((k ⟨g, hg⟩) * k₀) hk' ?_
    rw [← mul_assoc, h3 _, ← h, ← hmem]
  · intro g _
    have h4 := heckeOp_const_right ρ m hm (f g) (k g) (h2 g)
    rw [h3 g] at h4
    exact h4

end Hecke

end Harder
