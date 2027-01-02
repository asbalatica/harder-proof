import Harder.Hecke.Local.Induction
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Z07 · Jacquet 投影、Levi 等变与正平移的标准化

设 `A` 为交换环，`G` 为群，`M` 为 `A`-模，`ρ : G →* End(M)` 为表示。

* `jacquetRel ρ N`：由 `ρ n m − m`（`n ∈ N`）张成的子模；`jacquetMod` 为商，`jacquetProj` 为投影，
  它恰好杀死 `N` 的作用（`jacquetProj_N`）。
* `jacquetLevi`：`N` 的正规化子在 Jacquet 模上的作用；投影与之等变（`jacquetProj_equivariant`）。
* `IwahoriDecomp`：`K z K` 对 `K` 的右陪集由 `l * n * z`（`l ∈ Ls`, `n ∈ Ns`）无重复地代表；
  平移算子 `translation` 与 Levi 平移 `leviTranslation`，主恒等式
  `J(T_z m) = #Ns • J(T^L_z m)`，以及在 `sq * sq * #Ns = 1`（`sq = δ_P(z)^{1/2}`，
  `#Ns = [N₀ : zN₀z⁻¹] = δ_P(z)⁻¹`）下的正规化陈述 `sq • J (sq • T_z m) = J (T^L_z m)`。
* 中心平移：`[K z c K] = ρ(c) ∘ [K z K]`，`ρ(c)` 可逆时给出反演（强正中心元）；
  模特征在中心平移下不变。
-/

open scoped BigOperators

namespace Harder

section Jacquet

variable {A G M : Type*} [CommRing A] [Group G] [AddCommGroup M] [Module A M]
  (ρ : G →* (M →ₗ[A] M))

/-- 表示作用的乘法性：`ρ (g₁ * g₂) m = ρ g₁ (ρ g₂ m)`。 -/
lemma rep_mul_apply (g₁ g₂ : G) (m : M) : ρ (g₁ * g₂) m = ρ g₁ (ρ g₂ m) := by
  rw [MonoidHom.map_mul]; rfl

/-! ### Jacquet 关系与投影 -/

/-- Jacquet 关系：由 `ρ n m − m`（`n ∈ N`）张成。 -/
def jacquetRel (N : Subgroup G) : Submodule A M :=
  ⨆ n : ↥N, LinearMap.range (ρ n.1 - LinearMap.id)

lemma jacquetRel_generator {N : Subgroup G} {n : G} (hn : n ∈ N) (m : M) :
    ρ n m - m ∈ jacquetRel ρ N := by
  have h : ρ n m - m = (ρ n - LinearMap.id : M →ₗ[A] M) m := by simp
  rw [h]
  exact Submodule.mem_iSup_of_mem ⟨n, hn⟩ (LinearMap.mem_range_self _ m)

lemma le_jacquetRel {N : Subgroup G} {K : Submodule A M} (h : ∀ n ∈ N, ∀ m : M, ρ n m - m ∈ K) :
    jacquetRel ρ N ≤ K := by
  rw [jacquetRel]
  refine iSup_le ?_
  rintro ⟨n, hn⟩ x hx
  obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hx
  simpa using h n hn m

/-- Jacquet 模（`N`-余不变量）。 -/
abbrev jacquetMod (N : Subgroup G) : Type _ := M ⧸ jacquetRel ρ N

/-- Jacquet 投影。 -/
def jacquetProj (N : Subgroup G) : M →ₗ[A] jacquetMod ρ N := Submodule.mkQ _

lemma jacquetProj_eq_zero_iff {N : Subgroup G} {m : M} :
    jacquetProj ρ N m = 0 ↔ m ∈ jacquetRel ρ N := Submodule.Quotient.mk_eq_zero (jacquetRel ρ N)

/-- Jacquet 投影杀死 `N` 的作用。 -/
lemma jacquetProj_N {N : Subgroup G} {n : G} (hn : n ∈ N) (m : M) :
    jacquetProj ρ N (ρ n m) = jacquetProj ρ N m := by
  have h : jacquetProj ρ N (ρ n m - m) = 0 :=
    (Submodule.Quotient.mk_eq_zero (jacquetRel ρ N)).mpr (jacquetRel_generator ρ hn m)
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-! ### Levi 作用与等变性 -/

lemma jacquetRel_comap_le {N : Subgroup G} {g : G} (hg : ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    jacquetRel ρ N ≤ Submodule.comap (ρ g) (jacquetRel ρ N) := by
  intro x hx
  rw [jacquetRel] at hx
  refine (Submodule.mem_iSup _).mp hx _ ?_
  rintro ⟨n, hn⟩ y hy
  obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hy
  have hn2 : ρ g * ρ n = ρ (g * n * g⁻¹) * ρ g := by
    rw [← MonoidHom.map_mul, ← MonoidHom.map_mul]
    congr 1
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have key : ρ g ((ρ n - LinearMap.id : M →ₗ[A] M) m)
      = (ρ (g * n * g⁻¹) - LinearMap.id : M →ₗ[A] M) (ρ g m) := by
    calc ρ g ((ρ n - LinearMap.id : M →ₗ[A] M) m) = ρ g (ρ n m - m) := by
          rw [LinearMap.sub_apply, LinearMap.id_apply]
      _ = (ρ g * ρ n) m - ρ g m := by rw [Module.End.mul_apply, map_sub]
      _ = (ρ (g * n * g⁻¹) * ρ g) m - ρ g m := by rw [hn2]
      _ = (ρ (g * n * g⁻¹) - LinearMap.id : M →ₗ[A] M) (ρ g m) := by
          rw [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  show ρ g ((ρ n - LinearMap.id : M →ₗ[A] M) m) ∈ jacquetRel ρ N
  rw [jacquetRel, key]
  exact Submodule.mem_iSup_of_mem ⟨g * n * g⁻¹, hg n hn⟩ (LinearMap.mem_range_self _ (ρ g m))

/-- Levi 作用：`N` 的正规化子在 Jacquet 模上的作用。 -/
def jacquetLevi (N : Subgroup G) :
    ↥(Subgroup.normalizer (N : Set G)) →* (jacquetMod ρ N →ₗ[A] jacquetMod ρ N) where
  toFun l := Submodule.mapQ _ _ (ρ l.1)
    (jacquetRel_comap_le ρ fun n hn => (Subgroup.mem_normalizer_iff.mp l.2 n).mp hn)
  map_one' := by
    ext x
    show Submodule.Quotient.mk (ρ (1 : G) x) = Submodule.Quotient.mk x
    simp only [map_one, Module.End.one_apply]
  map_mul' l₁ l₂ := by
    ext x
    show Submodule.Quotient.mk (ρ ((l₁ * l₂ : ↥(Subgroup.normalizer (N : Set G))) : G) x)
      = Submodule.Quotient.mk (ρ (l₁ : G) (ρ (l₂ : G) x))
    rw [Subgroup.coe_mul, MonoidHom.map_mul]
    rfl

/-- Jacquet 投影与 Levi 作用等变。 -/
lemma jacquetProj_equivariant {N : Subgroup G} (l : G) (hl : l ∈ Subgroup.normalizer (N : Set G))
    (m : M) :
    jacquetProj ρ N (ρ l m) = jacquetLevi ρ N ⟨l, hl⟩ (jacquetProj ρ N m) := rfl

/-! ### Iwahori 分解与平移算子 -/

/-- Iwahori 分解：`K z K` 对 `K` 的右陪集代表系 `c` 恰为 `l * n * z`（`l ∈ Ls`, `n ∈ Ns`），无重复。 -/
structure IwahoriDecomp (K : Subgroup G) (z : G) (Ls Ns : Finset G) (c : Finset G) : Prop where
  reps : RightReps K z c
  toRep : ∀ l ∈ Ls, ∀ n ∈ Ns, l * n * z ∈ c
  ofRep : ∀ g ∈ c, ∃ l ∈ Ls, ∃ n ∈ Ns, l * n * z = g
  inj : ∀ l₁ ∈ Ls, ∀ n₁ ∈ Ns, ∀ l₂ ∈ Ls, ∀ n₂ ∈ Ns,
    l₁ * n₁ * z = l₂ * n₂ * z → l₁ = l₂ ∧ n₁ = n₂

/-- 由 `Finset.image` 给出的 Iwahori 分解。 -/
lemma iwahoriDecomp_of_image [DecidableEq G] {K : Subgroup G} {z : G} {Ls Ns : Finset G}
    (hreps : RightReps K z ((Ls ×ˢ Ns).image (fun p => p.1 * p.2 * z)))
    (hinj : ∀ l₁ ∈ Ls, ∀ n₁ ∈ Ns, ∀ l₂ ∈ Ls, ∀ n₂ ∈ Ns,
      l₁ * n₁ * z = l₂ * n₂ * z → l₁ = l₂ ∧ n₁ = n₂) :
    IwahoriDecomp K z Ls Ns ((Ls ×ˢ Ns).image (fun p => p.1 * p.2 * z)) where
  reps := hreps
  toRep := fun l hl n hn => Finset.mem_image.mpr ⟨(l, n), Finset.mem_product.mpr ⟨hl, hn⟩, rfl⟩
  ofRep := by
    intro g hg
    obtain ⟨p, hp, h⟩ := Finset.mem_image.mp hg
    exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, h⟩
  inj := hinj

/-- 平移算子 `[K z K]`（Iwahori 分解代表 `l n z`）。 -/
def translation (z : G) (Ls Ns : Finset G) (m : M) : M :=
  ∑ p ∈ Ls ×ˢ Ns, ρ (p.1 * p.2 * z) m

/-- Levi 平移 `[L₁ z L₁]`（右陪集代表 `l * z`，`l ∈ Ls`）。 -/
def leviTranslation (z : G) (Ls : Finset G) (m : M) : M := ∑ l ∈ Ls, ρ (l * z) m

lemma heckeOp_iwahori {K : Subgroup G} {z : G} {Ls Ns : Finset G} {c : Finset G}
    (h : IwahoriDecomp K z Ls Ns c) (m : M) :
    translation ρ z Ls Ns m = heckeOp ρ c m := by
  classical
  unfold heckeOp translation
  refine Finset.sum_nbij (fun p => p.1 * p.2 * z)
    (fun p hp => h.toRep p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨e1, e2⟩ := h.inj p₁.1 (Finset.mem_product.mp hp₁).1 p₁.2 (Finset.mem_product.mp hp₁).2
      p₂.1 (Finset.mem_product.mp hp₂).1 p₂.2 (Finset.mem_product.mp hp₂).2 heq
    exact Prod.ext e1 e2
  · intro g hg
    obtain ⟨l, hl, n, hn, rfl⟩ := h.ofRep g hg
    exact ⟨(l, n), Finset.mem_product.mpr ⟨hl, hn⟩, rfl⟩
  · intro p hp
    rfl

/-- 主恒等式：Jacquet 投影消去 `N`-部分，`[K z K]` 投到 `#Ns • [L₁ z L₁]`。 -/
lemma jacquetProj_translation {N L : Subgroup G} {z : G} {Ls Ns : Finset G}
    (hLN : ∀ l ∈ L, l ∈ Subgroup.normalizer (N : Set G)) (hL : ∀ l ∈ Ls, l ∈ L)
    (hN : ∀ n ∈ Ns, n ∈ N) (m : M) :
    jacquetProj ρ N (translation ρ z Ls Ns m)
      = (Ns.card : A) • jacquetProj ρ N (leviTranslation ρ z Ls m) := by
  have hTerm : ∀ l ∈ Ls, ∀ n ∈ Ns,
      jacquetProj ρ N (ρ (l * n * z) m) = jacquetProj ρ N (ρ (l * z) m) := by
    intro l hl n hn
    have hl' : l ∈ Subgroup.normalizer (N : Set G) := hLN l (hL l hl)
    rw [mul_assoc, rep_mul_apply ρ l (n * z), rep_mul_apply ρ n z,
      jacquetProj_equivariant ρ l hl', jacquetProj_N ρ (hN n hn),
      ← jacquetProj_equivariant ρ l hl', ← rep_mul_apply ρ l z]
  rw [translation, leviTranslation]
  simp only [map_sum, Finset.sum_product]
  have hsum : ∀ l ∈ Ls, ∑ n ∈ Ns, jacquetProj ρ N (ρ (l * n * z) m)
      = (Ns.card : A) • jacquetProj ρ N (ρ (l * z) m) := by
    intro l hl
    rw [Finset.sum_congr rfl (fun n hn => hTerm l hl n hn), Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_congr rfl hsum, ← Finset.smul_sum]

/-- 正规化：取 `sq = δ_P(z)^{1/2}`，`#Ns = [N₀ : zN₀z⁻¹] = δ_P(z)⁻¹`，则
`sq • J (sq • T_z m) = J (T^L_z m)`：Hecke 算子乘 `δ^{1/2}`、投影再乘 `δ^{1/2}` 后恰为 Levi 算子。 -/
lemma translation_normalized {N L : Subgroup G} {z : G} {Ls Ns : Finset G} {sq : A}
    (hLN : ∀ l ∈ L, l ∈ Subgroup.normalizer (N : Set G)) (hL : ∀ l ∈ Ls, l ∈ L)
    (hN : ∀ n ∈ Ns, n ∈ N) (h : sq * sq * (Ns.card : A) = 1) (m : M) :
    sq • jacquetProj ρ N (sq • translation ρ z Ls Ns m)
      = jacquetProj ρ N (leviTranslation ρ z Ls m) := by
  have h1 : jacquetProj ρ N (sq • translation ρ z Ls Ns m)
      = sq • jacquetProj ρ N (translation ρ z Ls Ns m) :=
    LinearMap.map_smul (jacquetProj ρ N) sq _
  rw [h1, smul_smul, jacquetProj_translation ρ hLN hL hN, smul_smul, h, one_smul]

/-! ### 中心平移与强正中心元的反演 -/

variable [DecidableEq G]

/-- 右乘中心元 `c` 的有限集。 -/
def mulRightFinset (c : G) (s : Finset G) : Finset G := s.image (fun g => g * c)

lemma mem_mulRightFinset {c : G} {s : Finset G} {x : G} :
    x ∈ mulRightFinset c s ↔ ∃ g ∈ s, g * c = x := Finset.mem_image

/-- 中心平移：`c ∈ Z(G)` 时 `K z c K = (K z K) c`，故 `[K z c K] = ρ(c) ∘ [K z K]`。 -/
lemma heckeOp_central {K : Subgroup G} {z c : G} (hc : c ∈ Subgroup.center G) {cz : Finset G}
    (_h : RightReps K z cz) (m : M) :
    heckeOp ρ (mulRightFinset c cz) m = ρ c (heckeOp ρ cz m) := by
  classical
  have hcomm : ∀ x : G, c * x = x * c := fun x => ((Subgroup.mem_center_iff.mp hc) x).symm
  unfold heckeOp
  rw [map_sum]
  refine Finset.sum_nbij' (M := M) (fun g => g * c⁻¹) (fun g => g * c) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    rw [mul_assoc, mul_inv_cancel, mul_one]
    exact hg₀
  · intro g hg
    exact Finset.mem_image_of_mem (fun g => g * c) hg
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro g hg
    rw [mul_assoc, mul_inv_cancel, mul_one]
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    rw [mul_assoc, mul_inv_cancel, mul_one, ← rep_mul_apply ρ c g₀, hcomm g₀]

/-- 中心平移把 `K z K` 的右陪集代表系变为 `K (z c) K` 的右陪集代表系。 -/
lemma rightReps_central {K : Subgroup G} {z c : G} (hc : c ∈ Subgroup.center G) {cz : Finset G}
    (h : RightReps K z cz) : RightReps K (z * c) (mulRightFinset c cz) where
  mem := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := h.mem g₀ hg₀
    refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
    have hcomm : ∀ x : G, c * x = x * c := fun x => ((Subgroup.mem_center_iff.mp hc) x).symm
    simp only [mul_assoc]
    rw [hcomm k₂]
  cover := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨g, hg, k, hk, h⟩ := h.cover k₁ hk₁ k₂ hk₂
    refine ⟨g * c, Finset.mem_image_of_mem (fun g => g * c) hg, k, hk, ?_⟩
    have hcomm : ∀ x : G, c * x = x * c := fun x => ((Subgroup.mem_center_iff.mp hc) x).symm
    calc k₁ * (z * c) * k₂ = k₁ * z * (c * k₂) := by simp only [mul_assoc]
      _ = k₁ * z * (k₂ * c) := by rw [hcomm k₂]
      _ = k₁ * z * k₂ * c := by simp only [mul_assoc]
      _ = g * k * c := by rw [← h]
      _ = g * c * k := by rw [mul_assoc, ← hcomm k, ← mul_assoc]
  unique := by
    intro g₁ hg₁ g₂ hg₂ k hk heq
    obtain ⟨g₁', hg₁', rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨g₂', hg₂', rfl⟩ := Finset.mem_image.mp hg₂
    have hcomm : ∀ x : G, c * x = x * c := fun x => ((Subgroup.mem_center_iff.mp hc) x).symm
    have heq' : g₁' * k * c = g₂' * c := by
      calc g₁' * k * c = g₁' * c * k := by simp only [mul_assoc]; rw [← hcomm k]
        _ = g₂' * c := heq
    have hk' : g₁' * k = g₂' := mul_right_cancel heq'
    rw [h.unique g₁' hg₁' g₂' hg₂' k hk hk']

/-- 强正中心元的反演：若 `ρ c` 可逆，则 `[K z K] = ρ(c)⁻¹ ∘ [K z c K]`。 -/
lemma heckeOp_central_inv {K : Subgroup G} {z c : G} (hc : c ∈ Subgroup.center G)
    {cz : Finset G} (h : RightReps K z cz) (hu : IsUnit (ρ c)) (m : M) :
    heckeOp ρ cz m = ((hu.unit⁻¹ : (M →ₗ[A] M)ˣ) : M →ₗ[A] M)
      (heckeOp ρ (mulRightFinset c cz) m) := by
  have h1 : ∀ x : M, ((hu.unit⁻¹ : (M →ₗ[A] M)ˣ) : M →ₗ[A] M) (ρ c x) = x := by
    intro x
    have h2 : ((hu.unit⁻¹ * hu.unit : (M →ₗ[A] M)ˣ) : M →ₗ[A] M) x = x := by
      rw [inv_mul_cancel]; rfl
    rw [Units.val_mul, Module.End.mul_apply, hu.unit_spec] at h2
    exact h2
  rw [heckeOp_central ρ hc h]
  exact (h1 _).symm

omit [DecidableEq G] in
/-- 中心元共轭平凡。 -/
lemma conj_central {c : G} (hc : c ∈ Subgroup.center G) (n : G) : c * n * c⁻¹ = n := by
  rw [← (Subgroup.mem_center_iff.mp hc) n, mul_assoc, mul_inv_cancel, mul_one]

omit [DecidableEq G] in
lemma conjSub_central {z c : G} (hc : c ∈ Subgroup.center G) (N₀ : Subgroup G) :
    conjSub (z * c) N₀ = conjSub z N₀ := by
  have hconj : ∀ n, MulAut.conj (z * c) n = MulAut.conj z n := by
    intro n
    simp only [MulAut.conj_apply]
    calc (z * c) * n * (z * c)⁻¹ = z * (c * n * c⁻¹) * z⁻¹ := by
          rw [mul_inv_rev]; simp only [mul_assoc]
      _ = z * n * z⁻¹ := by rw [conj_central hc n]
  have h : MulAut.conj (z * c) = MulAut.conj z := by
    ext n
    exact hconj n
  rw [conjSub, conjSub, h]

omit [DecidableEq G] in
/-- 模特征在中心平移下不变。 -/
lemma modularChar_central {z c : G} (hc : c ∈ Subgroup.center G) (N₀ : Subgroup G) :
    modularChar (z * c) N₀ = modularChar z N₀ := by
  unfold modularChar
  rw [conjSub_central hc]

omit [DecidableEq G] in
/-- 中心平移保持正性。 -/
lemma isPositive_central {z c : G} (hc : c ∈ Subgroup.center G) (N₀ : Subgroup G) :
    IsPositive (z * c) N₀ ↔ IsPositive z N₀ := by
  unfold IsPositive
  rw [conjSub_central hc]

end Jacquet

end Harder
