import Harder.Hecke.Local.Jacquet

/-!
# Z07 · 紧群不变量、正合性与有序特征标在滤过中的出现

* `repInvariants σ`：有限群 `D` 在 `A`-模 `M` 上的不变向量；Reynolds 算子 `reynolds σ c`
  在 `c * #D = 1` 时为到不变量的投影，并与等变线性映射交换，从而不变量函子正合
  （`map_repInvariants`）。
* `CharFiltration`：`D`-稳定滤过 `W 0 = ⊥ ≤ … ≤ W r = ⊤`，其商由有序特征标序列 `χ` 给出；
  任何 `D`-等变满射到特征标模 `ψ` 都迫使 `ψ` 等于序列中在 `ker f` 之后首次出现的特征标
  （`character_occurs`），特别地 `ψ` 属于该序列（`character_occurs_range`）。
* Iwasawa 分解下诱导表示的紧不变量恰为球面向量的张成（`repInvariants_induced`），
  Hecke 算子保持不变向量（`heckeOp_invariant`）。
-/

open scoped BigOperators

namespace Harder

section Invariants

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {D : Type*} [Group D]
  (σ : D →* (M →ₗ[A] M))

/-- `D`-不变向量。 -/
def repInvariants : Submodule A M := ⨅ d : D, LinearMap.ker (σ d - LinearMap.id)

lemma mem_repInvariants {m : M} : m ∈ repInvariants σ ↔ ∀ d : D, σ d m = m := by
  simp [repInvariants, LinearMap.mem_ker, sub_eq_zero]

variable [Fintype D]

/-- Reynolds（平均）算子 `c • ∑ d, σ d`；当 `c * #D = 1` 时为到不变量的投影。 -/
def reynolds (c : A) : M →ₗ[A] M := c • ∑ d : D, σ d

lemma reynolds_apply (c : A) (m : M) : reynolds σ c m = c • ∑ d : D, σ d m := by
  simp [reynolds, LinearMap.sum_apply]

lemma reynolds_invariant (c : A) (m : M) : reynolds σ c m ∈ repInvariants σ := by
  rw [mem_repInvariants, reynolds_apply]
  intro d₀
  rw [LinearMap.map_smul, map_sum, Finset.smul_sum]
  have hsingle : ∀ x : D, σ d₀ (σ x m) = σ (d₀ * x) m := by
    intro x
    rw [MonoidHom.map_mul]
    rfl
  simp only [hsingle, ← Finset.smul_sum]
  have hEq : ∑ d : D, σ (d₀ * d) m = ∑ d : D, σ d m :=
    Fintype.sum_equiv (Equiv.mulLeft d₀) (fun d => σ (d₀ * d) m) (fun d => σ d m)
      (fun x => by simp only [Equiv.coe_mulLeft])
  rw [hEq]

lemma reynolds_id {c : A} (hc : c * (Fintype.card D : A) = 1) {m : M} (hm : m ∈ repInvariants σ) :
    reynolds σ c m = m := by
  rw [reynolds_apply, Finset.sum_congr rfl (fun d _ => (mem_repInvariants σ).mp hm d),
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul A, smul_smul, hc,
    one_smul]

lemma reynolds_equivariant {M' : Type*} [AddCommGroup M'] [Module A M'] {σ' : D →* (M' →ₗ[A] M')}
    {f : M →ₗ[A] M'} (heq : ∀ d m, f (σ d m) = σ' d (f m)) (c : A) (m : M) :
    f (reynolds σ c m) = reynolds σ' c (f m) := by
  simp only [reynolds_apply, LinearMap.map_smul, map_sum, Finset.smul_sum, heq]

/-- 不变量函子正合：`#D` 可逆（`c = #D⁻¹`）时，满的 `D`-等变线性映射诱导不变量之间的满射。 -/
lemma map_repInvariants {M' : Type*} [AddCommGroup M'] [Module A M'] {σ' : D →* (M' →ₗ[A] M')}
    {f : M →ₗ[A] M'} (heq : ∀ d m, f (σ d m) = σ' d (f m)) {c : A}
    (hc : c * (Fintype.card D : A) = 1) (hf : Function.Surjective f) :
    Submodule.map f (repInvariants σ) = repInvariants σ' := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro m hm
    rw [Submodule.mem_comap, mem_repInvariants]
    intro d
    rw [← heq d m, (mem_repInvariants σ).mp hm d]
  · intro m' hm'
    obtain ⟨m, rfl⟩ := hf m'
    have hinv : reynolds σ c m ∈ repInvariants σ := reynolds_invariant σ c m
    have h1 : f m = f (reynolds σ c m) := by
      rw [reynolds_equivariant σ heq c m, reynolds_id σ' hc hm']
    rw [h1]
    exact Submodule.mem_map_of_mem hinv

/-! ### 有序特征标滤过 -/

section Char

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (τ : D →* (V →ₗ[F] V))

/-- 以有序特征标序列 `χ : Fin r → (D → F)` 为商的 `D`-稳定滤过。 -/
structure CharFiltration (r : ℕ) (χ : Fin r → (D → F)) (W : Fin (r + 1) → Submodule F V) : Prop
    where
  bot : W 0 = ⊥
  top : W (Fin.last r) = ⊤
  mono : ∀ i : Fin r, W (Fin.castSucc i) ≤ W (Fin.succ i)
  stable : ∀ i : Fin (r + 1), ∀ d : D, ∀ m ∈ W i, τ d m ∈ W i
  quotient : ∀ i : Fin r, ∀ d : D, ∀ m ∈ W (Fin.succ i), τ d m - χ i d • m ∈ W (Fin.castSucc i)

omit [Fintype D] in
/-- 有序出现：`D`-等变满射 `f : V → ψ`（`ψ` 为特征标模）迫使 `ψ` 等于序列中
`W i ≤ ker f` 之后首次出现的特征标。 -/
lemma character_occurs {r : ℕ} {χ : Fin r → (D → F)} {W : Fin (r + 1) → Submodule F V}
    (hF : CharFiltration τ r χ W) {ψ : D → F} {f : V →ₗ[F] F}
    (heq : ∀ d m, f (τ d m) = ψ d • f m) (hf : Function.Surjective f) :
    ∃ i : Fin r, W (Fin.castSucc i) ≤ LinearMap.ker f ∧ ψ = χ i := by
  classical
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    obtain ⟨x, hx⟩ := hf (1 : F)
    rw [LinearMap.ker_eq_top.mp h] at hx
    simp at hx
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin (r + 1)),
      S = Finset.univ.filter (fun i => W i ≤ LinearMap.ker f) := ⟨_, rfl⟩
  have h0 : (0 : Fin (r + 1)) ∈ S := by
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF.bot]
    exact bot_le
  have hne : S.Nonempty := ⟨0, h0⟩
  obtain ⟨k, hkS, hkmax⟩ : ∃ k ∈ S, ∀ j ∈ S, j ≤ k :=
    ⟨S.max' hne, Finset.max'_mem S hne, fun j hj => Finset.le_max' S j hj⟩
  rw [hS] at hkS
  have hkle : W k ≤ LinearMap.ker f := (Finset.mem_filter.mp hkS).2
  have hklt : k ≠ Fin.last r := by
    intro h
    apply hker
    rw [h, hF.top] at hkle
    exact le_antisymm le_top hkle
  obtain ⟨i, hi⟩ := (Fin.exists_castSucc_eq).mpr hklt
  refine ⟨i, ?_, ?_⟩
  · rw [hi]
    exact hkle
  · funext d
    by_contra hne'
    have hu : ψ d - χ i d ≠ 0 := sub_ne_zero.mpr hne'
    have hV : W (Fin.succ i) ≤ LinearMap.ker f := by
      intro m hm
      have h1 : τ d m - χ i d • m ∈ W (Fin.castSucc i) := hF.quotient i d m hm
      have h2 : f (τ d m - χ i d • m) = 0 := by
        refine LinearMap.mem_ker.mp (hkle ?_)
        rw [← hi]
        exact h1
      rw [map_sub, heq d m, map_smul, smul_eq_mul] at h2
      have h3 : (ψ d - χ i d) * f m = 0 := by
        rw [sub_mul]
        exact h2
      exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp h3).resolve_left hu)
    have hmem : Fin.succ i ∈ S := by
      rw [hS]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩
    have hle : Fin.succ i ≤ k := hkmax _ hmem
    rw [← hi] at hle
    exact not_le_of_gt Fin.castSucc_lt_succ hle

omit [Fintype D] in
/-- 推论：`ψ` 必为滤过商的有序特征标序列之一。 -/
lemma character_occurs_range {r : ℕ} {χ : Fin r → (D → F)} {W : Fin (r + 1) → Submodule F V}
    (hF : CharFiltration τ r χ W) {ψ : D → F} {f : V →ₗ[F] F}
    (heq : ∀ d m, f (τ d m) = ψ d • f m) (hf : Function.Surjective f) :
    ψ ∈ Set.range χ := by
  obtain ⟨i, _, h⟩ := character_occurs τ hF heq hf
  exact ⟨i, h.symm⟩

end Char

end Invariants

section HeckeInv

variable {A G M : Type*} [CommRing A] [Group G] [AddCommGroup M] [Module A M] [DecidableEq G]

/-- 左乘 `k` 的有限集。 -/
def mulLeftFinset (k : G) (s : Finset G) : Finset G := s.image (fun g => k * g)

lemma mem_mulLeftFinset {k : G} {s : Finset G} {x : G} :
    x ∈ mulLeftFinset k s ↔ ∃ g ∈ s, k * g = x := Finset.mem_image

/-- 左乘 `k ∈ K` 保持右陪集代表系。 -/
lemma rightReps_leftMul {K : Subgroup G} {z : G} {c : Finset G} (h : RightReps K z c) {k : G}
    (hk : k ∈ K) : RightReps K z (mulLeftFinset k c) where
  mem := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := (mem_mulLeftFinset).mp hg
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := h.mem g₀ hg₀
    exact ⟨k * k₁, K.mul_mem hk hk₁, k₂, hk₂, by simp only [mul_assoc]⟩
  cover := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨g, hg, k₀, hk₀, heq⟩ :=
      h.cover (k⁻¹ * k₁) (K.mul_mem (K.inv_mem hk) hk₁) k₂ hk₂
    refine ⟨k * g, (mem_mulLeftFinset).mpr ⟨g, hg, rfl⟩, k₀, hk₀, ?_⟩
    calc k₁ * z * k₂ = k * k⁻¹ * k₁ * z * k₂ := by rw [mul_inv_cancel, one_mul]
      _ = k * (k⁻¹ * k₁ * z * k₂) := by simp only [mul_assoc]
      _ = k * (g * k₀) := by rw [heq]
      _ = k * g * k₀ := (mul_assoc _ _ _).symm
  unique := by
    intro g₁ hg₁ g₂ hg₂ k' hk' heq
    obtain ⟨g₁', hg₁', h₁⟩ := (mem_mulLeftFinset).mp hg₁
    obtain ⟨g₂', hg₂', h₂⟩ := (mem_mulLeftFinset).mp hg₂
    rw [← h₁, ← h₂] at heq
    rw [mul_assoc] at heq
    rw [← h₁, ← h₂, h.unique g₁' hg₁' g₂' hg₂' k' hk' (mul_left_cancel heq)]

/-- Hecke 算子保持 `K`-不变向量。 -/
lemma heckeOp_invariant {ρ : G →* (M →ₗ[A] M)} {K : Subgroup G} {z : G} {c : Finset G}
    (h : RightReps K z c) {m : M} (hm : ∀ k ∈ K, ρ k m = m) {k : G} (hk : k ∈ K) :
    ρ k (heckeOp ρ c m) = heckeOp ρ c m := by
  classical
  have h1 : heckeOp ρ c m = heckeOp ρ (mulLeftFinset k c) m :=
    heckeOp_rightReps ρ h (rightReps_leftMul h hk) m hm
  unfold heckeOp at h1 ⊢
  conv_rhs => rw [h1]
  rw [map_sum]
  calc ∑ g ∈ c, ρ k (ρ g m) = ∑ g ∈ c, ρ (k * g) m := by
        refine Finset.sum_congr rfl (fun g hg => ?_)
        calc ρ k (ρ g m) = (ρ k * ρ g) m := rfl
          _ = ρ (k * g) m := by rw [MonoidHom.map_mul]
    _ = ∑ g ∈ mulLeftFinset k c, ρ g m := by
        refine Finset.sum_nbij (M := M) (fun g => k * g)
          (fun g hg => (mem_mulLeftFinset).mpr ⟨g, hg, rfl⟩) ?_ ?_ ?_
        · intro g₁ hg₁ g₂ hg₂ heq
          exact mul_left_cancel heq
        · intro g hg
          obtain ⟨g', hg', rfl⟩ := (mem_mulLeftFinset).mp hg
          exact ⟨g', hg', rfl⟩
        · intro g hg
          rfl

/-! ### 诱导表示的紧不变量 -/

variable {P K : Subgroup G} {χ : ↥P → A} {hχ : ∀ p q : ↥P, χ (p * q) = χ p * χ q}

omit [DecidableEq G] in
/-- Iwasawa 分解 `G = P K`、`χ` 在 `K` 上平凡时，诱导表示的 `K`-不变向量是球面向量的数量倍。 -/
lemma invariants_induced (hKP : K ≤ P)
    (hK : ∀ k : ↥K, (χ ⟨k.1, hKP k.2⟩ : A) = 1)
    (hiw : ∀ g : G, ∃ p : ↥P, ∃ k ∈ K, g = p.1 * k)
    (f : inducedSubmodule P χ hχ) (hinv : ∀ k ∈ K, inducedRep P χ hχ k f = f) :
    ∃ a : A, (f : G → A) = a • sphericalVector P χ := by
  refine ⟨(f : G → A) 1, funext (fun g => ?_)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  obtain ⟨p, k, hk, rfl⟩ := hiw g
  have h1 : (f : G → A) (p.1 * k) = χ p * (f : G → A) k := mem_inducedSubmodule_iff.mp f.2 p k
  have h2 : (f : G → A) k = (f : G → A) 1 := by
    have h3 := congrFun
      (congrArg (fun u : inducedSubmodule P χ hχ => (u : G → A)) (hinv k hk)) 1
    rw [inducedRep_apply, one_mul] at h3
    exact h3
  have hsph : sphericalVector P χ (p.1 * k) = χ p := by
    calc sphericalVector P χ (p.1 * k)
        = χ (⟨p.1 * k, P.mul_mem p.2 (hKP hk)⟩ : ↥P) := by
          simp only [sphericalVector, dite_eq_left (P.mul_mem p.2 (hKP hk))]
      _ = χ p * χ ⟨k, hKP hk⟩ := hχ p ⟨k, hKP hk⟩
      _ = χ p := by rw [hK ⟨k, hk⟩, mul_one]
  calc (f : G → A) (p.1 * k) = χ p * (f : G → A) k := h1
    _ = χ p * (f : G → A) 1 := by rw [h2]
    _ = (f : G → A) 1 * χ p := mul_comm _ _
    _ = (f : G → A) 1 * sphericalVector P χ (p.1 * k) := by rw [hsph]

omit [DecidableEq G] in
/-- Iwasawa 分解下诱导表示的 `K`-不变量恰为球面向量的张成。 -/
lemma repInvariants_induced (hKP : K ≤ P)
    (hK : ∀ k : ↥K, (χ ⟨k.1, hKP k.2⟩ : A) = 1)
    (hiw : ∀ g : G, ∃ p : ↥P, ∃ k ∈ K, g = p.1 * k) :
    repInvariants ((inducedRep P χ hχ).comp K.subtype)
      = Submodule.span A {⟨sphericalVector P χ, sphericalVector_mem hχ⟩} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨a, ha⟩ := invariants_induced hKP hK hiw f
      (fun k hk => (mem_repInvariants _).mp hf ⟨k, hk⟩)
    have hfa : f = a • ⟨sphericalVector P χ, sphericalVector_mem hχ⟩ := Subtype.ext ha
    rw [hfa]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · refine Submodule.span_le.2 ?_
    rintro u ⟨rfl⟩
    exact (mem_repInvariants _).mpr (fun k => sphericalVector_invariant hχ hKP hK k.1 k.2)

end HeckeInv

end Harder
