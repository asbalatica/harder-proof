import Mathlib

namespace Harder

/-! # Augmentation valuation comparison and integral leading term

This module formalises item 6 of W02 (§3.1 of the project plan): comparing the
augmentation valuations at the coordinate where the minimal valuation of the
signed-minor column is attained shows that the augmentation scalar `F` is
integral, and that `F - aug(G j₀)` has valuation at least `ν - b₀' > 0`. -/

section AugmentationValuation

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Let `K = FractionRing 𝒪`. If `z ≡ G D` to order `ν` and `aug z = F · aug D`
over `K`, and `b₀'` is the minimal `addVal` of the entries of `D` with `b₀' < ν`,
then `F` comes from an element `c ∈ 𝒪` with `addVal (c - G j₀) ≥ ν - b₀'`. -/
theorem augment_valuation_compare
    (ν b₀' : ℕ) (hbν : b₀' < ν)
    {D G z : Fin (h + 1) → 𝒪} {F : FractionRing 𝒪} (j₀ : Fin (h + 1))
    (hDj₀ : IsDiscreteValuationRing.addVal 𝒪 (D j₀) = (b₀' : ℕ∞))
    (_hDmin : ∀ j, (b₀' : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪 (D j))
    (hcongr : ∀ j, (ν : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪 (z j - G j * D j))
    (haug : ∀ j, algebraMap 𝒪 (FractionRing 𝒪) (z j) =
      F * algebraMap 𝒪 (FractionRing 𝒪) (D j)) :
    ∃ c : 𝒪, F = algebraMap 𝒪 (FractionRing 𝒪) c ∧
      ((ν - b₀' : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪 (c - G j₀) := by
  let φ : 𝒪 →+* FractionRing 𝒪 := algebraMap 𝒪 (FractionRing 𝒪)
  let w : 𝒪 := z j₀ - G j₀ * D j₀
  have hwF : φ w = (F - φ (G j₀)) * φ (D j₀) := by
    dsimp only [w, φ]
    rw [map_sub, map_mul, haug j₀]
    ring_nf
  obtain ⟨a, b, hbmem, hdiv⟩ := IsFractionRing.div_surjective 𝒪 (F - φ (G j₀))
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hbmem
  have hinj : Function.Injective φ := IsFractionRing.injective 𝒪 (FractionRing 𝒪)
  have hφb0 : φ b ≠ 0 := by simpa [φ] using (hinj.ne hb0)
  have hbw : φ (b * w) = φ (a * D j₀) := by
    calc
      φ (b * w) = φ b * φ w := by simp
      _ = φ b * ((φ a / φ b) * φ (D j₀)) := by rw [hdiv, hwF]
      _ = φ a * φ (D j₀) := by rw [← mul_assoc, mul_div_cancel₀ _ hφb0]
      _ = φ (a * D j₀) := by simp
  have hbweq : b * w = a * D j₀ := hinj hbw
  have hval : IsDiscreteValuationRing.addVal 𝒪 b + IsDiscreteValuationRing.addVal 𝒪 w =
      IsDiscreteValuationRing.addVal 𝒪 a + (b₀' : ℕ∞) := by
    calc
      IsDiscreteValuationRing.addVal 𝒪 b + IsDiscreteValuationRing.addVal 𝒪 w =
          IsDiscreteValuationRing.addVal 𝒪 (b * w) :=
        (IsDiscreteValuationRing.addVal_mul).symm
      _ = IsDiscreteValuationRing.addVal 𝒪 (a * D j₀) := by rw [hbweq]
      _ = IsDiscreteValuationRing.addVal 𝒪 a + IsDiscreteValuationRing.addVal 𝒪 (D j₀) :=
        IsDiscreteValuationRing.addVal_mul
      _ = IsDiscreteValuationRing.addVal 𝒪 a + (b₀' : ℕ∞) := by rw [hDj₀]
  by_cases ha0 : a = 0
  · refine ⟨G j₀, ?_, ?_⟩
    · change F = φ (G j₀)
      have hF : F - φ (G j₀) = 0 := by
        rw [← hdiv, ha0, map_zero, zero_div]
      exact sub_eq_zero.mp hF
    · simp
  have ha_top : IsDiscreteValuationRing.addVal 𝒪 a ≠ ⊤ := by
    intro h
    exact ha0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
  have hb_top : IsDiscreteValuationRing.addVal 𝒪 b ≠ ⊤ := by
    intro h
    exact hb0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
  obtain ⟨A, hA⟩ := ENat.ne_top_iff_exists.mp ha_top
  obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp hb_top
  have hw_top : IsDiscreteValuationRing.addVal 𝒪 w ≠ ⊤ := by
    intro hwtop
    rw [← hB, hwtop, ← hA] at hval
    have htop : (⊤ : ℕ∞) = ((A + b₀' : ℕ) : ℕ∞) := by simpa using hval
    exact ENat.top_ne_natCast (A + b₀') htop
  obtain ⟨W, hW⟩ := ENat.ne_top_iff_exists.mp hw_top
  have hnat : B + W = A + b₀' := by
    have h' : ((B + W : ℕ) : ℕ∞) = ((A + b₀' : ℕ) : ℕ∞) := by
      simpa [← hA, ← hB, ← hW] using hval
    exact ENat.natCast_inj.mp h'
  have hWν : ν ≤ W := by
    have h' : (ν : ℕ∞) ≤ (W : ℕ∞) := by simpa [w, ← hW] using hcongr j₀
    exact ENat.natCast_le_natCast.mp h'
  have hBA : B + (ν - b₀') ≤ A := by omega
  have hbadvd : b ∣ a := (IsDiscreteValuationRing.addVal_le_iff_dvd).mp (by
    rw [← hA, ← hB]
    exact ENat.natCast_le_natCast.mpr (by omega))
  obtain ⟨c, hc⟩ := hbadvd
  have hc_top : IsDiscreteValuationRing.addVal 𝒪 c ≠ ⊤ := by
    intro hctop
    apply ha_top
    rw [hc, IsDiscreteValuationRing.addVal_mul, hctop]
    simp
  obtain ⟨C, hC⟩ := ENat.ne_top_iff_exists.mp hc_top
  have hBC : B + C = A := by
    have h' : ((B + C : ℕ) : ℕ∞) = (A : ℕ∞) := by
      have hmul := IsDiscreteValuationRing.addVal_mul (a := b) (b := c)
      rw [← hc, ← hA, ← hB, ← hC] at hmul
      simpa using hmul.symm
    exact ENat.natCast_inj.mp h'
  have hCge : ν - b₀' ≤ C := by omega
  refine ⟨G j₀ + c, ?_, ?_⟩
  · have hdiff : F - φ (G j₀) = φ c := by
      rw [← hdiv, hc, map_mul]
      exact mul_div_cancel_left₀ (φ c) hφb0
    change F = φ (G j₀ + c)
    rw [map_add]
    calc
      F = (F - φ (G j₀)) + φ (G j₀) := by ring
      _ = φ c + φ (G j₀) := by rw [hdiff]
      _ = φ (G j₀) + φ c := by ring
  · have hsub : G j₀ + c - G j₀ = c := by ring
    rw [hsub, ← hC]
    exact ENat.natCast_le_natCast.mpr hCge

end AugmentationValuation

end Harder
