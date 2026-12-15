/- Reading edition
Bounds the height of paired coordinates, controls affine height under subtraction from one
and inversion, and relates adic absolute values to prime ideal membership.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.H.HeightAndAdicTransferProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G.MainResults4

open CyclicIsogenyBounds CyclicIsogenyBounds.G NumberField IsDedekindDomain IntermediateField

theorem joint_height_le_sum : G.JointHeightBound := by
  intro F _ _ y q
  have hy : affineHeightCoordinates y ≠ 0 := fun h => by have := congrFun h 0; simp [affineHeightCoordinates] at this
  have hq : affineHeightCoordinates q ≠ 0 := fun h => by have := congrFun h 0; simp [affineHeightCoordinates] at this
  let f : Fin 11 → Fin 6 × Fin 6 :=
    ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(0,3),(0,4),(0,5)]
  have hWitness : Core.jointHeightCoordinates y q = (fun a : Fin 6 × Fin 6 => affineHeightCoordinates y a.1 * affineHeightCoordinates q a.2) ∘ f := by
    funext i; fin_cases i <;> simp [Core.jointHeightCoordinates, affineHeightCoordinates, f]
  rw [hWitness, ← Height.logHeight_fun_mul_eq hy hq]
  exact Height.logHeight_comp_le f _

theorem affine_height_eq_zero_of_not_integral {F : Type} [Field F] [CharZero F] {x : F} (hx : ¬ IsIntegral ℚ x) : affineHeight2 x = 0 := by
  simp [affineHeight2, absLogHeight₁, absMulHeight₁, hx]

theorem affine_height_one_sub_and_inv : G.AffineHeightOneSubAndInv := by
  intro F _ _ x
  by_cases hx : IsIntegral ℚ x
  · haveI : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    haveI : NumberField ℚ⟮x⟯ := {}
    have hg : algebraMap ℚ⟮x⟯ F (AdjoinSimple.gen ℚ x) = x := AdjoinSimple.algebraMap_gen ℚ x
    have a1 := affine_height_embedding_invariance ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)
    have a2 := affine_height_embedding_invariance ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (1 - AdjoinSimple.gen ℚ x)
    have a3 := affine_height_embedding_invariance ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)⁻¹
    rw [map_sub, map_one, hg] at a2
    rw [map_inv₀, hg] at a3
    rw [hg] at a1
    have hNormX := affine_height_normalization ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)
    have hNormOneSubX := affine_height_normalization ℚ⟮x⟯ (1 - AdjoinSimple.gen ℚ x)
    have hNormInvX := affine_height_normalization ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)⁻¹
    have c := Height.logHeight₁_sub_le (1 : ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
    rw [Height.logHeight₁_one, totalWeight_eq_finrank, hNormX, hNormOneSubX] at c
    rw [Height.logHeight₁_inv, hNormX] at hNormInvX
    have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮x⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
    constructor
    · rw [a1, a2]
      have : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * affineHeight2 (1 - AdjoinSimple.gen ℚ x) ≤
          (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * (affineHeight2 (AdjoinSimple.gen ℚ x) + Real.log 2) := by linarith
      exact le_of_mul_le_mul_left this hd
    · rw [a1, a3]
      exact (mul_left_cancel₀ hd.ne' hNormInvX).symm
  · have h1 : ¬ IsIntegral ℚ (1 - x) := fun h => hx (by
      have := (isIntegral_one (R := ℚ) (B := F)).sub h
      simpa using this)
    have h2 : ¬ IsIntegral ℚ x⁻¹ := fun h => hx (by simpa using h.inv)
    rw [affine_height_eq_zero_of_not_integral hx, affine_height_eq_zero_of_not_integral h1, affine_height_eq_zero_of_not_integral h2]
    exact ⟨by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith, rfl⟩

theorem adic_finite_place_injection : G.AdicFinitePlaceInjection := by
  intro F _ _
  exact ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.1 h,
    fun w x => by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩

section Ab
variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem adic_abs_eq_one_iff_valuation_eq_one (x : F) : Core.adicAbs2 w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.adicAbs2, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (w.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne'

theorem adic_abs_le_one_iff_valuation_le_one (x : F) : Core.adicAbs2 w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.adicAbs2, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem adic_abs_le_inv_norm_of_lt_one (x : F) (h : Core.adicAbs2 w x < 1) : Core.adicAbs2 w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    unfold Core.adicAbs2
    rw [map_zero]; positivity
  have hWitness : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have he : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [Core.adicAbs2, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ hWitness] at h ⊢
  push_cast at h ⊢
  have hn := (zpow_lt_one_iff_right₀ he).1 h
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ he.le (by omega)

theorem int_adic_abs_and_ideal_membership (m : ℤ) : Core.adicAbs2 w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.adicAbs2 w (m : F) < 1) := by
  refine ⟨NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w m, ?_⟩
  have := w.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (m : 𝓞 F)
  rw [map_intCast] at this
  exact this.symm

theorem int_mem_prime_ideal_iff_dvd (p : ℕ) (hp : p.Prime) (hPMem9 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) :
    (m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hnd
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hnd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : 𝓞 F) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hPMem9) (w.asIdeal.mul_mem_left _ hm)
    rw [hab] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ hPMem9

theorem prime_le_abs_norm_of_mem (p : ℕ) (hp : p.Prime) (hPMem9 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 F) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    simpa using this
  have h2 := (int_mem_prime_ideal_iff_dvd w p hp hPMem9 _).1 h1
  have h3 : p ∣ Ideal.absNorm w.asIdeal := by exact_mod_cast h2
  have h4 : 0 < Ideal.absNorm w.asIdeal := lt_trans one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  exact_mod_cast Nat.le_of_dvd h4 h3

theorem exists_compatible_valuation_subring : ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.adicAbs2 w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.adicAbs2 w x = 1) := by
  refine ⟨(w.valuation F).valuationSubring, fun x => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (w.valuation F)
  exact ⟨by rw [adic_abs_le_one_iff_valuation_le_one]; exact (he.le_one_iff_le_one).symm, by rw [adic_abs_eq_one_iff_valuation_eq_one]; exact (he.eq_one_iff_eq_one).symm⟩

end Ab

theorem adic_absolute_value_properties2 : G.AdicAbsoluteValueProperties := by
  intro F _ _ w
  exact ⟨adic_abs_eq_one_iff_valuation_eq_one w, adic_abs_le_one_iff_valuation_le_one w, adic_abs_le_inv_norm_of_lt_one w, int_adic_abs_and_ideal_membership w, fun p hp hPMem9 => ⟨prime_le_abs_norm_of_mem w p hp hPMem9, int_mem_prime_ideal_iff_dvd w p hp hPMem9⟩, exists_compatible_valuation_subring w⟩



end CyclicIsogenyBounds.G.MainResults4

namespace CyclicIsogenyBounds.G

theorem joint_height_bound : JointHeightBound := MainResults4.joint_height_le_sum

theorem affine_height_one_sub_and_inv2 : AffineHeightOneSubAndInv := MainResults4.affine_height_one_sub_and_inv

theorem adic_finite_place_injection2 : AdicFinitePlaceInjection := MainResults4.adic_finite_place_injection

theorem adic_absolute_value_properties : AdicAbsoluteValueProperties := MainResults4.adic_absolute_value_properties2

end CyclicIsogenyBounds.G
