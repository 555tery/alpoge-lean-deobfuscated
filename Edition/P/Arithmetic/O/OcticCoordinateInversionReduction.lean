/- Reading edition
Shows how permuting and rescaling four coordinates preserves valuation bounds and
transfers quadratic representations of signed eighth powers back to the original
coordinates.
-/

import P.Arithmetic.D.DiagonalOcticFinitenessReductions
import P.Arithmetic.O.OcticValueContextsAndReductions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

namespace OcticCoordinateSwap
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem coeff_sup_eq_of_zero_outside (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w (ι (P.coeff n))) = S.sup (fun n => w (ι (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w (ι (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem gauss_parameter_eq_one {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem gauss_subset_inv (t : F) : gaussValuations K t ⊆ gaussValuations K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := gauss_parameter_eq_one hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  letI := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_sup_eq_of_zero_outside w _ _ hr, coeff_sup_eq_of_zero_outside w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w (ι (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem centered_valuations_inv (t : F) : gaussValuations K t⁻¹ = gaussValuations K t :=
  Set.Subset.antisymm (by simpa using gauss_subset_inv (K := K) t⁻¹) (gauss_subset_inv t)

theorem valuation_div_pow_eq {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, gauss_parameter_eq_one hw, one_pow, div_one]

theorem translateWitt {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [centered_valuations_inv]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, valuation_div_pow_eq hw] at this
  · rw [e, valuation_div_pow_eq hw]
    exact H w hw c hc

theorem strict_bound_inv_div_pow_iff {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : StrictLe K t⁻¹ g' r ↔ StrictLe K t g r :=
  exists_congr fun r' => and_congr_right fun _ => translateWitt n e r'

theorem bound_neg_iff {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def swapHalves : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem swap_pairs_zero : swapHalves 0 = 2 := rfl
theorem swap_halves_one : swapHalves 1 = 3 := rfl
theorem swap_pairs_two : swapHalves 2 = 0 := rfl
theorem swap_pairs_three : swapHalves 3 = 1 := rfl
theorem swap_halves_ne_of_ne : ∀ i j : Fin 4, i ≠ j → swapHalves i ≠ swapHalves j := by decide

def normalizedSwapHalves (a : Fin 4 → F) : Fin 4 → F := fun k => a (swapHalves k) / a 1

theorem deriv_minor_div_common (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    derivativeBracket D (fun k => b k / s) i j = derivativeBracket D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [derivativeBracket, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem swapped_coordinate_one_eq_inv (hs : BaseHypotheses D a la) : normalizedSwapHalves a 1 = (a 1)⁻¹ := by
  simp only [normalizedSwapHalves, swap_halves_one, hs.one, one_div]

theorem swapped_coordinate_eq_div_pow_one (i : Fin 4) : normalizedSwapHalves a i = a (swapHalves i) / a 1 ^ 1 := by rw [pow_one]; rfl

theorem normalized_minor_swap_neg (hs : BaseHypotheses D a la) (i j : Fin 4) :
    normalizedDigitCombo D (normalizedSwapHalves a) (-la) i j = -normalizedDigitCombo D a la (swapHalves i) (swapHalves j) / a 1 ^ 2 := by
  simp only [normalizedDigitCombo]
  rw [show normalizedSwapHalves a = (fun k => a (swapHalves k) / a 1) from rfl, deriv_minor_div_common D _ (hs.presentedSubmodule.ne 1)]
  show derivativeBracket D a (swapHalves j) (swapHalves i) / a 1 ^ 2 / ι (-la) = -(derivativeBracket D a (swapHalves j)
      (swapHalves i) / ι la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

theorem finite_place_swap_neg (hs : BaseHypotheses D a la) : BaseHypotheses D (normalizedSwapHalves a) (-la) := by
  have a1 := hs.presentedSubmodule.ne 1
  have hProduct4 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.presentedSubmodule.eq
  have hAuxBound : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.is_curve_function_field_of_good_reduction, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [normalizedSwapHalves, swap_pairs_zero, swap_halves_one, swap_pairs_two, swap_pairs_three, hs.one, hAuxBound]
    linear_combination (-(a 1 ^ 8)⁻¹) * hProduct4
  · intro i
    exact div_ne_zero (hs.presentedSubmodule.ne _) a1
  · intro h
    simp only [normalizedSwapHalves, swap_pairs_zero, swap_halves_one, hs.one, hAuxBound] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.presentedSubmodule.off.1 (by linear_combination hProduct4 + h')
  · intro h
    simp only [normalizedSwapHalves, swap_pairs_zero, swap_pairs_two, hAuxBound] at h
    exact hs.presentedSubmodule.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [normalizedSwapHalves, swap_pairs_zero, swap_pairs_three, hAuxBound, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.presentedSubmodule.off.2.2
    rw [hs.one]
    linear_combination hProduct4 + h'
  · intro i j hij
    rw [show normalizedSwapHalves a = (fun k => a (swapHalves k) / a 1) from rfl, deriv_minor_div_common D _ a1]
    exact div_ne_zero (hs.presentedSubmodule.exists_nondegenerate_index _ _ (swap_halves_ne_of_ne i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (normalizedSwapHalves a k) = u (a (swapHalves k)) * (u (a 1))⁻¹ := fun k => by
      rw [show normalizedSwapHalves a k = a (swapHalves k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.badPrimes u hu (swapHalves i) (swapHalves j) (swap_halves_ne_of_ne i j hij)
    unfold ValuationComplexes.n746359 at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (swapHalves k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (swapHalves k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (swapHalves k)) ≤ max (u (a (swapHalves i))) (u (a (swapHalves j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (swapHalves k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [normalizedSwapHalves, swap_pairs_three]
    exact div_self a1
  · intro i j
    rw [swapped_coordinate_one_eq_inv hs]
    refine ⟨(translateWitt 1 (swapped_coordinate_eq_div_pow_one i) 1).2 (hs.le (swapHalves i) (swapHalves j)).1, ?_⟩
    rw [translateWitt 2 (normalized_minor_swap_neg hs i j) 1, bound_neg_iff]
    exact (hs.le _ _).2
  · rw [swapped_coordinate_one_eq_inv hs, strict_bound_inv_div_pow_iff 2 (g := normalizedDigitCombo D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [normalized_minor_swap_neg hs]
      simp only [normalizedSwapHalves, swap_pairs_zero, swap_pairs_two, normalizedDigitCombo, derivativeBracket]
      ring

theorem coordinate_one_transcendental (hs : BaseHypotheses D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.is_curve_function_field_of_good_reduction.2 _ h
  apply hs.presentedSubmodule.exists_nondegenerate_index 1 3 (by decide)
  simp [derivativeBracket, hs.one, ← hc]

theorem locally_realizable_of_scale_parameters (hSp : TranscendentalCoordinateSpec) (hIndepW :
    LocalApproximationFromComplex) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : ComplexExists D) (hs : BaseHypotheses D a la) :
    FullHypotheses D a la :=
  ⟨hs, hSp K F D a la h2 hs.is_curve_function_field_of_good_reduction (coordinate_one_transcendental hs), hIndepW K F D a la h2 hwi hs⟩

theorem swap_second_gap_eq_first_div (hs : BaseHypotheses D a la) : secondMinusOne (normalizedSwapHalves a) =
    diffZeroOne a / a 1 ^ 1 := by
  have a1 := hs.presentedSubmodule.ne 1
  simp only [secondMinusOne, diffZeroOne, normalizedSwapHalves, swap_pairs_two]
  field_simp <;> ring

theorem swap_first_gap_eq_second_div (hs : BaseHypotheses D a la) : diffZeroOne (normalizedSwapHalves a) =
    secondMinusOne a / a 1 ^ 1 := by
  simp only [secondMinusOne, diffZeroOne, normalizedSwapHalves, swap_pairs_zero, swap_halves_one, hs.one]
  ring

theorem admissible_specialization_swap_iff (hs : BaseHypotheses D a la) : SmallDeviations K (normalizedSwapHalves a) ↔
    SmallDeviations K a := by
  unfold SmallDeviations
  rw [swapped_coordinate_one_eq_inv hs, translateWitt 1 (swap_second_gap_eq_first_div hs),
      translateWitt 1 (swap_first_gap_eq_second_div hs)]
  exact and_comm

theorem strict_gap_bounds_swap_iff (hs : BaseHypotheses D a la) : SignedSumProduct K (normalizedSwapHalves a) ↔ SignedSumProduct K a := by
  unfold SignedSumProduct
  rw [swapped_coordinate_one_eq_inv hs, strict_bound_inv_div_pow_iff 1 (swap_second_gap_eq_first_div hs),
      strict_bound_inv_div_pow_iff 1 (swap_first_gap_eq_second_div hs)]
  exact and_comm

theorem common_gap_approx_swap_iff (hs : BaseHypotheses D a la) (v : K) : LinearApprox K (normalizedSwapHalves a) v ↔
    LinearApprox K a v := by
  have a1 := hs.presentedSubmodule.ne 1
  have e1 : secondMinusOne (normalizedSwapHalves a) - ι v * (1 + (a 1)⁻¹) = (diffZeroOne a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [secondMinusOne, diffZeroOne, normalizedSwapHalves, swap_pairs_two]
    field_simp <;> ring
  have e2 : diffZeroOne (normalizedSwapHalves a) - ι v * (1 + (a 1)⁻¹) = (secondMinusOne a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [secondMinusOne, diffZeroOne, normalizedSwapHalves, swap_pairs_zero, swap_halves_one, hs.one]
    field_simp <;> ring
  unfold LinearApprox
  rw [swapped_coordinate_one_eq_inv hs, strict_bound_inv_div_pow_iff 1 e1, strict_bound_inv_div_pow_iff 1 e2]
  exact and_comm

theorem exists_gap_approx_swap_iff (hs : BaseHypotheses D a la) : ExistsBalancedUnit K (normalizedSwapHalves a) ↔
    ExistsBalancedUnit K a := by
  unfold ExistsBalancedUnit
  simp only [common_gap_approx_swap_iff hs]

theorem quadratic_bound_of_swap (hs : BaseHypotheses D a la) {r : ℝ} (h : NearQuadricForm K (normalizedSwapHalves a 1)
    (normalizedSwapHalves a 0) (normalizedSwapHalves a 1) (normalizedSwapHalves a 2) r) :
    NearQuadricForm K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.presentedSubmodule.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [swapped_coordinate_one_eq_inv hs] at h
  refine (translateWitt 2 ?_ r).1 h
  simp only [normalizedSwapHalves, swap_pairs_zero, swap_pairs_two]
  field_simp <;> ring

theorem gap_approx_excludes_quarter_bound (h2 : ‖(2 : K)‖ = 1 / 2) (hR : FullHypotheses D a la) : ExistsBalancedUnit K a →
    ¬ SmallDeviations K a := by
  rintro ⟨v, hWitness, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  haveI := hR.residue_structure
  obtain ⟨Φ, -⟩ := hR.exists_adapted_frame ∅ Set.finite_empty
  have hw := Φ.coneMetricMatrix Φ.root
  have hl : twoPowNeg (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, hcBound3⟩ := exists_norm_ge_lt_one h2 (max_lt (hr'.trans_eq hWitness) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).projectedUnitValuation (ι (1 : K)) = 1 := by simp
  have weight_const_eq_mul_sum : (Φ.S Φ.root).projectedUnitValuation (ι c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have natCoordinate : (Φ.S Φ.root).projectedUnitValuation (ι v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [hWitness, norm_one])) ((hw.1 1 v).2 (by rw [hWitness, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).projectedUnitValuation (1 + a 1) := by
    have := Φ.one_le_base_indicator_sub_const Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, natCoordinate, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 weight_const_eq_mul_sum)
end

theorem pairing_criterion_of_finite_place [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F}
    {a : Fin 4 → F} {la : K}
    (hSp : TranscendentalCoordinateSpec) (hIndepW : LocalApproximationFromComplex) (hAux10 : One) (hTwoBound :
        IntegralCoordinatesAndHalfRepresentation) (hThreeBound3 : SupportPointExcludesSpecialization)
    (hFiltration4 : LocalRadiusBounds) (hHoms : ControlledApproxUpgradeBelowHalf) (hKBound7 :
        PairingCriterionOfControlledApprox) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : ComplexExists D)
    (hs : BaseHypotheses D a la) (hg : ExistsBalancedUnit K a ∨ SignedSumProduct K a ∧ ExistsResidueValuation K a) :
        OctavicParametrization (pairing_radical_bound a) := by
  have hR := locally_realizable_of_scale_parameters hSp hIndepW h2 hwi hs
  have hSize := locally_realizable_of_scale_parameters hSp hIndepW h2 hwi (finite_place_swap_neg hs)
  have hnd : ¬ SmallDeviations K a := by
    rcases hg with g | ⟨-, f⟩
    · exact gap_approx_excludes_quarter_bound h2 hR g
    · exact hThreeBound3 K F D a la h2 hR f
  have hgd : ExistsBalancedUnit K a ∨ SignedSumProduct K a := hg.imp id And.left
  have hF := hAux10 K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := hTwoBound K F D a la h2 hR hF
  have hFAux2 := hAux10 K F D (normalizedSwapHalves a) (-la) h2 hSize (by rwa [exists_gap_approx_swap_iff hs,
      strict_gap_bounds_swap_iff hs]) (by rwa [admissible_specialization_swap_iff hs])
  obtain ⟨-, hQ2⟩ := hTwoBound K F D (normalizedSwapHalves a) (-la) h2 hSize hFAux2
  have hN : LocalConfiguration K a (twoPowNeg (1 / 2)) := ⟨hQ, quadratic_bound_of_swap hs hQ2⟩
  obtain ⟨r, hr, hNLeReal⟩ := hFiltration4 K F D a la h2 hR hC hN
  exact hKBound7 K F D a la h2 hR hC (hHoms K F D a la h2 hR hC r hr hNLeReal)

theorem quadratic_rep_of_perm_eighth_scale {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : OctavicParametrization u → OctavicParametrization v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have hSecondBound3 : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ hSecondBound3]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ hSecondBound3]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ hSecondBound3]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ hSecondBound3]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem pairing_criterion_of_normalized_columns {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 →
    F} (hs : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) (i : Fin 3) :
    OctavicParametrization (pairing_radical_bound fun j => ExistsOcticWithUniqueSingularRoot.reorderCoordinates
        (ι ζ) i a j / ExistsOcticWithUniqueSingularRoot.reorderCoordinates (ι ζ) i a 3) →
        OctavicParametrization (pairing_radical_bound a) := by
  have hMapZetaPow : (ι ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : ι ζ ≠ 0 := by
    intro h
    rw [h] at hMapZetaPow
    norm_num at hMapZetaPow
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine quadratic_rep_of_perm_eighth_scale 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [pairing_radical_bound, ExistsOcticWithUniqueSingularRoot.reorderCoordinates, a3] <;> field_simp
  · refine quadratic_rep_of_perm_eighth_scale (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [pairing_radical_bound, ExistsOcticWithUniqueSingularRoot.reorderCoordinates, a3,
        Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine quadratic_rep_of_perm_eighth_scale (Equiv.swap 1 3) (ι ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [pairing_radical_bound, ExistsOcticWithUniqueSingularRoot.reorderCoordinates, a1, z0,
        div_pow, mul_pow, hMapZetaPow, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp <;> ring
end OcticCoordinateSwap

theorem octic_representation_reduction : PairedQuadraticsFromLocalEstimates := by
  intro hSp hIndepW hSt hAux10 hTwoBound hThreeBound3 hFiltration4 hHoms hKBound7 K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi hSolution
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi hSolution
  dsimp only at h
  exact OcticCoordinateSwap.pairing_criterion_of_normalized_columns hζ hSolution i
      (OcticCoordinateSwap.pairing_criterion_of_finite_place hSp hIndepW hAux10 hTwoBound hThreeBound3
      hFiltration4 hHoms hKBound7 h2 hwi h.1 h.2)

end ArithmeticCore.GaussNorm
