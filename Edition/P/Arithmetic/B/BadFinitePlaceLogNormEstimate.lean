/- Reading edition
Combines finite place inequalities, specialization of the universal resultant and
polynomial height estimates to bound the sum of logarithmic norms at bad places.
-/

module
public import P.Arithmetic.B.BadPlaceAndCurveCoordinateBounds
public import P.Vojta.H.HeightsUnderPolynomialMaps
public import P.Vojta.L.LogHeightSubadditivity
public import P.Vojta.F.FinitePlaceNormPowerFormula
public import P.Vojta.A.AuxiliaryPlaceSumReduction
public import P.Arithmetic.N.NaturalNumberLogHeight

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds
open Polynomial NumberField Height Module Real

namespace badPlaceLogNormBound

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_norm_le_log_pos_of_one_lt (w : FinitePlace F) {x : F} (h : 1 < w x) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  rcases ArithmeticCore.V.AuxiliaryTower.pos_log_eq_zero_or_ge_log_abs_norm
      ArithmeticCore.V.AuxiliaryTower.finite_place_norm_power w hx with h0 | h0
  · have : 0 < log⁺ (w x) := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg w x)]; exact h.le)]
      exact log_pos h
    linarith
  · exact h0

theorem log_norm_le_logPos_add_inv (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (FinitePlace.pos_iff.2 hx)).2 h1
    have := log_abs_norm_le_log_pos_of_one_lt w h2
    linarith [posLog_nonneg (x := w x)]
  · have := log_abs_norm_le_log_pos_of_one_lt w h1
    linarith [posLog_nonneg (x := w x⁻¹)]

theorem sum_le_one_of_forall_le_one (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F)
    (h : ∀ i ∈ s, w (g i) ≤ 1) : w (∑ i ∈ s, g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem monic_polynomial_coeff_le_one (w : FinitePlace F) {M : ℕ} (b : Fin M → F) (hb : ∀ j, w (b j) ≤ 1) (i : ℕ) :
    w ((monicPolynomial2 b).coeff i) ≤ 1 := by
  rw [monicPolynomial2, coeff_add, finsetSum_coeff]
  refine (w.add_le _ _).trans (max_le ?_ (sum_le_one_of_forall_le_one w _ _ fun j _ => ?_))
  · rw [coeff_X_pow]
    split_ifs <;> simp
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hb j
    · simp

theorem universal_polynomial_monic (M : ℕ) : (genericMonicPolynomial2 M).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem universal_polynomial_natDegree (M : ℕ) : (genericMonicPolynomial2 M).natDegree = M := by
  rw [genericMonicPolynomial2, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem map_universal_polynomial {M : ℕ} (b : Fin M → F) : (genericMonicPolynomial2 M).map (coefficientSpecialization b) =
    monicPolynomial2 b := by
  simp [genericMonicPolynomial2, monicPolynomial2, Polynomial.map_sum, coefficientSpecialization]

theorem resultant_eq_specialized_resultant {M : ℕ} (b : Fin M → F) :
    resultant (monicPolynomial2 b) (derivative (monicPolynomial2 b)) = coefficientSpecialization b (universalResultant M) := by
  have hdeg : (monicPolynomial2 b).natDegree = (genericMonicPolynomial2 M).natDegree := by
    rw [← map_universal_polynomial b, (universal_polynomial_monic M).natDegree_map]
  have hDegBound : (derivative (monicPolynomial2 b)).natDegree = (derivative (genericMonicPolynomial2 M)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hdeg]
  rw [universalResultant, ← resultant_map_map (φ := coefficientSpecialization b), ← derivative_map,
      map_universal_polynomial, hdeg, hDegBound]

theorem specialization_logHeight_bound {M : ℕ} (p : CoefficientRing2 M) : ∃ A c : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F),
      logHeight₁ (coefficientSpecialization b p) ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
  obtain ⟨c, hc⟩ := ArithmeticCore.V.Bounded2.polynomial_map_height_bound2 (ι := Fin M) (κ := Fin 2) ![p, 1] p.totalDegree (by
    intro j; fin_cases j <;> simp)
  refine ⟨p.totalDegree, c, Nat.cast_nonneg _, fun F _ _ b => ?_⟩
  have h1 := hc F b
  have e1 : (fun j => MvPolynomial.aeval b (![p, 1] j)) = ![coefficientSpecialization b p, 1] := by
    ext j; fin_cases j <;> simp [coefficientSpecialization, MvPolynomial.aeval_def]
  have e2 : logHeight (fun o : Option (Fin M) => o.elim 1 b) ≤ ∑ j, logHeight₁ (b j) := by
    rw [← logHeight_comp_equiv (finSuccEquiv M)]
    refine (ArithmeticCore.V.Bounded2.log_height_le_sum_log_height_single _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp [finSuccEquiv_zero, finSuccEquiv_succ]
  rw [e1, ← logHeight₁_eq_logHeight] at h1
  nlinarith [mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) p.totalDegree)]

theorem finite_support_finite_place_log_pos (x : F) : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h]
    simp

theorem finsum_finite_log_pos_le_log_height_one (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

theorem finsum_finite_log_pos_inv_le_log_height_one (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x⁻¹) ≤ logHeight₁ x := by
  simpa [logHeight₁_inv] using finsum_finite_log_pos_le_log_height_one x⁻¹

end badPlaceLogNormBound

theorem bad_place_log_norm_bound : badPlaceLogNormBound := by
  classical
  intro N M hN hM
  obtain ⟨A, c, hA, hc⟩ := badPlaceLogNormBound.specialization_logHeight_bound (universalResultant M)
  refine ⟨1 + 2 * A + 2 * |c| + 2 * log ((N * M.factorial : ℕ) : ℝ), ?_⟩
  intro F _ _ b hsep
  have hEstimate20 : (monicPolynomial2 b).natDegree = M := by
    rw [← badPlaceLogNormBound.map_universal_polynomial b, (badPlaceLogNormBound.universal_polynomial_monic M).natDegree_map,
      badPlaceLogNormBound.universal_polynomial_natDegree]
  have hΔ : resultant (monicPolynomial2 b) (derivative (monicPolynomial2 b)) ≠ 0 :=
    resultant_ne_zero _ _ ((separable_def _).1 hsep)
  have hnNonneg : 0 < N * M.factorial := Nat.mul_pos hN (Nat.factorial_pos M)
  have hK : (((N * (monicPolynomial2 b).natDegree.factorial : ℕ)) : F) ≠ 0 := by
    rw [hEstimate20]
    exact_mod_cast hnNonneg.ne'
  set Δ := resultant (monicPolynomial2 b) (derivative (monicPolynomial2 b)) with hDeltaDef2
  set K : F := ((N * (monicPolynomial2 b).natDegree.factorial : ℕ) : F) with hKEq
  set g : FinitePlace F → ℝ := fun w => ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) +
    (log⁺ (w K) + log⁺ (w K⁻¹)) with hgDef
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    have : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    simp only [hgDef]
    linarith [posLog_nonneg (x := w Δ), posLog_nonneg (x := w Δ⁻¹), posLog_nonneg (x := w K),
      posLog_nonneg (x := w K⁻¹)]
  have hle : ∀ w : FinitePlace F,
      (if IsGoodFinitePlace N (monicPolynomial2 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ g w := by
    intro w
    split_ifs with hGood
    · exact hg0 w
    have hs : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    have p1 := posLog_nonneg (x := w Δ)
    have p2 := posLog_nonneg (x := w Δ⁻¹)
    have hStep16 := posLog_nonneg (x := w K)
    have hSucc := posLog_nonneg (x := w K⁻¹)
    simp only [hgDef]
    by_cases hb : ∀ j, w (b j) ≤ 1
    · by_cases hd : w Δ = 1
      · have hk : w K ≠ 1 := fun hk => hGood ⟨badPlaceLogNormBound.monic_polynomial_coeff_le_one w b hb, hd, hk⟩
        have := badPlaceLogNormBound.log_norm_le_logPos_add_inv w hK hk
        linarith
      · have := badPlaceLogNormBound.log_norm_le_logPos_add_inv w hΔ hd
        linarith
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      have h1 := badPlaceLogNormBound.log_abs_norm_le_log_pos_of_one_lt w hj
      have h2 : log⁺ (w (b j)) ≤ ∑ j, log⁺ (w (b j)) :=
        Finset.single_le_sum (f := fun j => log⁺ (w (b j))) (fun _ _ => posLog_nonneg) (Finset.mem_univ j)
      linarith
  have hfin : ∀ x : F, Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) :=
    badPlaceLogNormBound.finite_support_finite_place_log_pos
  have fb : Function.HasFiniteSupport fun w : FinitePlace F => ∑ j, log⁺ (w (b j)) :=
    Function.HasFiniteSupport.sum (fun j => hfin (b j)) Finset.univ
  have hDeltaSupport : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w Δ) + log⁺ (w Δ⁻¹) :=
    (hfin Δ).add (hfin Δ⁻¹)
  have factorialBoundedForms : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w K) + log⁺ (w K⁻¹) :=
    (hfin K).add (hfin K⁻¹)
  have hLocalSupport : Function.HasFiniteSupport fun w : FinitePlace F =>
      ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) := fb.add hDeltaSupport
  have hFiniteSupport6 : Function.HasFiniteSupport g := hLocalSupport.add factorialBoundedForms
  have hPreFinite : Function.HasFiniteSupport fun w : FinitePlace F =>
      (if IsGoodFinitePlace N (monicPolynomial2 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    refine Set.Finite.subset hFiniteSupport6 fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0
    have h1 := hle w
    have h2 : 0 ≤ (if IsGoodFinitePlace N (monicPolynomial2 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      split_ifs
      · exact le_rfl
      · exact Real.log_natCast_nonneg _
    exact hw (le_antisymm (h0 ▸ h1) h2)
  have hsum : ∑ᶠ w, g w = ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w Δ)) + ∑ᶠ w : FinitePlace F, log⁺ (w Δ⁻¹)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w K)) + ∑ᶠ w : FinitePlace F, log⁺ (w K⁻¹)) := by
    simp only [hgDef]
    rw [finsum_add_distrib hLocalSupport factorialBoundedForms, finsum_add_distrib fb hDeltaSupport,
        finsum_add_distrib (hfin Δ) (hfin Δ⁻¹),
      finsum_add_distrib (hfin K) (hfin K⁻¹), finsum_sum_comm _ _ fun j _ => hfin (b j)]
  have hb : ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) ≤ ∑ j, logHeight₁ (b j) :=
    Finset.sum_le_sum fun j _ => badPlaceLogNormBound.finsum_finite_log_pos_le_log_height_one (b j)
  have hD1 := badPlaceLogNormBound.finsum_finite_log_pos_le_log_height_one Δ
  have hBoundD := badPlaceLogNormBound.finsum_finite_log_pos_inv_le_log_height_one Δ
  have hK1 := badPlaceLogNormBound.finsum_finite_log_pos_le_log_height_one K
  have hK2 := badPlaceLogNormBound.finsum_finite_log_pos_inv_le_log_height_one K
  have hDeltaBound22 : logHeight₁ Δ ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
    rw [hDeltaDef2, badPlaceLogNormBound.resultant_eq_specialized_resultant]
    exact hc F b
  have hKEstimate : logHeight₁ K = finrank ℚ F * log ((N * M.factorial : ℕ) : ℝ) := by
    rw [hKEq, hEstimate20]
    exact ArithmeticCore.ProjectiveVanishingOrders.logHeight_natCast_eq F _ hnNonneg
  have hS : 0 ≤ ∑ j, logHeight₁ (b j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL : 0 ≤ log ((N * M.factorial : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcd : c * finrank ℚ F ≤ |c| * finrank ℚ F := mul_le_mul_of_nonneg_right (le_abs_self c) hd
  refine (finsum_le_finsum hPreFinite hFiniteSupport6 hle).trans ?_
  rw [hsum]
  nlinarith [mul_nonneg (abs_nonneg c) hS, mul_nonneg hL hS, mul_nonneg hA hd, mul_nonneg (abs_nonneg c) hd]

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds
