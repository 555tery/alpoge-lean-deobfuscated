/- Reading edition
Combines uniqueness, canonical class forms, algebraic data bounds and an effective sign
threshold to produce a computable threshold after which stable classes stay nonnegative.
-/

import P.Roth.E.EffectiveCutoffComputability
import P.Roth.C.ConjugateTorusParametrization
import P.Roth.O.OscillatingNegativityWindows
import P.Roth.E.EffectiveSignThreshold
import P.Roth.E.EffectiveAlgebraicDataBound
import P.Roth.E.ExponentialPolynomialClassUniqueness
import P.Roth.C.ClassFormDecompositionProof
import P.Roth.E.ExponentialSumCoefficientUniqueness

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem stable_threshold_with_bounds (hRecurrence5 : ExpPolyVanishingUnique) (hClassFormBounds : ClassFormCanonical)
    {B N : ℕ → ℕ → ℕ} (hF : AlgebraicDataBoundWith B) (hS : StrictDominantSignAgreement N) :
    NonnegCaseThreshold (effectiveCutoffBound B N) := by
  intro k H a u hu r hr s β Q hEvalEq6 hstab m hm
  classical
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have h1 := hEvalEq6.2.2.2 m
    rw [exponentialPolynomialValue, Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 : u (skolemResiduePeriod k * m + r) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨K, _, _, σ, τ, hdeg, hτ, hClosed4⟩ := hF k H a u hu
  obtain ⟨t, betaImage, structureProperties, subgroupXPolynomial, hD0, hDBound6, hBetaBound, hQb, hFormEq2⟩ := hClosed4 r hr
  obtain ⟨hCount, -, -⟩ := hClassFormBounds k H a u hu r hr s β Q hEvalEq6
  have hMatch : ∀ i, ∃ j, σ (betaImage j) = β i ∧ C (σ subgroupXPolynomial)⁻¹ * (structureProperties j).map σ = Q i := fun i =>
    expPoly_terms_match_of_eq hRecurrence5 hEvalEq6.1 hEvalEq6.2.1 hEvalEq6.2.2.1 hFormEq2.1 hFormEq2.2.1
      (fun m => (hEvalEq6.2.2.2 m).symm.trans (hFormEq2.2.2.2 m)) i
  choose f hBetaEq2 hQAux5 using hMatch
  have hHeight : ∀ x : K, IsIntegralWithHouseBound (B k H) x → scalarHeight x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : IsIntegralWithHouseBound ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := form_height_le_log_of_house_bound K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : scalarHeight x = formHeight2 ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, scalarHeight (x * y) ≤ scalarHeight x + scalarHeight y :=
    fun x y => (scalar_height_bounds_of_identities normalized_log_height_identities K x y).1
  have hinv : ∀ x : K, scalarHeight x⁻¹ = scalarHeight x := fun x => by
    simpa using height_zpow_of_logHeight_bridge normalized_log_height_identities K x (-1)
  have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
  obtain ⟨alphaValues, hAlphaProp⟩ : ∃ alphaValues : Fin s → K, alphaValues = fun i => betaImage (f i) := ⟨_, rfl⟩
  obtain ⟨AnalyticCoverData, hPK⟩ : ∃ AnalyticCoverData : Fin s → K[X], AnalyticCoverData = fun i => C subgroupXPolynomial⁻¹ * structureProperties (f i) := ⟨_, rfl⟩
  have hSigmaAlpha : (fun i => σ (alphaValues i)) = β := funext fun i => by rw [hAlphaProp]; exact hBetaEq2 i
  have hSigmaP : (fun i => (AnalyticCoverData i).map σ) = Q := funext fun i => by
    rw [hPK]
    simp only
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact hQAux5 i
  have hα0 : ∀ i, alphaValues i ≠ 0 := fun i h0 => hEvalEq6.2.1 i (by
    have h1 : σ (alphaValues i) = β i := congrFun hSigmaAlpha i
    rw [← h1, h0, map_zero])
  have hAlpha6 : ∀ i, scalarHeight (alphaValues i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := hHeight _ (hBetaBound (f i))
    rw [hAlphaProp]; push_cast; linarith
  have hPSpec : ∀ i j, scalarHeight ((AnalyticCoverData i).coeff j) ≤ ((2 * B k H : ℕ) : ℝ) := fun i j => by
    rw [hPK]
    simp only
    rw [coeff_C_mul]
    have h1 := hmul subgroupXPolynomial⁻¹ ((structureProperties (f i)).coeff j)
    rw [hinv] at h1
    have h2 := hHeight _ (hQb (f i) j)
    have h3 := hHeight _ hDBound6
    push_cast
    linarith
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hQCondition : ∀ i, (Q i).natDegree ≤ k := fun i => by
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hPBound4 : (Finset.univ.sup fun i => (AnalyticCoverData i).natDegree) ≤ k := Finset.sup_le fun i _ => by
    have h1 : (AnalyticCoverData i).natDegree = (Q i).natDegree := by
      rw [← congrFun hSigmaP i, natDegree_map_eq_of_injective σ.injective]
    rw [h1]
    exact hQCondition i
  obtain ⟨L, c, E, y, hLBound, -, -, hEBound17, hch, hcDegree2, hNormProd, -, hpos, hRealization⟩ :=
    exists_torus_form_of_expPoly σ τ hτ s (2 * B k H) alphaValues AnalyticCoverData hα0 hAlpha6 hPSpec
  rw [hSigmaAlpha, hSigmaP] at hpos hRealization
  set d := Module.finrank ℚ K with hd
  set D₀ := factorialPowBound s (boxSizeBound s d (2 * (2 * B k H) * torsionBound2 d)) with hDAux
  set hc := 2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound2 d + 2 with hFunAux
  set X₀ := eliminationRootBound d s (2 * s) D₀ k hc with hXNonneg13
  have hg : ∀ r' ε, r' < L → ε < 2 → ∀ x : ℝ, (X₀ : ℝ) < x → ∀ z, IsOnUnitTorus z →
      0 ≤ (laurentPolyEval (fun i => (c r' ε i).eval₂ σ (x : ℂ)) E z).re := by
    intro r' ε hr' hε x hx z hz
    refine torus_nonneg_of_eliminant_ne_zero D₀ (c r' ε) E hEBound17 σ (hNormProd r' ε)
      (fun x' hx' => torusElimination_eval_ne_zero σ D₀ k hc (c r' ε) E hEBound17
        (fun i => (hcDegree2 r' ε i).trans hPBound4) (hch r' ε hr' hε) hx') (hRealization hstab r' ε) hx hz
  have hXZeroLtM : (X₀ : ℝ) < m := by
    have h1 : X₀ ≤ uniformCutoffBound k (B k H) :=
      le_trans (Finset.le_sup (f := fun d => eliminationRootBound d s (2 * s)
          (factorialPowBound s (boxSizeBound s d (2 * (2 * B k H) * torsionBound2 d))) k
          (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound2 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hdeg)))
        (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
          eliminationRootBound d n (2 * n)
            (factorialPowBound n (boxSizeBound n d (2 * (2 * B k H) * torsionBound2 d))) k
            (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound2 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    have h2 : uniformCutoffBound k (B k H) + 1 ≤ m := (le_max_right _ _).trans hm
    exact_mod_cast (show X₀ < m by omega)
  have hV : 0 ≤ realDominantPart β Q m m := by
    have hDecomp : 2 * (L * (m / 2 / L) + m / 2 % L) + m % 2 = m := by
      rw [Nat.div_add_mod (m / 2) L, Nat.div_add_mod m 2]
    have h1 := hpos (m / 2 % L) (m % 2) (m / 2 / L) (m : ℝ)
      (hg _ _ (Nat.mod_lt _ hLBound) (Nat.mod_lt _ (by norm_num)) (m : ℝ) hXZeroLtM)
    rwa [hDecomp] at h1
  have hWeightBound : N k H ≤ m := (le_max_left _ _).trans hm
  have hPos4 := hS k H a u hu r hr s β Q hEvalEq6 hs0 m hWeightBound
  by_contra hneg
  push_neg at hneg
  have hu0 : (u (skolemResiduePeriod k * m + r) : ℝ) < 0 := by exact_mod_cast hneg
  have := mul_nonpos_of_nonpos_of_nonneg hu0.le hV
  linarith

theorem stable_threshold_effective : StableThresholdEffective := by
  have hClassFormBounds : ClassFormCanonical := transfer_class_form_bounds exp_poly_coefficients_unique class_form_decomposition_exists
  obtain ⟨B, hBc, hB⟩ := algebraic_data_bound_effective
  obtain ⟨N, hContN, hN⟩ := sign_threshold_effective hClassFormBounds algebraic_data_bound_effective
  exact ⟨effectiveCutoffBound B N, computable_effective_cutoff_bound hBc hContN,
    stable_threshold_with_bounds exp_poly_coefficients_unique hClassFormBounds hB hN⟩

end ArithmeticCore.Roth2.Positivity2
