/- Reading edition
Proves nonnegativity of the target parameter η and combines dichotomy, monotonicity,
rank-reduction, and first-integral bounds to bound the excess of involutive derivations
and deduce the coordinate row-transform estimate.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2
open Module StatementData Filter ArithmeticCore.V.AbcCriteria.Assumptions2

theorem etaNonneg (𝒮 : ProductCompatibility) : 0 ≤ 𝒮.η := by
  obtain ⟨i, hIndexJ, hm⟩ := ((𝒮.tendsto.eventually_gt_atTop 0).and 𝒮.mass).exists
  have hS : 0 ≤ ∑ q ∈ 𝒮.E i, Real.log (q : ℕ) :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) hIndexJ]

theorem excess_le_eta_of_involutive (dichotomy : SmallCombinationOrRowTransform) (mono : TowerExcessComparison) (step : RankReductionOfSmallCombination)
    (preliminary_hypotheses : FirstIntegralCriterion) (space : FirstIntegralHeightBound) (𝒮 : ProductCompatibility) :
    ∀ (r : ℕ) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K),
      X.RepresentsWithOpposite Φ → X.InvolutiveVerticalDerivations v → X.symmetricTowerExcess Φ v ≤ 𝒮.η := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro X Φ v hΦ hWitness
  by_contra hle
  have hlt := not_le.mp hle
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨lam, hLamDef2⟩ : ∃ lam : ℝ, lam = (X.symmetricTowerExcess Φ v - 𝒮.η) / (4 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  have hLamBound : 0 < lam := by rw [hLamDef2]; exact div_pos (by linarith) (by positivity)
  have hint : X.HasIndependentFirstIntegrals v := by
    refine preliminary_hypotheses 𝒮 X Φ r v lam hLamBound hΦ hWitness ?_
    intro Φ' hPhiAux hsub
    rcases dichotomy 𝒮 X Φ' r v (-2 * lam) hPhiAux hWitness.1 lam hLamBound with hScaledEq2 | hbasis
    · exfalso
      obtain ⟨X'', rootElt, r'', v'', hChain, hStepSpec7, hv'', hex⟩ := step 𝒮 X Φ' r v (-2 * lam) hPhiAux hWitness hScaledEq2
      have h1 := ih r'' hChain X'' rootElt v'' hStepSpec7 hv''
      have h2 := mono 𝒮 X Φ Φ' r v hΦ hPhiAux hsub hWitness.1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : ((r : ℝ) + 1) * (-2 * lam) ≤ min (-2 * lam) ((r : ℝ) * (-2 * lam)) :=
        le_min (by nlinarith [mul_nonneg hr0 hLamBound.le]) (by nlinarith)
      have h4 : ((r : ℝ) + 1) * (-2 * lam) = -((X.symmetricTowerExcess Φ v - 𝒮.η) / 2) := by
        rw [hLamDef2]; field_simp; ring
      linarith
    · have h : -2 * lam + lam = -lam := by ring
      rwa [h] at hbasis
  exact hle (space 𝒮 X Φ r v hΦ hWitness.1 hint)

theorem row_transform_bound_of_involutive : CoordinateRowBoundStep := by
  intro lintegral_fiber_tsum_change_variables dichotomy mono step preliminary_hypotheses space 𝒮 X Φ hΦ ε hε
  have hη := etaNonneg 𝒮
  have hD : X.InvolutiveVerticalDerivations X.D := (lintegral_fiber_tsum_change_variables 𝒮).2 X
  rcases dichotomy 𝒮 X Φ X.s X.D (𝒮.η + ε / 2) hΦ hD.1 (ε / 2) (by positivity) with hScaledEq2 | hbasis
  · exfalso
    obtain ⟨X', Φ', r', v', hr', hPhiAux, hv', hex⟩ := step 𝒮 X Φ X.s X.D _ hΦ hD hScaledEq2
    have h1 := excess_le_eta_of_involutive dichotomy mono step preliminary_hypotheses space 𝒮 r' X' Φ' v' hPhiAux hv'
    have h0 : X.symmetricTowerExcess Φ X.D = 0 := by simp [ScaledEmbedding.symmetricTowerExcess]
    have hs : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hMin2 : min (𝒮.η + ε / 2) ((X.s : ℝ) * (𝒮.η + ε / 2)) = 𝒮.η + ε / 2 :=
      min_eq_left (by nlinarith)
    rw [h0, hMin2] at hex
    linarith
  · have h : 𝒮.η + ε / 2 + ε / 2 = 𝒮.η + ε := by ring
    rwa [h] at hbasis

end ArithmeticCore.V.AbcCriteria.stages2
