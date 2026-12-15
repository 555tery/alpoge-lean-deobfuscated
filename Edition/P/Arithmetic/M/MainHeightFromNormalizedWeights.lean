/- Reading edition
Bounds normalized constraint weights between zero and one fifth, shows they dominate the
scaled input quantities, and combines auxiliary estimates for the main height conclusion.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs
public import P.Arithmetic.R.RelationDegreeAndHouseBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination

private theorem normalized_constraint_weight_bounds {r q : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : Constraint r → ℝ} (ho : 0 ≤ o)
    (hBlockH : o ≤ h) (hA : 0 ≤ A) (hYPowMulLeQ : A ≤ q * h + o) (hIndexJ : 10 * (q + 2) * h ≤ J) (hJNonneg : 0 < J)
    (hℓ : ∀ x, 0 ≤ ℓ x) (imported_bound_spec : ∀ x, 5 * ℓ x ≤ J) (ha : ℓ Constraint.denominatorVar ≤ h + o) (hb : ℓ Constraint.numeratorVar ≤ h + o)
    (hβ : ℓ Constraint.beta ≤ (q * h - A + o) / r) (hc : ℓ Constraint.normalize_with_positions ≤ A + o) (x : Constraint r) :
    ℓ x ≤ normalizedConstraintWeight q r h o A J (fun y => ℓ y / J) x * J ∧ normalizedConstraintWeight q r h o A J (fun y => ℓ y / J) x ≤ 1 / 5 ∧
      0 ≤ normalizedConstraintWeight q r h o A J (fun y => ℓ y / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh : 0 ≤ h := ho.trans hBlockH
  have hSumLeHalf : 0 ≤ q * h := mul_nonneg hq hh
  unfold normalizedConstraintWeight
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJNonneg.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ hJNonneg]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e]
      exact hβ
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') hJNonneg.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJNonneg.ne']
      exact hc
    · rw [div_le_iff₀ hJNonneg]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ hJNonneg.ne'], ?_, div_nonneg (hℓ x) hJNonneg.le⟩
    rw [div_le_iff₀ hJNonneg]
    linarith [imported_bound_spec x]

theorem main_height_from_auxiliary_bounds : MainHeightFromAuxiliaryBounds := by
  intro hGEstimate exists_auxiliary_family hSAux5 hConstBound3 hEval2 action_of_eval_eq exists_eval_eq_constant hExtension3 cF hF hA hR s m κ d q t J₀ Q hd hq hc hO F _ _ hDiff G hG hsq B hB a b
    hb hy hNonneg
  by_contra hcon
  obtain ⟨hgk, -, hKFive, -, -, hdeg, hR5, hl, -⟩ := hSAux5 s m κ d q t hd hq
  have hB0 : 0 ≤ B := (logHouse_nonneg2 _).trans (hB 0)
  have hL := one_le_lD2 F
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (5 : ℝ) ≤ requiredInstanceSize s m κ d q t := by exact_mod_cast hKFive
  have hPos12 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d q (exponentR2 q t) * (onePlusLogAbsDiscriminant F + B) := ⟨_, rfl⟩
  have hONonneg : 0 ≤ o := by rw [ho]; positivity
  have hK0 : (0 : ℝ) ≤ initialNumeratorDegree q s (auxiliaryLength s q t) m * o := mul_nonneg (Nat.cast_nonneg _) hONonneg
  have hQNonneg : (0 : ℝ) ≤ Q * o := mul_nonneg (Nat.cast_nonneg _) hONonneg
  have hdNonneg : (0 : ℝ) ≤ d * o := mul_nonneg (by linarith) hONonneg
  have hProd : (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + J₀ + Q + 1 ≤
      StatementData.ht ((a : F) / b) := by
    have e : (parameterBound4 cF s m d q t J₀ Q : ℝ) * (onePlusLogAbsDiscriminant F + B) =
        (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (onePlusLogAbsDiscriminant F + B) := by
      rw [ho, parameterBound4]
      push_cast
      ring
    have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ J₀ + Q + 1) (by linarith : 1 ≤ onePlusLogAbsDiscriminant F + B)
    linarith
  have hQEq : (Q : ℝ) * onePlusLogAbsDiscriminant F ≤ StatementData.ht ((a : F) / b) := by
    have e : (parameterBound4 cF s m d q t J₀ Q : ℝ) * (onePlusLogAbsDiscriminant F + B) =
        (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (onePlusLogAbsDiscriminant F + B) := by
      rw [ho, parameterBound4]
      push_cast
      ring
    have h1 : (Q : ℝ) * onePlusLogAbsDiscriminant F ≤ Q * (onePlusLogAbsDiscriminant F + B) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
    have h2 : (0 : ℝ) ≤ (J₀ + 1) * (onePlusLogAbsDiscriminant F + B) := mul_nonneg (by positivity) (by linarith)
    have h3 : (0 : ℝ) ≤ (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o :=
      mul_nonneg (by positivity) hONonneg
    linarith
  obtain ⟨h, G', s₀, n₀, M, Δ, A, z, hh, fd⟩ := hF F d q (exponentR2 q t) (numeratorPower q m) hDiff hq hR5 G hG hsq B hB0
    hB a b hb hy (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hBlockH := fd.small.2
  have hLower : 1 ≤ h := by linarith
  have hUpperBound25 : (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d : ℝ) * o ≤ h := by linarith
  have hAuxBound : 8 * d * o ≤ h := by linarith
  have hOpenAux3 : Q * (2 * o) ≤ h := by linarith
  have hN : normalizedValuationLoss q G a b ≤ ((q : ℝ) - 2 - 1 / (t + 1)) * h := by
    have hδ : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ q - 2 - 1 / (t + 1))
    linarith [not_le.1 hcon]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (numeratorPower q m : ℝ) + 9 * d * q := ⟨_, rfl⟩
  have hJLeExp : heightScale2 d q m h = 10 * d * P * h := by rw [hP, heightScale2]
  have hhNonneg2 : (0 : ℝ) ≤ h := by linarith
  have hP1 : q + 2 ≤ P := by
    have : (0 : ℝ) ≤ numeratorPower q m := Nat.cast_nonneg _
    have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd'
    rw [hP]
    linarith
  have hPSpec : 0 ≤ P * h := mul_nonneg (by linarith) hhNonneg2
  have hdP : 10 * P * h ≤ heightScale2 d q m h := by
    rw [hJLeExp]
    linarith [mul_nonneg (sub_nonneg.2 hd') hPSpec]
  have hDerivAux : 6 * d * h ≤ heightScale2 d q m h := by
    rw [hJLeExp]
    have : (0 : ℝ) ≤ d * h := mul_nonneg (by linarith) hhNonneg2
    linarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ P - 1)]
  have hJNonneg : 0 < heightScale2 d q m h := by
    have : (0 : ℝ) < d * h := mul_pos (by linarith) (by linarith)
    linarith
  have imported_bound_spec : ∀ x, logHouse (z x) ≤ P * h := fun x => by rw [hP]; exact fd.all x
  have hLogNorm3 : ∀ x, integerLogHeight (Algebra.norm ℤ (z x)) ≤ d * logHouse (z x) := fun x => by
    have := integer_log_height_norm_le (z x)
    rwa [hDiff] at this
  have hQBound4 : 10 * ((q : ℝ) + 2) * h ≤ heightScale2 d q m h := by
    linarith [mul_le_mul_of_nonneg_right hP1 hhNonneg2]
  have hwt := normalized_constraint_weight_bounds (q := q) (J := heightScale2 d q m h) (ℓ := fun x => logHouse (z x)) (by omega) hONonneg hBlockH
    fd.mean.1 fd.mean.2 hQBound4 hJNonneg (fun x => logHouse_nonneg2 _) (fun x => by linarith [imported_bound_spec x])
    fd.point.1 fd.point.2 fd.beta fd.core
  have hScalarAux4 : h ≤ d * h := le_mul_of_one_le_left hhNonneg2 hd'
  beta_reduce at hwt
  obtain ⟨τ, hτ⟩ : ∃ τ : Constraint (exponentR2 q t) → ℝ, τ = normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h)
      (fun y => logHouse (z y) / heightScale2 d q m h) := ⟨_, rfl⟩
  rw [← hτ] at hwt
  have hTauUpper2 : ∀ x, Real.log (max 1 (house ((z x : 𝓞 F) : F))) ≤ τ x * heightScale2 d q m h ∧ τ x ≤ 1 / 5 :=
    fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have hNormHeightBound2 : ∀ x, integerLogHeight (Algebra.norm ℤ (z x)) ≤ heightScale2 d q m h / 5 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (imported_bound_spec x) (by linarith : (0 : ℝ) ≤ d)
    have h2 := hLogNorm3 x
    have h3 : (0 : ℝ) ≤ d * (P * h) := mul_nonneg (by linarith) hPSpec
    rw [hJLeExp]
    linarith
  have hrel : ∀ i, (constraintPolynomial (𝓞 F) (exponentR2 q t) (numeratorPower q m) G' s₀ n₀ M i).totalDegree ≤
        requiredInstanceSize s m κ d q t ∧
      (∀ c, (Q : ℝ) * Real.log (max 1 (house
        ((((constraintPolynomial (𝓞 F) (exponentR2 q t) (numeratorPower q m) G' s₀ n₀ M i).coeff c : 𝓞 F) : F)))) ≤
          heightScale2 d q m h) ∧
      eval z (constraintPolynomial (𝓞 F) (exponentR2 q t) (numeratorPower q m) G' s₀ n₀ M i) = 0 := fun i =>
    ⟨(hConstBound3 (𝓞 F) q (exponentR2 q t) (numeratorPower q m) G' s₀ n₀ M hR5 fd.baseData20 i).trans hdeg, fun c => by
      have h1 := hEval2 F (exponentR2 q t) (numeratorPower q m) G' s₀ n₀ M o hR5 hONonneg fd.coeff fd.const.1 fd.const.2.1
        fd.const.2.2.1 i c
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
      change (Q : ℝ) * logHouse _ ≤ _
      linarith, fd.rel i⟩
  have hst : ∀ j < d + 1, stageVanishingOrder d q s (auxiliaryLength s q t) m κ j ≤ requiredInstanceSize s m κ d q t ∧
      integerLogHeight (Algebra.norm ℤ (z (stageFactor (exponentR2 q t) j))) ≤ heightScale2 d q m h / 5 ∧
      0 ≤ stageThreshold d q (exponentR2 q t) s (auxiliaryLength s q t) m κ τ j ∧
      stageThreshold d q (exponentR2 q t) s (auxiliaryLength s q t) m κ τ j + 1 / (requiredInstanceSize s m κ d q t : ℝ) ≤
        stageVanishingOrder d q s (auxiliaryLength s q t) m κ j *
          (integerLogHeight (Algebra.norm ℤ (z (stageFactor (exponentR2 q t) j))) / heightScale2 d q m h) := by
    intro j hj
    refine ⟨hgk j (by omega), hNormHeightBound2 _, ?_⟩
    cases j with
    | zero =>
      obtain ⟨hStepAux5, g1⟩ := hGEstimate d q t s m κ h o A (normalizedValuationLoss q G a b) (fun y => logHouse (z y) / heightScale2 d q m h)
        hd hq (by linarith) hONonneg hUpperBound25 fd.mean.1 fd.mean.2 hN
      rw [← hτ] at hStepAux5 g1
      exact ⟨hStepAux5, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.lead hJNonneg.le)
        (Nat.cast_nonneg _))⟩
    | succ j =>
      obtain ⟨hStepAux5, g1⟩ := exists_auxiliary_family d q t s m κ h o A (fun y => logHouse (z y) / heightScale2 d q m h) hd hq (by linarith) hONonneg hAuxBound
        fd.mean.1 fd.mean.2 (j + 1) (by omega) (by omega)
      rw [← hτ] at hStepAux5 g1
      exact ⟨hStepAux5, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.norm_a hJNonneg.le)
        (Nat.cast_nonneg _))⟩
  obtain ⟨hs₀, hn₀, hM, hΔ, hZero⟩ := fd.ne
  have hPowerBound : s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z Constraint.denominatorVar) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hn₀) hM) (Algebra.norm_ne_zero_iff.2 hΔ))
      (Algebra.norm_ne_zero_iff.2 hZero)
  have hLogHeight : integerLogHeight (s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z Constraint.denominatorVar)) ≤
      requiredInstanceSize s m κ d q t * heightScale2 d q m h := by
    have e1 := logHeight_mul_le2 (s₀ * n₀ * M * Algebra.norm ℤ Δ) (Algebra.norm ℤ (z Constraint.denominatorVar))
    have e2 := logHeight_mul_le2 (s₀ * n₀ * M) (Algebra.norm ℤ Δ)
    have e3 := logHeight_mul_le2 (s₀ * n₀) M
    have hEstimate12 := logHeight_mul_le2 s₀ n₀
    obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := fd.const
    have hLocalAux6 : (1 : ℝ) ≤ exponentR2 q t := by exact_mod_cast (by omega : 1 ≤ exponentR2 q t)
    have hNondegAll : integerLogHeight s₀ ≤ exponentR2 q t * integerLogHeight s₀ := le_mul_of_one_le_left (integerLogHeight_nonneg _) hLocalAux6
    have hNormBound30 : integerLogHeight (Algebra.norm ℤ Δ) ≤ d * logHouse Δ := by
      have := integer_log_height_norm_le Δ
      rwa [hDiff] at this
    have hMulLogHouseLe : d * logHouse Δ ≤ d * o := mul_le_mul_of_nonneg_left slotLabels (by linarith)
    have widthFactor : d * logHouse (z Constraint.denominatorVar) ≤ d * (h + o) := mul_le_mul_of_nonneg_left fd.point.1 (by linarith)
    have hDistO : d * o ≤ d * h := mul_le_mul_of_nonneg_left hBlockH (by linarith)
    have hkNotMem : heightScale2 d q m h ≤ requiredInstanceSize s m κ d q t * heightScale2 d q m h :=
      le_mul_of_one_le_left hJNonneg.le (by linarith)
    linarith [hLogNorm3 Constraint.denominatorVar]
  obtain ⟨p, hp, σ, hpM, hkp, hσ, hVanish2⟩ := hO F hDiff (heightScale2 d q m h) z
    (constraintPolynomial (𝓞 F) (exponentR2 q t) (numeratorPower q m) G' s₀ n₀ M) (stageFactor (exponentR2 q t))
    (stageVanishingOrder d q s (auxiliaryLength s q t) m κ) τ (stageThreshold d q (exponentR2 q t) s (auxiliaryLength s q t) m κ τ) _
    (by linarith) (by change (Q : ℝ) * onePlusLogAbsDiscriminant F ≤ _; linarith) hTauUpper2 hrel hst hPowerBound hLogHeight
  obtain ⟨Target2, u, w, hDeltaFactor, hBezout⟩ := fd.additional_joint_input_proof
  obtain ⟨paddedTensor, hEvalEq6, hconst⟩ := exists_eval_eq_constant hR F p d q σ hσ G' s₀ n₀ M Δ Target2 u w (by omega) fd.baseData20 hDeltaFactor hBezout
    (fun hdvd => hpM (hdvd.mul_right _))
  obtain ⟨e, he⟩ := hA q s (auxiliaryLength s q t) m κ d (exponentR2 q t) (requiredInstanceSize s m κ d q t) hc hd hq hR5 hl le_rfl p
    hkp paddedTensor τ (fun x => (hwt x).2.2)
  have hAction := action_of_eval_eq F p (PrimeCoordinates.PrimeFieldClosure p) d q (exponentR2 q t) m (numeratorPower q m) σ G' s₀ n₀ M paddedTensor hEvalEq6 hconst
  rw [constraintNullSubmodule, ← hAction] at he
  exact hExtension3 F p d (exponentR2 q t) m σ z e hσ (fun hdvd => hpM (hdvd.mul_left _)) (hVanish2 _ he)

end ArithmeticCore.Gadget
