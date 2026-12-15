/- Reading edition
Combines admissible stage weights, polynomial grid extension and length witnesses to
derive null vanishing with an explicit amplification factor and establish the local step.
-/

import P.ExplicitBounds.S.StageWeightsAndCertificateEstimates
import P.ExplicitBounds.A.AmplificationFactorSizeConditions
import P.ExplicitBounds.N.NullStageNonvanishingAndWeightTransfer
import P.ExplicitBounds.D.DenominatorClearingAndLiftCongruence
import P.ExplicitBounds.S.StageProductSatisfactionAssembly
import P.ExplicitBounds.R.RenamedProductWeightBound
import P.ExplicitBounds.G.GridRestrictionForPolynomialConstraints
import P.ExplicitBounds.D.DiscreteParameterTupleExistence
import P.ExplicitBounds.D.DiscreteTupleDataAdmissibility
import P.ExplicitBounds.T.TupleSystemWeightUpperBound
import P.ExplicitBounds.T.TranslatedWeightGridExtension
import P.ExplicitBounds.E.EmbeddedWittPolynomialWeightBounds
import P.ExplicitBounds.I.IntegerPolynomialEvaluationHeight
import P.ExplicitBounds.R.RuleExpressionListBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2 PrimeDefectBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial PrimeBounds ArithmeticCore.E
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section
variable [Size2] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem stageRuleK_atoms_above (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ baseMargin k s) (x : ParameterTuple ι φ s k)
    (i : Fin s)
    (P : LatticeExpression (Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k))))
    (hP : P.everyAtom (atomThresholdAtLeast a)) : ((stageRule κ n x i P).K (.inl ())).everyAtom (atomThresholdAtLeast a) := by
  have h0 := Validity.theta_nonneg2 (s := s) hk
  have two : a ≤ 2 * baseMargin k s := by linarith
  refine (LatticeExpression.everyAtom_supList ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold gridConstraint
  refine (LatticeExpression.everyAtom_supList ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem prefixExpression_atoms_above (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ baseMargin k s)
    (x : ParameterTuple ι φ s k) :
    ∀ j : ℕ, (prefixExpression κ n x j).everyAtom (atomThresholdAtLeast a)
  | 0 => ha
  | j + 1 => by
    rw [Validity.prefixExpression_succ]
    split_ifs with h
    · exact ⟨prefixExpression_atoms_above hk ha x j, stageRuleK_atoms_above hk ha x ⟨j, h⟩ _
          (prefixExpression_atoms_above hk ha x j)⟩
    · exact prefixExpression_atoms_above hk ha x j

theorem stage_weights_admissible (hk : 1 ≤ k) (he : 0 ≤ e) (importedHeightGapProof : (2 * s + 8) * e ≤ baseMargin k s)
    (x : ParameterTuple ι φ s k) :
    rulesWeightAdmissible (tupleRuleSystem ι κ φ n s k x) (vertexWeight e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ baseMargin k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) importedHeightGapProof
  obtain ⟨h₁, h₂⟩ := vertexWeight_stage_bounds (ι := ι) (B := PrimeDefectBounds.tupleGridBound ι n s k) he i
  have one : (1 : ℝ) ≤ Size2.sz k := by
    exact_mod_cast (show 1 ≤ Size2.sz k by have := Size2.hundred_le_lam k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [Validity.theta_le_one (s := s) hk]) one), two,
    stageRuleK_atoms_above hk two x i _ (prefixExpression_atoms_above hk two x i)⟩

theorem null_vanishing_of_length_certificate (span : FiltrationTransfer) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : SizeConditions ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) →
        PrimeDefects ι κ φ s → ℤ}
    {len : LatticeExpression (Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k))) →
        LatticeExpression (Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Size2.sz k < p) (hN : (Size2.sz k : ℝ) ≤ N) (hCubeLePrime : N ^ 3 ≤ p)
    (hy : TupleCongruent p n y' (evaluationTuple (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (importedHeightGapProof : (2 * s + 8) * e ≤ baseMargin k s)
    (attachUnit : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / baseMargin k s) ≤ Size2.sz k)
    (additionLawsExistIff : AdmissibleLength p (defectDepth ι κ φ n s) N e (Size2.sz k) y' len) {x : ParameterTuple ι φ s k}
    {dp : PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (hDp : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (hGap2 : tupleSumBounds x dq)
    (hR : satisfiesRuleBounds (tupleRuleSystem ι κ φ n s k x) (vertexWeight e) len dp (2 * e) (1 / (Size2.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hConstantCase2 : tupleApproximates x g τ γ) :
        wittVanishingCondition n s k p z ρ u g τ γ := by
  intro F hF
  by_contra hNonzero
  obtain ⟨i, hi, G, hG, hGSpec⟩ := exists_nonvanishing_stage_of_null p _ τ γ _ _ s F hF hNonzero
  have hk : 1 ≤ k := hn.trans_le hnk
  have hNPos : 0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)) hN
  have three : 3 * e ≤ baseMargin k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) importedHeightGapProof
  let i' : Fin s := ⟨i, hi⟩
  have hCombined := stage_product_satisfaction_reduction translated_weight_congruence renamed_product_weight_bound embedded_weight_bounds
      relation_monomial_constraint
      lift_power_constraint taylor_remainder_constraint ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' hConstantCase2
    (fun c => (hρ c).1) hu hp hN hCubeLePrime hy i' (fun _ => G) (fun _ => hG)
  have hEvalResidue : ev (PrimeFieldClosure p) (defectDepth ι κ φ n s) (integerWittPoint p (PrimeFieldClosure p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (stageExponent2 k s (i' + 1) N), embedBase (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [eval_rename_of_modEq p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hGSpec
  obtain ⟨-, ok, short, -⟩ := LatticeRealization.rule_bounds_of_valid _
      ((discrete_rule_system_validity ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := additionLawsExistIff.lower (.inr (.inl i')) (stageSlots κ i') _ (stageExpression κ n x i') _
      ⟨_, Validity.unit_mem_stageSet i'⟩
    (vertexWeight_stage_bounds (ι := ι) (B := PrimeDefectBounds.tupleGridBound ι n s k) he i').1 ok short hEvalResidue fun R
        hR => hCombined R
      (weightBelow_to_indicator_and_unit p _ (stageSlots (ι := ι) (φ := φ) κ i') hNPos.le
          (three.trans (theta_le_stageMargin hL.pos _)) hR).1
      (weightBelow_to_indicator_and_unit p _ (stageSlots (ι := ι) (φ := φ) κ i') hNPos.le
          (three.trans (theta_le_tailThreshold k s _)) hR).2
  exact low.not_gt (grid_extension_length_estimate span hL hk hn hρ hu hp hNPos hy he importedHeightGapProof
      attachUnit additionLawsExistIff hDp hGap2 hR i')

theorem null_vanishing_of_tuple_witnesses (span : FiltrationTransfer) {J₀ J₁ Q : ℕ} (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * Size2.sz k ≤ J₁) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : SizeConditions ι κ φ n s k) (he : 0 ≤ e)
    (importedHeightGapProof : (2 * s + 8) * e ≤ baseMargin k s) (attachUnit :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / baseMargin k s) ≤ Size2.sz k)
    (hF : ∀ x : ParameterTuple ι φ s k, (tupleRuleSystem ι κ φ n s k x).WellFormed →
        (∀ l, (tupleRuleSystem ι κ φ n s k x).τ l ≤ 1) →
      rulesWeightAdmissible (tupleRuleSystem ι κ φ n s k x) (vertexWeight e) e →
          goodPrimeLength (tupleRuleSystem ι κ φ n s k x) (vertexWeight e) e J₀ Q) :
    coordinateVanishingCriterion ι κ φ n s k J₁ ((Q + 1) * Size2.sz k) := by
  intro J pl w g τ γ M hJ₁ hτ hGamma hM hSystem
  have hJZeroLe : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have hSuccQMulSizeLeJ : (((Q + 1) * Size2.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := discrete_rule_system_validity ι κ φ n s k hι hκ hφ hn hnk hL
  have hOneLeSize : 1 ≤ Size2.sz k := le_trans hOneLeK hk.le
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hOneLeSize) hSuccQMulSizeLeJ
  obtain ⟨x, hA, hG, -⟩ := parameter_tuple_existence ι φ s k hι hφ hOneLeK hs g τ γ
      (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hGamma j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hGamma j hj).1 f).2.2.2]⟩, (hGamma j hj).2.2.1,
          (hGamma j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((tupleRuleSystem ι κ φ n s k x).k : ℝ) * J :=
    hSystem.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  obtain ⟨q, hq, hMBound, hTwoLe, hBoundSpec⟩ := hF x (hwf x) (tuple_system_weight_bound ι κ φ n s k x hOneLeK)
      (stage_weights_admissible hOneLeK he importedHeightGapProof x) J hJZeroLe M hM hM'
  refine ⟨q, hq, hMBound, hTwoLe, ?_⟩
  intro y ex ρ hy2 hρ hRhoSpec
  obtain ⟨p, hp, N, hNotDvdProduct, hkp, hkLe, hCubeLePrime, hPrimeSpec⟩ := hBoundSpec _ _
    (tuple_data_admissibility polynomial_evaluation_height_bound ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x hSuccQMulSizeLeJ hτ
      (fun j hj => ⟨(hGamma j hj).1, (hGamma j hj).2.1⟩) hMBound hy2 (fun i => (hρ i).1) hRhoSpec hA)
  refine ⟨p, hp, hNotDvdProduct, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hNotDvdProduct (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hRepSpec⟩ := PointLifting.liftCongr_lifted_point_data ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) hRhoSpec hz
  obtain ⟨len, additionLawsExistIff, rules⟩ := hPrimeSpec _ hrep
  exact null_vanishing_of_length_certificate span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, hRepSpec c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact hOneLeK) hkp hkLe hCubeLePrime
        (fun _ _ => Int.ModEq.refl _) he importedHeightGapProof attachUnit additionLawsExistIff
    (dq := fun i f => integerLogHeight (w i f) / J) (fun _ _ => rfl) hG rules hA

end

theorem scaled_input_error_le_theta {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (inputScale s k : ℝ)) ≤
    baseMargin k s := by
  have q := quartic_sum_le_shifted_fourth k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ inputScale s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k +
          2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [inputScale, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [baseMargin_eq_scale_mul_ratio k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold inputScale; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem combined_error_le_geometric {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / baseMargin k s) ≤
        AbcCriteria.amplificationFactor a s n k := by
  have q := quartic_sum_le_shifted_fourth k
  have hX := theta_denominator_le_power (s := s) hk le_rfl
  rw [baseMargin_eq_scale_mul_ratio k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤
      AbcCriteria.amplificationFactor a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize AbcCriteria.amplificationFactor a s n k = R at h
  exact_mod_cast h

theorem null_vanishing_of_length_witnesses (hS : PolynomialElimination.GridExtension PolynomialElimination.gridBound) (ι κ φ : Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k) (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * AbcCriteria.amplificationFactor a s n k ≤ J₁)
    (hF : ∀ (T : RuleSystem) (grading_rep : T.V → ℝ), T.n = n → T.k =
        AbcCriteria.amplificationFactor a s n k → T.WellFormed →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2 * s + 3) * a → 4 ≤ inputScale s k →
      rulesWeightAdmissible T grading_rep (1 / inputScale s k) → goodPrimeLength T grading_rep (1 / inputScale s k) J₀ Q) :
    coordinateVanishingCriterion ι κ φ n s k J₁ ((Q + 1) * AbcCriteria.amplificationFactor a s n
        k) := by
  letI := amplifiedSize a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have hSystemSpec : SizeConditions ι κ φ n s k :=
    sizeConditions_of_power hι hκ hφ ha hak hn hnk hs
        (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (PolynomialElimination.gridBound (Fintype.card ι) n (gridMultiplier k s))
          (dimensionDepthBound (Fintype.card ι) n (gridMultiplier k s)))
  have four : 4 ≤ inputScale s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine null_vanishing_of_tuple_witnesses (amplified_polynomial_evaluation a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk hSystemSpec
    (by positivity) (scaled_input_error_le_theta hk hs) (combined_error_le_geometric hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (PrimeDefects ι κ φ s) ≤ _
  exact card_primeDefects_le hι hκ hφ ha

theorem local_polynomial_bound : lengthToSelectionReduction := fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
  null_vanishing_of_length_witnesses hS ι κ φ hι hκ hφ ha hak hn hnk hs
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
    fun T grading_rep hTPow hT wf hτ hc hE sp => by simpa only [hTPow, hT] using hF T grading_rep _ _ wf hτ hc hE sp

end ArithBounds.DiscreteRules
