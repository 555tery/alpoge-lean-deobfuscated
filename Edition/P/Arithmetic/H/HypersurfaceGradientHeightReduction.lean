/- Reading edition
Encodes a homogeneous hypersurface point as a one-relation system with an explicit tangent
vector, then reduces gradient height bounds to quotient minor bounds via height recursion
inequalities.
-/

import P.Arithmetic.M.MinorBoundQuotientStatements
import P.Vojta.H.HomogenizationAndShiftedRatioFrames

noncomputable section
namespace ArithmeticCore.PointBounds2
open NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open ArithmeticCore.V.CenteredGaussianCombinations HeightFunctions
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open System
open ArithmeticCore.V.FourPointHypotheses.NormalizedRatioFrames
open Fintype (card)

private def optionToSum {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem optionToSum_injective {n : ℕ} : Function.Injective (optionToSum (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [optionToSum]

private def optionToSumPoint {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem optionToSumPoint_comp_chart {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    optionToSumPoint y ∘ optionToSum = y := by
  funext o
  cases o <;> rfl

private theorem logHeight_optionToSumPoint {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (optionToSumPoint y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : optionToSumPoint y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← optionToSumPoint_comp_chart y]
    exact logHeight_comp_le _ _

private theorem isWeightedHomogeneous_unit_iff {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def hypersurfaceSystem {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename optionToSum Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (isWeightedHomogeneous_unit_iff _ _).mpr hΦ.rename_isHomogeneous⟩

private def augmentedRow {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def columnSelector {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem det_augmentedRow_eq {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => augmentedRow w s (columnSelector o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => augmentedRow w s (columnSelector none t)) = 1 := by
      ext s t; simp [augmentedRow, columnSelector, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => augmentedRow w s' (columnSelector (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [augmentedRow, columnSelector, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [augmentedRow, columnSelector, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem hypersurface_satisfies_stage {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (hypersurfaceSystem Φ hΦ).satisfiesStageHypotheses (optionToSumPoint y)
      (augmentedRow fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have hPderivRename : ∀ o, aeval (optionToSumPoint y) (pderiv (optionToSum o) (rename optionToSum Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename optionToSum_injective, aeval_rename, optionToSumPoint_comp_chart]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (optionToSumPoint y) (rename optionToSum Φ) = 0
    rw [aeval_rename, optionToSumPoint_comp_chart, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (optionToSumPoint y) (pderiv (Sum.inr ()) (rename optionToSum Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (hPderivRename none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, augmentedRow _ s l *
      aeval (optionToSumPoint y) (pderiv l (rename optionToSum Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [augmentedRow, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = optionToSum (some s) from rfl, hPderivRename,
      show (Sum.inr default : Fin n ⊕ Unit) = optionToSum none from rfl, hPderivRename]
    field_simp
    ring

private theorem logHeight_one_neg_one_eq_zero {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem aeval_smul_of_homogeneous6 {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem heightRecursion_nonneg (additionLawsExistIff : heightScaleProperties) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ parameterBound4 B F := by
  obtain ⟨h1, h2, -⟩ := (additionLawsExistIff F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem heightRecursion_add_le (additionLawsExistIff : heightScaleProperties) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : parameterBound4 A F + B ≤ parameterBound4 (A + B + 1) F := by
  obtain ⟨hA1, hA, hASpec⟩ := (additionLawsExistIff F).2 A
  obtain ⟨hCBase, hC, -⟩ := (additionLawsExistIff F).2 (A + B + 1)
  have hmono := hASpec (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * logDegreeDiscScale A F ≤ A * logDegreeDiscScale (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * logDegreeDiscScale (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hCBase (by positivity)
  nlinarith

theorem gradient_reduction_holds : gradientHeightFromTangentBounds := by
  intro additionLawsExistIff E G hG hStep quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      Bounded2 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * parameterBound4 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have hLogHeightNonneg2 := logHeight_nonneg x
  have hFinrankMulNonneg : (0 : ℝ) ≤ finrank ℚ F * parameterBound4 (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (heightRecursion_nonneg additionLawsExistIff _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at hFinrankMulNonneg ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, bounded_X (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have htNeZero : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, aeval_smul_of_homogeneous6 hΦ, hx, mul_zero]
  have hPderivScale : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    aeval_smul_of_homogeneous6 hΦ.pderiv t x
  have hPderivNoneNeZero : aeval y (pderiv none Φ) ≠ 0 := by
    rw [hPderivScale]
    exact mul_ne_zero (pow_ne_zero _ htNeZero) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero htNeZero (hz s)
  have hPderivHeightEq : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [hPderivScale, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ htNeZero)]
  have hLogHeightYEq : logHeight y = logHeight x := logHeight_smul_eq_logHeight x htNeZero
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := hypersurfaceSystem Φ hΦ with hS
  set x' := optionToSumPoint y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.IsCompatibleLead lead := fun _ => rfl
  have hyp : S.satisfiesStageHypotheses x' (augmentedRow w) := hypersurface_satisfies_stage hΦ y hyΦ hPderivNoneNeZero
  have hN : S.isNormalized lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have hCardSumEq : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', hab⟩ := hStep S lead hl F x' (augmentedRow w) hyp hN
  have hPderivHeightLe : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.restrictedTuple (augmentedRow w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => augmentedRow w s (columnSelector o t)).det) := by
      funext o
      cases o with
      | none => simp [det_augmentedRow_eq, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, det_augmentedRow_eq, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ hPderivNoneNeZero]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_one_neg_one_eq_zero, zero_add]
    exact logHeight_comp_le (fun o => (⟨columnSelector o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.restrictedTuple (augmentedRow w))
  have hBetaHeightEq : ∀ β', blockLogHeight S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have hCoordHeightLe : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have hLogHeightEq : logHeight x' = logHeight x := (logHeight_optionToSumPoint y).trans hLogHeightYEq
  set e := splitLeadEquiv S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.GridBoundary lead ⊕ (LeadIndices S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hCardSumEq]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, Bounded2 (2 ^ 2 ^ g') (normalizedEquations S lead i) := by
    rintro (s | i)
    · exact bounded_X_sub_one Nat.one_le_two_pow _
    · exact bounded_rename_of_injective5 e.injective (bounded_rename_of_injective5 optionToSum_injective (bounded_mono33 hb hgg))
  rcases quot g' (S.GridBoundary lead) (LeadIndices S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (normalizedEquations S lead) (shiftedRatioNumerator2 e x') (shiftedRatioDenominator e x') hcard hρ (bounded_shifted_ratio_polynomials hg2 e x') F
    (x' ∘ e.symm) (fun s => augmentedRow w s.1 ∘ e.symm) (shiftedRatio2 x')
    (shiftedRatioDerivative2 x' fun s => augmentedRow w s.1)
    (tangent_normalizedEquations S lead x' (augmentedRow w) hyp hN) (shifted_ratio_eval_identity e x')
    (fun s => shifted_ratio_derivative_identity2 e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, hHProp, hHBound, hHSpec⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have hPAtS := homogenizeAt_is_homogeneous s₀ P
    refine ⟨bivariateLift s₀ P, P.totalDegree,
      homogenizeAt_rename_ne_zero s₀ (fun s hs h => hs h.symm) hHProp, hPAtS, ?_, ?_⟩
    · refine ⟨hPAtS.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (hHBound.1.trans hE)), ?_⟩
      exact (coeff_abs_sum_homogenizeAt_le s₀ P).trans
        ((coeff_abs_sum_rename_of_injective Subtype.val_injective H').le.trans
          (hHBound.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (bivariateLift s₀ P) = 0 := by
        rw [aeval_homogenizeAt_of_eq_one s₀ P _ hy1, hP, aeval_rename]
        have hYCompEq : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (splitLeadEquiv_symm_boundary S lead s)).symm
        rw [hYCompEq]
        exact hHSpec
      have hScaleProp := aeval_smul_of_homogeneous6 hPAtS t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at hScaleProp
      exact (mul_eq_zero.mp hScaleProp.symm).resolve_left (pow_ne_zero _ htNeZero)
  · right
    let idx : S.Frame → S.GridBoundary lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have hLeadBound : placeLogSum (S.frameLogJacobian lead x' (augmentedRow w)) (S.frameRatio2 lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * parameterBound4 (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => hCoordHeightLe l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, hCardSumEq, nsmul_eq_mul]
            push_cast
            ring
    have hLogHeightNonneg : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ hLogHeightNonneg
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hSumHeights : ∑ s, blockLogHeight S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [hBetaHeightEq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have hCardBound : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [hCardSumEq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have hDegreeBound : (finrank ℚ F : ℝ) * parameterBound4 (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * parameterBound4 (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (heightRecursion_add_le additionLawsExistIff (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [hPderivHeightEq]
    rw [hSumHeights, hLogHeightEq] at hab
    rw [hLogHeightEq] at hε
    linarith

end ArithmeticCore.PointBounds2
