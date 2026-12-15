/- Reading edition
Combines box estimates, a field hypothesis and a prior effective bound to obtain a
restricted height statement after four growth lifts.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Consequences.I.InvolutiveDerivativeKernelClosure
public import P.Consequences.N.NonexceptionalRegularSubsystem
public import P.Consequences.N.NonvanishingUnderSpecialisation
public import P.Consequences.H.HeightOfRegularIsolatedSolutions
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
public import P.Consequences.F.FormalLiftsOfRegularPolynomialSystems
public import P.Consequences.T.TangentSystemsFromRegularPowerSeries
public import P.Consequences.B.BoundedInitialRegularChart
public import P.Consequences.S.SimpleRootPowerSeriesRigidity
public import P.Consequences.E.EvaluationAfterParameterSpecialization
public import P.Consequences.N.NonzeroMinorOfSpanningRows
public import P.Consequences.I.IteratedGrowthBoundsForElimination
public import P.Consequences.D.DiscriminantHeightBoundFromTangentMinors
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections
public import P.Consequences.P.ProjectiveScalingOfBoundaryCounts
public import P.Consequences.R.RationalDerivationsAndLogFormIdentities
public import P.Consequences.T.TangentMinorBoundaryHeightEstimate
public import P.Consequences.L.LiftIterateAndBoundaryCount
public import P.Consequences.I.InvolutiveKernelHeightTailCriterion

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial GeneratedCotangent2

section Helpers

private theorem le_iterate_elimination_step (w : ℕ → ℕ) (j m : ℕ) : m ≤ (Vojta.eliminationStep w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem restricted_height_bound_of_estimates : LogCotangent2.EffectiveEstimatesToHeightBound := by
  classical
  intro G G' hIndexJ hEstimates hELe6 hFApplied g k _ _ θ r Index3 _ ρ hhom ω homogeneous_eq_span_variable_pow
      hω hD F _ _ _ z hRhoBound17 hint hns
  have hDAux2 := hD.Interface
  have hGrowth9 : ArithmeticCore.V.Vojta.Good G := hIndexJ.1
  have hL : ArithmeticCore.V.Vojta.Size2.BoxEstimates G := hEstimates G fun _ => le_rfl
  have hGSize := hL.norm
  have hSolves := hL.simple_root_condition
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_abs_discr_nonneg15 F]
  obtain ⟨o, hLambdaEmpty, ho⟩ := hint
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have hNormalized2 : z' o = 1 := by simp [hz', hc, ho]
  have hH3 : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hbc : ω.boundaryCount2 z = ω.boundaryCount2 z' := (ω.boundaryCount_smul z hc0).symm
  have hRootShift : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := hhom i
    have h := he.aeval_const_mul c z
    rw [hRhoBound17 i, mul_zero] at h
    rw [← h]
    congr 1
  have hNonsingular2 : ¬ ω.HasFullRankDifferentialModel fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← ω.heightLeftTail_smul_iff _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, hPolySpec4, hB₀, hPolyNorm, hPolyDeg2, hP⟩ := exists_bounded_initial_regular_system hDAux2 F z' o hNormalized2
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have hNoneNotMem : none ∉ T₀ := by simp [hT₀]
  have hSomeNotMem2 : some o ∉ T₀ := by simp [hT₀]
  have hCardLe42 : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, residueMap, hj, hSubset23, hxs, hbs, hRhoAux5, hex⟩ :=
    Vojta.exists_nonexceptional_regular_system hPolySpec4 (fun i _ => hB₀ i) (Vojta.combinedBoxGrowthBound G)
  set m := (Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G))^[j] (Vojta.squareOfSizeAddTwo g)
  have hLogEq : r + 1 ≤ g := hDAux2.r_succ_le_size
  have hExpFactor : Vojta.squareOfSizeAddTwo g ≤ m := le_iterate_elimination_step _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold Vojta.squareOfSizeAddTwo; nlinarith) hExpFactor
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := iterated_elimination_le_lifted_growth hIndexJ g (finrank ℚ F) j (by omega)
  have hNotMem22 : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (hSubset23 h)
  have hExpNegEtaLtOne : ¬ ArithmeticCore.V.Vojta.Exceptional2 (G (Vojta.boxParameterBound G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold Vojta.combinedBoxGrowthBound; omega))
  have hExact2 :
      ¬ ArithmeticCore.V.Vojta.Exceptional2 (G (max (Vojta.shiftedPowerTower m) (G (Vojta.shiftedPowerTower m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold Vojta.combinedBoxGrowthBound; omega))
  rw [hH3, hbc]
  have hAux11 : 0 ≤ (G' g : ℝ) * ω.boundaryCount2 z' :=
    mul_nonneg (Nat.cast_nonneg _) (ω.boundaryCount_nonneg z')
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := Vojta.logHeight_le_of_regular_system_empty hSolves hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have hEstimate20 : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        ArithmeticCore.V.Vojta.growthValue G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (ArithmeticCore.V.Vojta.growthValue G' g (finrank ℚ F) : ℝ) := by exact_mod_cast hEstimate20
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
      _ ≤ _ := le_add_of_nonneg_left hAux11
  obtain ⟨w, hw0, hTEstimate, hw⟩ := exists_formal_lift_of_regular_system T residueMap x hxs
  have hwAux11 : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := eq_constant_of_simple_root (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (hNotMem22 none hNoneNotMem)
      rw [hRhoAux5 none hNoneNotMem, hPolyDeg2, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (hNotMem22 _ hSomeNotMem2)
    rw [hRhoAux5 _ hSomeNotMem2, hPolyNorm, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, hRestrictionAux3, hind⟩ := formal_lift_specialises_and_independent T residueMap x w hw0 hTEstimate hw
  have hWNone : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [hwAux11]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      ArithmeticCore.V.Vojta.Bounded2 (Vojta.shiftedPowerTower m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh hNonzero
    refine Vojta.aeval_ne_zero_of_specialises hGSize hSolves hELe6 hxs
      (fun i hi => (hbs i hi).mono (Vojta.le_shifted_power_tower m)) (hcard.trans (Vojta.le_shifted_power_tower m)) _
      hspec ?_ ?_ hExact2 h hh ?_
    · convert hRestrictionAux3 <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert hNonzero <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [hWNone]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, hZAux14, hXiCoords, hZEval⟩ :=
    exists_tangent_system_of_series (k := k) T residueMap x hxs w hw0 hTEstimate hw some o hwo hgen
  have hRoot12 : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, hqRho⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [aeval_eq_aeval_specialise θ q x rfl, hqRho]
      exact hRootShift i
    have hWNeZero : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra hNonzero
      exact hnew q (hq.mono (hgm.trans (Vojta.le_shifted_power_tower m))) hNonzero hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (specialise2 θ q) := by
          rw [comp_aeval_apply, hqRho]
          exact congrArg (fun y => aeval y (ρ i)) (funext hXiCoords)
      _ = 0 := by
          refine (aeval_eq_aeval_specialise θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) hWNone).symm.trans ?_
          convert hWNeZero <;> exact Subsingleton.elim _ _
  have hDataZ : ω.InChart2 Z.o Z.ξ := ⟨by rw [hZAux14]; exact hLambdaEmpty, Z.one, hRoot12⟩
  have hSpan := ω.tripleForm_span_eq_top homogeneous_eq_span_variable_pow Z hDataZ
  obtain ⟨I₀, hI₀⟩ := exists_det_ne_zero_of_span_eq_top _ hSpan
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.selectedRowDet (fun a i => Z.tripleForm ω.Interface a (Z.D i)) I / Z.selectedRowDet (fun a i =>
          Z.tripleForm ω.Interface a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := LogCotangent2.height_le_boundary_of_tangent_minors hGrowth9 hL hFApplied ω hD z' o hNormalized2
      hLambdaEmpty T residueMap x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 hTEstimate hw hwAux11 Z e ν
      hZAux14 hXiCoords hZEval hRoot12 I₀ hI₀ hnew halg hExpNegEtaLtOne
    have hFactor : (cotangentGrowthBound G m : ℝ) ≤ G' g := by exact_mod_cast iterate_bound_le_lift hIndexJ g j (by omega)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right hFactor (ω.boundaryCount_nonneg z'))
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact_mod_cast hN1
  · exact absurd (importedLogForms.heightLeftTail_of_involutive_kernel involutive_kernel_closure ω hω hDAux2
      z' o hNormalized2 hLambdaEmpty T residueMap x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 hTEstimate hw hwAux11
      Z e ν hZAux14 hXiCoords hZEval hRoot12 I₀ hI₀ hnew halg) hNonsingular2

end ArithmeticResults.LogCotangent2
