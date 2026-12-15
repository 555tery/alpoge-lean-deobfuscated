/- Reading edition
Defines prime lattice approximation and derives it from standard scale hypotheses or a
canonical frame reduction for expression lists with bounded total atom count.
-/

import P.Arithmetic.I.InfiniteDepthScalingConclusion

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta ArithmeticCore.E.InfiniteDepthScaling
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount atomCount_map)

open LiftedConstraints in
def GoodPrimeFilter (T : RuleSystem) (s : CoordinateModels.InfiniteDepthScaling) (m Q : ℕ) (J : ℝ) (𝒲 : List (LatticeExpression (FieldInequalityAt T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ArithmeticCore.E.AdmissibleCoordinates T Q J q y e →
    ∃ L : LatticeModel2 T s m (fun v l => ArithmeticCore.integerLogHeight (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeCoordinates.ResidueClosureModel p) (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ)
          (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) ∧
          PrimeCoordinates.Uniform2 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, ArithmeticCore.E.scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.approximatesStageValues T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : ArithmeticModel} {d : DegreeTheory A} {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m Q' : ℕ} {𝒲 : List (LatticeExpression (LiftedConstraints.FieldInequalityAt T))}

theorem primeFilter_of_std (K : ValueContext d T.n) (hK : K.Std) (hT : LiftedConstraints.satisfiesStageHypotheses T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m)) (hsum : (𝒲.map atomCount).sum ≤ 35 * m ^ 3) :
    GoodPrimeFilter T s m Q' K.J 𝒲 := by
  have bounded_filtration_laws : UniversalFiltrationBounds := slope_one_ingredients.bounded_filtration_laws infinite_depth_scaling_laws
  have valueRep : UniversalLocalFactorNetworkLaws := slope_one_ingredients.valueRep infinite_depth_scaling_laws bounded_filtration_laws
  have auxiliaryInput : gradedFamilyOfGeodesicProfile := slope_one_ingredients.auxiliaryInput infinite_depth_scaling_laws
  have orderBound3 : representationMetricEstimates := slope_one_ingredients.orderBound3 infinite_depth_scaling_laws bounded_filtration_laws
  have sideInput : coordinateShearRenamingExistence := slope_one_ingredients.sideInput infinite_depth_scaling_laws
  have stepInput : coordinateShearInvariance := slope_one_ingredients.stepInput infinite_depth_scaling_laws
  have contractionLaws : pairedWeightShearInvariance := slope_one_ingredients.contractionLaws infinite_depth_scaling_laws stepInput
  have contraction3 : singleStepContractionLaws := slope_one_ingredients.contraction3 infinite_depth_scaling_laws
  have integralRep2 : IntegralRepresentation := slope_one_ingredients.integralRep2 infinite_depth_scaling_laws valueRep auxiliaryInput orderBound3
  have upperBound : upperLengthBound := slope_one_ingredients.upperBound infinite_depth_scaling_laws
  have initialData10 : localLiouvilleInequality := slope_one_ingredients.initialData10 infinite_depth_scaling_laws
  have chainIndexLaws : layeredChainIndexLaws := slope_one_ingredients.chainIndexLaws infinite_depth_scaling_laws
  have projection3 : layeredChainShearLaws := slope_one_ingredients.projection3 infinite_depth_scaling_laws chainIndexLaws
  have layeredWeight : layeredWeightEstimates := slope_one_ingredients.layeredWeight infinite_depth_scaling_laws chainIndexLaws
  have firstStep : supportedWeightExtensionBound := slope_one_ingredients.firstStep infinite_depth_scaling_laws chainIndexLaws layeredWeight
  have productExpansion : boundedProductExpansionExistence := slope_one_ingredients.productExpansion infinite_depth_scaling_laws chainIndexLaws valueRep
  have uniform_integral_group_laws : ExistsGrowthPrimeAvoidingDivisor := slope_one_ingredients.uniform_integral_group_laws infinite_depth_scaling_laws chainIndexLaws bounded_filtration_laws integralRep2
  have layeredContraction : LayeredContractionConclusion := slope_one_ingredients.layeredContraction infinite_depth_scaling_laws chainIndexLaws contraction3
  have chainContraction : ForwardChainAndDisplacementOfGrowth := slope_one_ingredients.chainContraction infinite_depth_scaling_laws chainIndexLaws layeredWeight valueRep auxiliaryInput orderBound3 contraction3 layeredContraction
  have degreeBound26 : RenamedShearBound := slope_one_ingredients.degreeBound26 infinite_depth_scaling_laws chainIndexLaws projection3 auxiliaryInput
  have towerHeight : NegLocalValueFunctionalBoundsOfGrowth := slope_one_ingredients.towerHeight infinite_depth_scaling_laws chainContraction
  have towerEstimate : LocalValueUpperBoundOfGrowth := slope_one_ingredients.towerEstimate infinite_depth_scaling_laws bounded_filtration_laws chainContraction degreeBound26 towerHeight
  have weightedLowerBound : expansionWeightedLowerBound := slope_one_ingredients.weightedLowerBound infinite_depth_scaling_laws chainIndexLaws layeredWeight firstStep valueRep auxiliaryInput orderBound3
  have frameBound : smallShearDisplacementExistence := slope_one_ingredients.frameBound infinite_depth_scaling_laws chainIndexLaws projection3 sideInput chainContraction
  have towerComparison : towerPointComparisonBounds := slope_one_ingredients.towerComparison infinite_depth_scaling_laws chainIndexLaws layeredWeight valueRep auxiliaryInput orderBound3
  have shearDisplacement : towerPointShearDisplacementBound := slope_one_ingredients.shearDisplacement infinite_depth_scaling_laws chainIndexLaws valueRep auxiliaryInput orderBound3 stepInput
  have independence2 : exponentBoundsAndShearRenamings := slope_one_ingredients.independence2 infinite_depth_scaling_laws chainIndexLaws projection3 sideInput
  have independentInput : nearFixedUnderInverseRenaming := slope_one_ingredients.independentInput infinite_depth_scaling_laws
  have pairedProcess2 : ScaledShearNondegeneracyAndTranslation := slope_one_ingredients.pairedProcess2 infinite_depth_scaling_laws
  have stabilizerLaws2 : reductionStabilizerLaws := slope_one_ingredients.stabilizerLaws2 infinite_depth_scaling_laws pairedProcess2
  have degreeLower : weightedDegreeLowerBound := slope_one_ingredients.degreeLower infinite_depth_scaling_laws chainIndexLaws layeredWeight bounded_filtration_laws valueRep auxiliaryInput orderBound3
  have uniformInput : existsStepWithValueLowerBound := slope_one_ingredients.uniformInput infinite_depth_scaling_laws bounded_filtration_laws valueRep
  have frameExistence3 : frameEvaluationExistence := slope_one_ingredients.frameExistence3 infinite_depth_scaling_laws chainIndexLaws layeredWeight valueRep auxiliaryInput orderBound3 bounded_filtration_laws uniformInput
  have scaledReduction2 : scaledStepReductionEstimate := slope_one_ingredients.scaledReduction2 infinite_depth_scaling_laws layeredWeight bounded_filtration_laws pairedProcess2
  have jointInput : reductionApproximationLatticeLaws := slope_one_ingredients.jointInput infinite_depth_scaling_laws
  have localLattice2 : LocalApproximationLatticeLaws := slope_one_ingredients.localLattice2 infinite_depth_scaling_laws chainIndexLaws auxiliaryInput jointInput
  have frameEvaluation : frameEvaluationReductionEstimates := slope_one_ingredients.frameEvaluation infinite_depth_scaling_laws valueRep contractionLaws scaledReduction2 jointInput
  have renamingControl : RenamingControl := slope_one_ingredients.renamingControl infinite_depth_scaling_laws stabilizerLaws2 localLattice2 frameEvaluation
  have towerBound8 : expressionValueGramUpperBound := slope_one_ingredients.towerBound8 infinite_depth_scaling_laws bounded_filtration_laws valueRep renamingControl upperBound
  have corner : RectangleThreshold := slope_one_ingredients.corner infinite_depth_scaling_laws chainIndexLaws valueRep auxiliaryInput orderBound3
  have pairComparison : BoundedExpressionReduction := slope_one_ingredients.pairComparison infinite_depth_scaling_laws bounded_filtration_laws independentInput renamingControl
  have stageLowerBound : stageValueLowerBound := slope_one_ingredients.stageLowerBound infinite_depth_scaling_laws localLattice2 frameEvaluation
  have congruence : UniformityBounds := slope_one_ingredients.congruence infinite_depth_scaling_laws chainIndexLaws layeredWeight bounded_filtration_laws valueRep contractionLaws degreeLower scaledReduction2 localLattice2 frameEvaluation
  have liouville : Liouville := slope_one_ingredients.liouville infinite_depth_scaling_laws chainIndexLaws valueRep contractionLaws auxiliaryInput orderBound3 initialData10 renamingControl towerBound8 corner
  have reduction : FrobeniusPointReduction := slope_one_ingredients.reduction infinite_depth_scaling_laws chainIndexLaws auxiliaryInput localLattice2 frameEvaluation
  have atomBound : ExpressionAtomBound := slope_one_ingredients.atomBound infinite_depth_scaling_laws
  have evaluationInput : EvaluationInput := slope_one_ingredients.evaluationInput infinite_depth_scaling_laws
  have pairedConsequence : BoundedCoreSlope := slope_one_ingredients.pairedConsequence infinite_depth_scaling_laws atomBound evaluationInput
  have hCombined : primeFrameExistenceAvoidingDivisors := combine_scaling_components chainIndexLaws productExpansion uniform_integral_group_laws chainContraction towerEstimate weightedLowerBound
    frameBound towerComparison shearDisplacement independence2
  have hN : K.Admissible6 := hK.num
  obtain ⟨seq, hlen, -⟩ := atomBound T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.hOneLeMulN2
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeQ : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM hMBound
  have hAbsMLe : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (abs_le_exp_of_integerLogHeight_le hMBound).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeQ) hN.j_pos.le))
  obtain ⟨a, haM, hAProp⟩ := hCombined K T.dep T.τ hK seq (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hAbsMLe
  refine ⟨a.q, a.q.2, haM, (hN.joinShiftedUnit a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := evaluationInput T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := frameExistence3 a hK seq
  have hRulesValid : ∀ r ∈ T.rules, a.HasAlmostFixedWeightedPoint r.ω := fun r hr =>
    hAProp r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := pairedConsequence T a V s m Q' y e hN hT hQ hQ' hy hRulesValid (pairComparison a hN seq V)
    (stageLowerBound a hN seq V) (congruence a hK seq V) (liouville a hN seq V)
  refine ⟨L, ?_⟩
  let g : LiftedConstraints.FieldInequalityAt T → G.StageDatum T.dep (T.ι → ℤ) :=
    G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T => rescaledVector a.q a.SubmodulesInCoordinateSpan y e v.1
  have hValid : ∀ x ∈ 𝒲.map (fun x => x.map g), x.everyAtom a.withinBounds := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact LatticeExpression.everyAtom.compose_sum (q := fun i => a.withinBounds (g i)) (fun i hi => (LatticeExpression.everyAtom_atom _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have hAtomCount2 : ((𝒲.map fun x => x.map g).map atomCount).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (atomCount ∘ fun x : LatticeExpression (LiftedConstraints.FieldInequalityAt T) => x.map g) = atomCount := funext fun x => atomCount_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPBound, hPrimeBound, hTwoPLe, E', hEPrime, hReductionBound⟩ :=
    reduction a hN seq V (𝒲.map fun x => x.map g) M hValid hAtomCount2 hM hAbsMLe
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => hPrimeBound (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sig_bounds_in_terms_of_lam
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E',
    ?_, ?_, (pairedProcess2 ((P : ℕ) ^ T.n) a.q a.SubmodulesInCoordinateSpan 0 E' hunit).1 hEPrime, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact hPrimeBound (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact hTwoPLe h
  · rw [hN.sig_sq_eq_kappa_prime]
    exact K.S.exact P hPBound
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeQ
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.hundred_mul_q_pow_le_of_lt_real (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.logEventually
    linarith [hσ.1, hN.qpow_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.eventually_lam_pos]) 3
      _ ≤ _ := (hN.joinShiftedUnit P hPBound).1
  · intro y' hy'
    have hfr : ∀ v, G.survives T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E') =
        linear_theta_comparison a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v) E' := fun v =>
      (pairedProcess2 ((P : ℕ) ^ T.n) a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v) E' hunit).2 _ fun l =>
        zmod_pow_mul_eq (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have hQEq : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have hOneLeM6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.prime_pow_real_pos 4) (by positivity), hQEq]
      have hPowExpand : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [hPowExpand]
      nlinarith [mul_le_mul_of_nonneg_left hOneLeM6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := hReductionBound _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomCount_map] at h1
    have h2 : (x.map g).eval (fun i => a.exponent_arith_bound i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.stageSubspace (K.S.ζ' P) (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E') K.sig) := by
      rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2]
      congr 1
      funext i
      show (K.S.ζ' P (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.survives T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem primeFilter_of_frameReduction {S : FrobeniusData d T.n} {b C : ℕ} {J t : ℝ} (pre : FrameReduction S b C J t (100 * m ^ 3))
    (hT : LiftedConstraints.satisfiesStageHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m))
    (hsum : (𝒲.map atomCount).sum ≤ 35 * m ^ 3) : GoodPrimeFilter T s m Q' J 𝒲 :=
  have bounds2 : FrameReductionEstimates := slope_one_ingredients.frameReduction2 infinite_depth_scaling_laws
  have composed_coordinate_bound_le_ack : frameNumericalBounds := slope_one_ingredients.stepTwo infinite_depth_scaling_laws bounds2
  primeFilter_of_std (frameValueContext S b J t (100 * m ^ 3)) ⟨composed_coordinate_bound_le_ack _ _ _ _ _ _ pre, slope_one_ingredients.stepThree infinite_depth_scaling_laws bounds2 composed_coordinate_bound_le_ack _ _ _ _ _ _ pre,
    slope_one_ingredients.stepFour infinite_depth_scaling_laws bounds2 composed_coordinate_bound_le_ack _ _ _ _ _ _ pre, slope_one_ingredients.stepFive infinite_depth_scaling_laws bounds2 composed_coordinate_bound_le_ack _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end ArithmeticCore.PrimeBounds
