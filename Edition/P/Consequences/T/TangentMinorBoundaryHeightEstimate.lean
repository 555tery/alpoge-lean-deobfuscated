/- Reading edition
Combines polynomial box estimates and a tangent minor height bound to control projective
height by the boundary count and a field discriminant term.
-/

module
public import P.Consequences.C.CotangentGeneratorsOnEmptyLocus
public import P.Consequences.L.LiftIterateAndBoundaryCount
public import P.Consequences.G.GlobalHeightBoundForFormMinors
public import P.Consequences.A.AbsorptionOfCoupledHeightBounds
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
public import P.Consequences.I.ImplicitDerivativeDenominators
public import P.Consequences.T.TangentVectorsFromFormalDerivatives
public import P.Consequences.P.PowerSeriesMinorNumerators
public import P.Consequences.C.CoordinateHeightFromPolynomialValues
public import P.Consequences.H.HeightOfBoundedPolynomialRoots
public import P.Consequences.P.PowerSeriesEmbeddingOfTangentForms
public import P.Consequences.H.HeightInequalityArithmetic
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial GeneratedCotangent2

private theorem constantCoeff_aeval_mvPolynomial {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem height_le_boundary_of_tangent_minors {G : ℕ → ℕ} (hGrowth9 : ArithmeticCore.V.Vojta.Good G)
    (hEstimates : ArithmeticCore.V.Vojta.Size2.BoxEstimates G) (hFApplied : ArithmeticCore.V.Vojta.TangentMinorHeightBound G (ArithmeticCore.V.Vojta.growthValue G))
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {Index3 : Type} [Fintype Index3]
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}
    (ω : importedLogForms ρ) (hD : LogCotangent2.DataOfSize2 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (hzOne2 : z o = 1) (ho : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x) (m : ℕ)
    (hm : ∀ i ∉ T, ArithmeticCore.V.Vojta.Bounded2 m (polys5 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (indexedWittVariables : Fin (r + 1) → ι) (thetaParam : ι) (hxc : ∀ l, x (indexedWittVariables l) = z l) (hxSpec9 : x thetaParam = algebraMap k F θ)
    (hcov : ∀ i, i = thetaParam ∨ ∃ l, i = indexedWittVariables l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (hwAux11 : w thetaParam = algebraMap F (MvPowerSeries T F) (x thetaParam))
    (Z : NormalizedFunctionField k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hZAux14 : Z.o = o) (hEmbedXi : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l)))
    (hEmbedCompat : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (hRoot12 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.selectedRowDet (fun a i => Z.tripleForm ω.Interface a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, ArithmeticCore.V.Vojta.Bounded2 (Vojta.shiftedPowerTower m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (halg : (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.selectedRowDet (fun a i => Z.tripleForm ω.Interface a (Z.D i)) I /
        Z.selectedRowDet (fun a i => Z.tripleForm ω.Interface a (Z.D i)) I₀)) (Z.ξ l)))
    (hBelowFind : ¬ ArithmeticCore.V.Vojta.Exceptional2 (G (Vojta.boxParameterBound G m)) fun t : T => x t) :
    logHeight z ≤ cotangentGrowthBound G m * ω.boundaryCount2 z +
      Vojta.boxEstimateBound G (ArithmeticCore.V.Vojta.growthValue G) m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have hZeroTerm : aeval (fun l => w (indexedWittVariables l)) (ρ i) = 0 := by
      apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      rw [← GeneratedCotangent2.LocalHeightEstimates.embedding_aeval_eq Z e (fun l => w (indexedWittVariables l)) hEmbedXi,
        hRoot12, map_zero, map_zero]
    have h := congrArg MvPowerSeries.constantCoeff hZeroTerm
    rw [constantCoeff_aeval_mvPolynomial, map_zero] at h
    simpa only [hw0, hxc] using h
  have hr : r + 1 ≤ m := hD.Interface.r_succ_le_size.trans hgm
  have hGenusLe : ω.g ≤ m := hD.Interface.form_count_le.trans hgm
  have hm1 : 1 ≤ m := by omega
  have hn : Z.n ≤ m := by
    have hCardEq17 := Fintype.card_congr ν
    simp only [Fintype.card_fin, Fintype.card_coe] at hCardEq17
    have := Finset.card_le_univ T
    omega
  obtain ⟨leftKer, N, -, hN, hNonnegDiff, hDN⟩ :=
    GeneratedCotangent2.LocalHeightEstimates.exists_bounded_implicit_derivative T polys5 x hx m hm hcard w hShiftX3 hw
  obtain ⟨P, hP, hPe, hPx⟩ := GeneratedCotangent2.LocalHeightEstimates.exists_bounded_minor_numerators ω.Interface hD.Interface z o T x m hcard hgm indexedWittVariables thetaParam
    hxc hxSpec9 w hw0 hwAux11 Z e ν hZAux14 hEmbedXi hEmbedCompat leftKer N hN hDN
  set Φ := GeneratedCotangent2.LocalHeightEstimates.evaluatedCotangentMinor ω.Interface z o (GeneratedCotangent2.LocalHeightEstimates.formalTangentCoordinate w) indexedWittVariables ν with hΦ
  have hAevalNeZero : aeval w leftKer ≠ 0 := fun h => hNonnegDiff (by
    rw [← GeneratedCotangent2.LocalHeightEstimates.constant_coeff_aeval_int2 x w hw0, h, map_zero])
  have hGeneratedAux : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    refine mul_ne_zero ((map_ne_zero_iff e (RingHom.injective e.toRingHom)).2 hI₀)
      (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries T F) _)).2 hAevalNeZero
  have hP₀ : aeval x (P I₀) ≠ 0 :=
    hnew (P I₀) (hP I₀) (by rwa [← MvPolynomial.aeval_algebraMap_apply] at hGeneratedAux)
  have hPhiProp2 : Φ I₀ ≠ 0 := fun h => hP₀ (by rw [hPx I₀, h, mul_zero])
  have hfP : logHeight (fun I => aeval x (P I)) = logHeight Φ := by
    have : (fun I => aeval x (P I)) = aeval x leftKer ^ Z.n • Φ := by
      funext I
      rw [hPx I, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ hNonnegDiff)]
  have hCardBound5 : Fintype.card (Fin Z.n → Fin ω.g) ≤ Vojta.shiftedPowerTower m := by
    simpa [Fintype.card_fun] using GeneratedCotangent2.LocalHeightEstimates.pow_le_tower_of_le hGenusLe hn
  have hCoord := fun l => GeneratedCotangent2.LocalHeightEstimates.coordinate_height_le_eval_height hGrowth9 hEstimates ω.Interface z T polys5 x hx m hm
    hcard indexedWittVariables hxc w hw0 hShiftX3 hw Z e hEmbedXi I₀ hCardBound5 leftKer hNonnegDiff P hP hPe hI₀ hP₀ halg hBelowFind l
  obtain ⟨μ, hμ0, hSpan5, hRelBound4⟩ := hD.Interface.exists_bounded_int_relation2
  have hθ : logHeight₁ (algebraMap k F θ) ≤ 2 * ((m : ℝ) + 1) * finrank ℚ F := by
    have hThetaHeight2 : logHeight₁ (algebraMap k F θ) ≤ 2 * (g + 1) * finrank ℚ F := by
      refine GeneratedCotangent2.LocalHeightEstimates.log_height_le_of_bounded_root μ hμ0 hSpan5 _ ?_
      have := MvPolynomial.aeval_algebraMap_apply F (fun _ : Unit => θ) μ
      simp only [Function.comp_def] at this
      rw [this, hRelBound4, map_zero]
    have hgBound5 : (g : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hgm 1
    have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
    nlinarith
  have hframe := ArithmeticResults.LogCotangent2.LocalHeightEstimates.form_minor_height_of_tangent_bound hFApplied ω hD z o hzOne2 ho hz T polys5 x hx m hm hcard
    hgm indexedWittVariables thetaParam hxc hxSpec9 hcov (GeneratedCotangent2.LocalHeightEstimates.formalTangentCoordinate w)
    (GeneratedCotangent2.LocalHeightEstimates.formal_tangent_parameter_eq_delta x w hShiftX3)
    (fun s i hi => GeneratedCotangent2.LocalHeightEstimates.formal_tangent_jacobian_sum_eq_zero polys5 x w hw0 hw s i hi)
    (GeneratedCotangent2.LocalHeightEstimates.formal_tangent_at_projective_point z o hzOne2 x indexedWittVariables hxc w hw0 Z e hEmbedXi hRoot12) ν I₀ hPhiProp2 hBelowFind
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_abs_discr_nonneg15 F]
  have hsum :
      ∑ l, logHeight₁ (z l) ≤ m * (Vojta.tripleGrowthOfTower G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
    calc ∑ l, logHeight₁ (z l)
        ≤ ∑ _l : Fin (r + 1), ((Vojta.tripleGrowthOfTower G m + 1) * (logHeight Φ + 2 * finrank ℚ F) : ℝ) :=
          Finset.sum_le_sum fun l _ => by rw [← hfP]; exact hCoord l
      _ = (r + 1) * ((Vojta.tripleGrowthOfTower G m + 1) * (logHeight Φ + 2 * finrank ℚ F)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
          have : (0 : ℝ) ≤ (Vojta.tripleGrowthOfTower G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
            positivity
          push_cast at hr'
          nlinarith
  simpa only [Vojta.boxEstimateBound, cotangentGrowthBound] using ArithmeticResults.LogCotangent2.LocalHeightEstimates.height_le_of_coupled_bounds2
    (R := Vojta.tripleGrowthOfTower G m) (C := ArithmeticCore.V.Vojta.growthValue G (Vojta.boxParameterBound G m) (finrank ℚ F)) (d := finrank ℚ F)
    hm1 hdisc (logHeight_nonneg _) (ω.boundaryCount_nonneg z)
    (ArithmeticCore.V.Northcott3.log_height_le_sum_log_height_one3 z) hsum hθ
    (by simpa only [Vojta.boxParameterBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hframe)

end ArithmeticResults.LogCotangent2
