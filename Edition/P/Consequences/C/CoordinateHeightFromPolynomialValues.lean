/- Reading edition
Combines growth and polynomial evaluation estimates to bound each coordinate height by the
height of a family of polynomial values and the number field degree under a
nonexceptionality hypothesis.
-/

module
public import P.Consequences.B.BoundedAlgebraicRelationsOfQuotients
public import P.Consequences.N.NonvanishingUnderNonexceptionalSpecialisation
public import P.Consequences.H.HeightOfRootsOverNormalizedPoints
public import P.Consequences.S.SpecialisationOfPowerSeriesQuotients
public import P.Consequences.R.RegularityOverPowerSeriesFractions
public import P.Consequences.I.IndependenceOfShiftedPowerSeriesVariables
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private theorem le_growth_function2 {G : ℕ → ℕ} (hGrowth9 : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hGrowth9.2 b)

private theorem growth_le_triple_growth_bound {G : ℕ → ℕ} (hGrowth9 : Good G) (m : ℕ) : G m ≤ Vojta.tripleGrowthOfTower G m := by
  have h : m ≤ Vojta.shiftedPowerTower m :=
    (Nat.le_add_right m 2).trans (Nat.le_self_pow (by positivity) _)
  exact hGrowth9.1 (h.trans ((le_growth_function2 hGrowth9 _).trans (le_growth_function2 hGrowth9 _)))

private theorem constant_coeff_aeval_int3 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

private theorem aeval_algebra_map_int2 {ι R K : Type} [CommRing R] [Algebra ℤ R] [CommRing K]
    [Algebra R K] (w : ι → R) (p : MvPolynomial ι ℤ) :
    aeval (fun i => algebraMap R K (w i)) p = algebraMap R K (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coordinate_height_le_eval_height {G : ℕ → ℕ} (hGrowth9 : Good G) (hEstimates : Size2.BoxEstimates G) {k : Type}
    [Field k] [NumberField k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}
    (ω : CotangentGenerators ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    {ι : Type} [Fintype ι] (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : IsRegularSystemAt T polys5 x) (m : ℕ) (hm : ∀ i ∉ T, Bounded2 m (polys5 i)) (hcard : Fintype.card ι ≤ m)
    (indexedWittVariables : Fin (r + 1) → ι) (hxc : ∀ l, x (indexedWittVariables l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (Z : NormalizedFunctionField k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (hEmbedXi : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l))) (I₀ : Fin Z.n → Fin ω.g)
    (hCardBound5 : Fintype.card (Fin Z.n → Fin ω.g) ≤ Vojta.shiftedPowerTower m) (leftKer : MvPolynomial ι ℤ)
    (hDEstimate2 : aeval x leftKer ≠ 0) (P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ)
    (hP : ∀ I, Bounded2 (Vojta.shiftedPowerTower m) (P I))
    (hPe : ∀ I, e (Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I) *
      algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w leftKer) ^ Z.n =
        algebraMap _ _ (aeval w (P I)))
    (hI₀ : Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I₀ ≠ 0) (hP₀ : aeval x (P I₀) ≠ 0)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I / Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I₀))
        (Z.ξ l))
    (hBelowFind : ¬ Exceptional2 (G (Vojta.boxParameterBound G m)) fun t : T => x t) (l : Fin (r + 1)) :
    logHeight₁ (z l) ≤
      (Vojta.tripleGrowthOfTower G m + 1) * (logHeight (fun I => aeval x (P I)) + 2 * finrank ℚ F) := by
  classical
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (R := F) (RingHom.injective _)
  have hResult2 := hEstimates.independence
  have hSize5 := hEstimates.dependent
  have hGSize := hEstimates.norm
  have hLimit := hEstimates.simple_root_condition
  set M := Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) with hM
  set W : ι → FractionRing (MvPowerSeries T F) := fun i => algebraMap _ _ (w i) with hCast2
  have hWp := fun p : MvPolynomial ι ℤ =>
    aeval_algebra_map_int2 (K := FractionRing (MvPowerSeries T F)) w p
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hD : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w leftKer) ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).2 fun h => hDEstimate2 ?_
    rw [← constant_coeff_aeval_int3 x w hw0, h, map_zero]
  have he : Function.Injective e := e.toRingHom.injective
  set a : (Fin Z.n → Fin ω.g) → FractionRing (MvPowerSeries T F) := fun I =>
    algebraMap _ _ (aeval w (P I)) / algebraMap _ _ (aeval w (P I₀)) with hA6
  have hDenNe4 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    exact mul_ne_zero ((map_ne_zero_iff _ he).2 hI₀) (pow_ne_zero _ hD)
  have haM : ∀ I, a I = e (M I / M I₀) := fun I => by
    simp only [hA6, ← hPe, map_div₀]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  have ha : ∀ I, QuotOfSize2 (Vojta.shiftedPowerTower m) W (a I) := fun I =>
    ⟨P I, P I₀, hP I, hP I₀, fun h => hDenNe4 ((hWp _).symm.trans h),
      ((congrArg (· * a I) (hWp (P I₀))).trans (mul_div_cancel₀ _ hDenNe4)).trans (hWp (P I)).symm⟩
  let E : IndependentParameterField :=
    { K := FractionRing (MvPowerSeries T F), τ := T, y := fun t => W t,
      indep := by
        convert algebraicIndependent_shifted_vars (T := T) (F := F) (fun t => x t) using 1
        all_goals first
          | exact Subsingleton.elim _ _
          | (funext t; simp only [hCast2, hShiftX3]) }
  have hGAuxiliary2 : ∀ l, AlgOfSize2 (G m) E.y (W l) :=
    hLimit m ι (FractionRing (MvPowerSeries T F)) T polys5 W hcard hm (by
      convert regular_at_formal_fraction_point T polys5 x hx w hw0 hw using 1
      exact Subsingleton.elim _ _)
  have hAlgebraic20 : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (W (indexedWittVariables l)) := by
    let φ := e.toRingHom.toRatAlgHom
    have hMapEq12 : (IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).map φ =
        IntermediateField.adjoin ℚ (Set.range a) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      congr 2
      funext I
      exact (haM I).symm
    have h := (halg l).ringHom_of_comp_eq
      ((IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).equivMap φ) e
      (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
    rw [hMapEq12, hEmbedXi l] at h
    exact h
  have hτ : Fintype.card E.τ ≤ m :=
    (Fintype.card_le_of_injective (Subtype.val : T → ι) Subtype.val_injective).trans hcard
  obtain ⟨L, A, hL, hA, hlead, hrel⟩ :=
    exists_bounded_polynomial_relation hGrowth9 hResult2 hSize5 E W m hτ hGAuxiliary2 hCardBound5 a ha (W (indexedWittVariables l)) (hGAuxiliary2 (indexedWittVariables l)) hAlgebraic20
  have hspec := specialises_powerSeries_quotients w x hw0 P (P I₀) hP₀
  have hLastNe : aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A (Fin.last L)) ≠ 0 :=
    aeval_ne_zero_of_not_exceptional hGrowth9 hGSize E W Subtype.val rfl a m
      (fun j => AlgOfSize2.mono (growth_le_triple_growth_bound hGrowth9 m) (hGAuxiliary2 j))
      (fun j => alg_of_size_of_quot_of_size hGrowth9 hResult2 E W m hGAuxiliary2 a ha j)
      (A (Fin.last L)) (hA _) hlead x _ hspec hBelowFind
  have hExpand3 : ∑ j, aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A j) * z l ^ (j : ℕ) = 0 := by
    let R : MvPolynomial (ι ⊕ (Fin Z.n → Fin ω.g)) ℤ :=
      ∑ j, rename Sum.inr (A j) * X (Sum.inl (indexedWittVariables l)) ^ (j : ℕ)
    have h2 := hspec R (by
      simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
        Sum.elim_comp_inr]
      exact hrel)
    simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
      Sum.elim_comp_inr] at h2
    rw [← hxc]
    exact h2
  have hRoot5 := logHeight_root_le3 A hA (fun I => aeval x (P I)) I₀ hP₀ (z l) hLastNe hExpand3
  have hh := logHeight_nonneg (fun I => aeval x (P I))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hlog : Real.log ((L : ℝ) + 1) ≤ Vojta.tripleGrowthOfTower G m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by positivity)
    have hL' : (L : ℝ) ≤ Vojta.tripleGrowthOfTower G m := by exact_mod_cast hL
    linarith
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hS : (0 : ℝ) ≤ Vojta.tripleGrowthOfTower G m := Nat.cast_nonneg _
  have h1 : (finrank ℚ F : ℝ) * Real.log (L + 1) ≤ finrank ℚ F * Vojta.tripleGrowthOfTower G m :=
    mul_le_mul_of_nonneg_left hlog hd
  have h2 : (Vojta.tripleGrowthOfTower G m : ℝ) * finrank ℚ F * Real.log 2 ≤ Vojta.tripleGrowthOfTower G m * finrank ℚ F :=
    mul_le_of_le_one_right (mul_nonneg hS hd) hLogTwoLeOne
  nlinarith

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
