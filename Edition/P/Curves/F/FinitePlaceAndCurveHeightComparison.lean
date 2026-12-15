/- Reading edition
Relates good reduction outside prime ideals to finite-place conditions and transfers
height bounds between curves and pointed expansions with an explicit additive adjustment.
-/

import P.GeometricBounds.P.PointHeightCoefficientObstructions
import P.GeometricBounds.P.PointedCurveExistenceStatement
import P.GeometricBounds.P.PlaneCurveHeightStatements
import P.GeometricBounds.P.PrimeSelectionBounds
import P.Curves.S.SharpnessOfFormHeightCoefficients
import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 MilnorWood2.Field MilnorWood2.Algebra3 Genus2 Genus2.LaurentFiltrations Module NumberField IsDedekindDomain
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F]

theorem primeSum_eq_sum_log_absNorm (S : Finset (FinitePlace F)) : primeSum2 (S : Set (FinitePlace F)) =
    ∑ l ∈ S.map FinitePlace.equivHeightOneSpectrum.toEmbedding, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum2, finsum_mem_coe_finset, Finset.sum_map]
  rfl

theorem ExplicitBoundsAndTwoVarietyInputs.goodOutside_iff_finite_place_reduction (T : ExplicitBoundsAndTwoVarietyInputs) (C : SmoothCurveData F) (S : Finset (FinitePlace F)) :
    C.IsGoodOutside2 (S.map FinitePlace.equivHeightOneSpectrum.toEmbedding) ↔
      ∀ w ∉ S, HasGoodGenusReduction C.field C.genus2 w.1 := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (T.genus_input F C w _ fun a => by simpa using T.orderValuationSubring F w.maximalIdeal a).symm

theorem ExplicitBoundsAndTwoVarietyInputs.pointed_curve_field_realization (T : ExplicitBoundsAndTwoVarietyInputs) (back : PoleBoundedDimension.PointedCurveFieldRealization) {g : ℕ} (pos : 0 < g) {A : Subalgebra F F⸨X⸩}
    (h : IsPointedCurve2 g A) : ∃ (C : SmoothCurveData F) (x : C.RationalPoint2) (j : C.field →ₐ[F] F⸨X⸩), C.genus2 = g ∧
      IsExpansion2 x j ∧ regularOff2 j = A ∧ ∀ w : FinitePlace F, HasSmoothIntegralModel g A w.1 → HasGoodGenusReduction C.field g w.1 := by
  obtain ⟨K, _, _, j, gen, ⟨t, ht⟩, rfl, red⟩ := back F g A pos h
  obtain ⟨C, ⟨e⟩⟩ := T.reduction_input F K (((T.classes_input F K).1 g).1 gen).1
  obtain ⟨up, hLabelInv, off⟩ := T.transport F _ K e g
  obtain ⟨x, hx⟩ := (T.curve_model_input F C).2.1 (j.comp (e : _ →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
  refine ⟨C, x, _, ?_, hx, off j, fun w hw => hLabelInv _ (red w hw)⟩
  exact (((T.classes_input F _).1 _).1 (T.curveFieldComparison F C).2.2.1).2.symm.trans (((T.classes_input F _).1 g).1 (up gen)).2

theorem expansion_height_of_heightWith (T : ExplicitBoundsAndTwoVarietyInputs) (back : PoleBoundedDimension.PointedCurveFieldRealization) {g r : ℕ} {a b B : ℝ} (pos : 0 < g)
    (h : HeightWith2 g r a b B) : WeightedDifferentialHeightBound g r a b B := by
  intro F E _ _ _ _ _ hr A S saturated_of_lift_base good m hm
  obtain ⟨C, x, j, rfl, hx, rfl, red⟩ := T.pointed_curve_field_realization back pos saturated_of_lift_base
  exact primeSum_eq_sum_log_absNorm S ▸ h F E C x j _ hr rfl hx ((T.goodOutside_iff_finite_place_reduction C S).2 fun w hw => red w (good w hw)) m hm

theorem heightWith_of_expansion_height_shift (T : ExplicitBoundsAndTwoVarietyInputs) (scheme_geometric_inputs : SchemeSetting2) {g r : ℕ} {a b B : ℝ} (pos : 0 < g) (h0 : 0 ≤ a)
    (h : WeightedDifferentialHeightBound g r a b B) : HeightWith2 g r a b (B + a * (r * small g)) := by
  classical
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm η θ h₁ h₂ h₃
  obtain ⟨S, rfl⟩ := FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S
  obtain ⟨saturated_of_lift_base, reduce⟩ := scheme_geometric_inputs F _ _ j pos (T.curveFieldComparison F C).2.2.1 hx.1
  have hpos : 0 < small C.genus2 := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small C.genus2) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  refine (h F E hr _ (S ∪ hT.toFinset) saturated_of_lift_base (fun w hw => ?_) m hm η θ h₁ h₂ h₃).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) ((T.goodOutside_iff_finite_place_reduction C S).1 good w hw.1)
  have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    S.finite_toSet hT
  have hi : 0 ≤ primeSum2 (S ∩ {w : FinitePlace F | w (small C.genus2) ≠ 1}) :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hb := AbcCriteria.PrimeSelectionBound2.prime_sum_le_log_nat (small C.genus2) hpos hT
  have hl : (finrank ℚ F : ℝ) * Real.log (small C.genus2) ≤ r * small C.genus2 :=
    mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  rw [Equiv.finsetCongr_apply, ← primeSum_eq_sum_log_absNorm, Finset.coe_union, Set.Finite.coe_toFinset]
  unfold primeSum2 at hi hb ⊢
  nlinarith

theorem arithmetic_conclusions_of_inputs (T : ExplicitBoundsAndTwoVarietyInputs) (back : PoleBoundedDimension.PointedCurveFieldRealization) (h : ExceptionalPlaceCoefficientLowerBound ∧ DiscriminantCoefficientLowerBound) : AbcCriteria :=
  ⟨fun n pos a ha b B hB => h.1 n pos a ha b B
      (expansion_height_of_heightWith T back (by have := Nat.gcd_le_left 4 pos; omega) hB),
    fun g r two hr b hb a B hB => h.2 g r two hr b hb a B (expansion_height_of_heightWith T back (by omega) hB)⟩

theorem pointedCurveExistence_of (T : ExplicitBoundsAndTwoVarietyInputs) (back : PoleBoundedDimension.PointedCurveFieldRealization) (good : GoodReductionAlmostEverywhere) (h : MilnorWood2.PointedCurveExistence) : PointedCurveExistence := by
  intro F _ _ g pos
  obtain ⟨A, -, -, saturated_of_lift_base, -⟩ := h F g pos
  obtain ⟨C, x, j, rfl, -, -, red⟩ := T.pointed_curve_field_realization back pos saturated_of_lift_base
  exact ⟨C, _, rfl, ⟨x⟩, (T.goodOutside_iff_finite_place_reduction C (good F _ A pos saturated_of_lift_base).toFinset).2 fun w hw => red w (by simpa using hw)⟩

end ArithmeticCore.SmoothCurveData
