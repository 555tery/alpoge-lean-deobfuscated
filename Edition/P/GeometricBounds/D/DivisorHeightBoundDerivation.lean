/- Reading edition
Derives a height bound in terms of divisor contributions using iterate growth, lift
inequalities, and nonnegativity of prime sums plus the log discriminant.
-/

import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.U.UniformAbcToThueBound
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.T.ThueToSuperellipticHeightBound
import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta
open ArithmeticModel

namespace derive_divisor_height_bound

theorem lt_growth2 {G : ℕ → ℕ} (hG : V.Vojta.Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right two_pos)
    (Nat.le_self_pow (by omega) _)) (hG.2 b)

theorem monotone_iterate_growth2 {G : ℕ → ℕ} (hG : V.Vojta.Good G) (b : ℕ) : Monotone fun n => G^[n] b := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  exact (lt_growth2 hG _).le

theorem two_mul_self_pow_le_add_two_self_pow {g d : ℕ} (hd : d ≤ g) : 2 * g * d ^ d ≤ (g + 2) ^ (g + 2) := by
  have h1 : d ^ d ≤ (g + 2) ^ g :=
    le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) hd)
  have h2 : 2 * g ≤ (g + 2) ^ 2 := by nlinarith
  calc 2 * g * d ^ d ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul h2 h1
    _ = (g + 2) ^ (g + 2) := by ring

theorem weighted_log_add_growth_twice_le_lift {G G' : ℕ → ℕ} (hL : V.Vojta.Lift G G') {g d : ℕ} (hd : d ≤ g) {ε : ℝ}
    (hLeOne : ε ≤ 1) :
    (1 + ε) * g * Real.log ((d : ℝ) ^ d) + |((G (G g) : ℕ) : ℝ)| ≤ G' g := by
  have hG := hL.1
  have hlog : Real.log ((d : ℝ) ^ d) ≤ (d : ℝ) ^ d := Real.log_le_self (by positivity)
  have hn : 2 * g * d ^ d ≤ G (G g) :=
    le_trans (two_mul_self_pow_le_add_two_self_pow hd) (le_trans (hG.2 g) (lt_growth2 hG _).le)
  have hn' : ((2 * g * d ^ d : ℕ) : ℝ) ≤ (G (G g) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h2 : 2 * G (G g) ≤ G (G (G g)) := by
    have := hG.2 (G (G g))
    have h3 : 2 * G (G g) ≤ (G (G g) + 2) ^ (G (G g) + 2) := by
      calc 2 * G (G g) ≤ (G (G g) + 2) ^ 2 := by nlinarith
        _ ≤ (G (G g) + 2) ^ (G (G g) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hIterate2 : G^[3] g ≤ G^[99] g := monotone_iterate_growth2 hG g (by norm_num)
  have h4 : G (G (G g)) ≤ G' g := le_trans hIterate2 (hL.2 g)
  have hFour2 : ((2 * G (G g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast le_trans h2 h4
  push_cast at hFour2
  rw [abs_of_nonneg (by positivity)]
  have e1 : (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * (d : ℝ) ^ d := by
    have hLowerBound : 0 ≤ Real.log ((d : ℝ) ^ d) := by
      rcases Nat.eq_zero_or_pos d with rfl | hdNonneg
      · simp
      · exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hdNonneg))
    have hg0 : (0 : ℝ) ≤ g := by positivity
    calc (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * Real.log ((d : ℝ) ^ d) := by
          apply mul_le_mul_of_nonneg_right _ hLowerBound
          nlinarith
      _ ≤ 2 * g * (d : ℝ) ^ d := mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

theorem prime_sum_add_log_discr_nonneg {F : Type} [Field F] [NumberField F] (S : Set (FinitePlace F)) :
    0 ≤ primeSum2 S + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : 0 ≤ primeSum2 S :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h2 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  linarith [Real.log_nonneg h2]

end derive_divisor_height_bound

theorem derive_divisor_height_bound : DifferenceHeightToRootsHeight := by
  intro G G' hL hP g d hd
  have hG := hL.1
  have hPairSumEq2 := finite_place_facts
  have hAdditionEstimate := discriminant_ramification_bound (AbelianHeights2.different_exponent_bound
      AbelianHeights2.trace_congruence_local
    AbelianHeights2.trace_divisible_of_different AbelianHeights2.comap_pow_le_under_pow
        AbelianHeights2.exists_local_uniformizer_elem) hPairSumEq2
  have hGood := good_reduction_reduction discr_root_formula hPairSumEq2
  have hUnramified4 := unramified_of_integral_roots
  have hLimit4 := height_base_change
  have hgg : g ≤ G g := (derive_divisor_height_bound.lt_growth2 hG g).le
  have hdeg : g * d ^ d ≤ G g := by
    have := derive_divisor_height_bound.two_mul_self_pow_le_add_two_self_pow hd
    have := hG.2 g
    nlinarith [Nat.zero_le (g * d ^ d)]
  set ε' : ℝ := 1 / ((G g : ℕ) + 1 : ℝ) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hEpsPrimeLeOne : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]
  have hEpsLe6 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hgg 1
  have hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        diffHeight2 y ≤ (1 + ε') * (primeSum2 (collisionPlaces y) + Real.log |(NumberField.discr L : ℝ)|) +
          ((G (G g) : ℕ) : ℝ) := by
    intro L _ _ hL y hy
    exact hP (G g) d (le_trans hd hgg) L (le_trans hL hdeg) y hy
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have hProdBound : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact hProdBound.ne_zero hf.symm
  have hRoot5 : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (hRoot5 ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have hBetaInj : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have hPoly6 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [hPoly6]; exact separable_prod_X_sub_C_iff.2 hBetaInj))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← hRoot5]
  have hMainBound := ArithmeticModel.difference_height_bound.diffHeight_div_finrank_le hPairSumEq2 hAdditionEstimate
      hGood hUnramified4 hε'0 hB' hF f β hBetaInj
    hPoly6 htop
  have hh : diffHeight2 α = finrank K E * diffHeight2 β := by
    unfold diffHeight2
    rw [← hLimit4 K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  have hc := derive_divisor_height_bound.weighted_log_add_growth_twice_le_lift hL hd hEpsPrimeLeOne
  have hs := derive_divisor_height_bound.prime_sum_add_log_discr_nonneg (F := F) {w : FinitePlace F | ¬ HasGoodReductionAt4 f w}
  have hx := mul_le_mul_of_nonneg_right hEpsLe6 hs
  nlinarith

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
