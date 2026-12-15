/- Reading edition
Applies the dyadic lattice convolution bound to canonical lifts and uses growth function
identities to obtain a weighted inequality for bounded integer filtrations.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

variable {A : LocalExpansionData}

private theorem canonical_lift_bot : canonicalLift (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.embeddingEq ℓ ⊥).trans (A.bracket2 ℓ).lift_bot)

private theorem canonical_lift_monotone : Monotone (canonicalLift : A.M.Sub Unit → LocalLiftPair A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.placeImage ℓ).mono h⟩

private theorem canonical_lift_index_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (canonicalLift S).index ℓ = 0 :=
  (A.bracket2 ℓ).T.rel_eq_zero_of_le le_rfl

private theorem bounded_filtration_canonical_lift {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : LatticeConvolution.BoundedFiltration r Y) :
    LatticeConvolution.BoundedFiltration r fun j => canonicalLift (Y j) :=
  ⟨canonical_lift_monotone.comp_antitone hY.anti, fun j => canonical_lift_monotone (hY.top j),
      fun j hj => by rw [hY.bot j hj, canonical_lift_bot]⟩

private theorem lifted_convolution_fst {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (liftedConvolution r Y Z i).1 = LatticeConvolution.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : LocalLiftPair A => a.1) (fun _ _ => rfl) rfl

theorem dyadic_bound_of_growth_laws (good : GrowthFunctionLatticeLaws) : DyadicLiftedConvolutionBound := by
  intro A r Y Z hY hZ q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨hGood, hcmp⟩ := good A
  have key := LatticeConvolution.sum_conv_dyadic_bound (bounded_filtration_canonical_lift hY)
      (bounded_filtration_canonical_lift hZ) hq (congrArg canonicalLift h0) LocalLiftPair.Good
    (fun j => ⟨hGood _ (h j).1, hGood _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (LocalLiftPair.index a ℓ).toReal)
    (by rw [← canonical_lift_bot]; simp only [canonical_lift_index_eq_zero]; simpa [canonicalLift] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [canonical_lift_index_eq_zero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← lifted_convolution_fst]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [liftedConvolution, canonicalLift] at this ⊢; linarith)

end ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
