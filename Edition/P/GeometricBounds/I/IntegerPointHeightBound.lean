/- Reading edition
Derives a height bound for integer points using that exp(G g) is at most the 99-fold
iterate for growth functions.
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

namespace derive_integer_point_bound

theorem exp_growth_le_iterate_ninety_nine {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) (g : ℕ) :
    Real.exp (G g) ≤ (G^[99] g : ℕ) := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b => by
    have h : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    exact (show b ≤ b + 2 by omega).trans (h.le.trans (hG.2 b))
  have h1 : 1 ≤ G g := le_trans (Nat.succ_le_of_lt (by positivity)) (hG.2 g)
  have h3 : 3 ^ G g ≤ G (G g) := by
    calc 3 ^ G g ≤ (G g + 2) ^ G g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have hIterate2 : G (G g) ≤ G^[99] g := by
    have := Function.iterate_add_apply G 97 2 g
    rw [show 97 + 2 = 99 from rfl] at this
    rw [this]
    exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 97 (G^[2] g)
  have he : Real.exp (G g) ≤ (3 : ℝ) ^ G g := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc Real.exp (G g) ≤ (3 : ℝ) ^ G g := he
    _ ≤ (G^[99] g : ℕ) := by exact_mod_cast h3.trans hIterate2

end derive_integer_point_bound

theorem derive_integer_point_bound : DifferenceHeightToIntegerRadical := by
  intro G G' hL hP g d third_joint_of_generation_and_bounds y hy hg a b
  have sums2 := finite_place_facts
  have hdNonneg : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hg
    · exact h
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, hdNonneg⟩, ⟨0, hdNonneg⟩)⟩
  have hg1 : finrank ℚ ℚ ≤ g := by rw [Module.finrank_self]; omega
  set ε : ℝ := 1 / (g + 1) with hEpsDef
  have hε : 0 < ε := by positivity
  set B : ℝ := (G g : ℝ)
  have hB := hP g d third_joint_of_generation_and_bounds
  set P : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) with hMonic71
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (hy.ne (Finset.mem_Ioi.1 hj).ne)
  have hMemRadical : 0 < radical3 P :=
    Finset.prod_pos fun p hp => by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have key := hB ℚ hg1 (fun i => (y i : ℚ)) (Int.cast_injective.comp hy)
  have hH : diffHeight2 (fun i => (y i : ℚ)) =
      Real.log ((⨆ p : Fin d × Fin d, |y p.1 - y p.2| : ℤ) : ℝ) := by
    have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
    refine Eq.trans ?_ this
    unfold diffHeight2
    congr 1
    ext p
    simp
  have hS : primeSum2 (collisionPlaces fun i => (y i : ℚ)) ≤ Real.log (radical3 P) := by
    obtain ⟨hfin, hsum⟩ := sums2.2.2.2 P hP0
    rw [← hsum]
    refine (sums2.1 ℚ _ _).2 hfin ?_
    intro w hw
    obtain ⟨i, j, a', b', hij, hlt⟩ := hw
    obtain ⟨c, hc⟩ := ArithmeticModel.integer_estimate_reduction.sub_dvd_prod_ioi_sub y hij
    show w (P : ℚ) < 1
    have h1 : w ((y a' : ℚ) - y b') ≤ 1 := by
      have := ArithmeticModel.integer_estimate_reduction.finite_place_int_cast_le_one7 w (y a' - y b')
      push_cast at this
      exact this
    rw [hMonic71, hc]
    push_cast
    rw [map_mul]
    calc w ((y i : ℚ) - y j) * w (c : ℚ) ≤ w ((y i : ℚ) - y j) * 1 :=
          mul_le_mul_of_nonneg_left (ArithmeticModel.integer_estimate_reduction.finite_place_int_cast_le_one7 w c) (apply_nonneg w _)
      _ < 1 := by rw [mul_one]; exact hlt.trans_le h1
  rw [hH, NumberField.discr_rat] at key
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at key
  set M : ℤ := ⨆ p : Fin d × Fin d, |y p.1 - y p.2| with hM
  have hab : |y a - y b| ≤ M :=
    le_ciSup (f := fun p : Fin d × Fin d => |y p.1 - y p.2|) (Set.finite_range _).bddAbove (a, b)
  have hab' : |((y a : ℝ) - y b)| ≤ (M : ℝ) := by exact_mod_cast hab
  have hR : 0 ≤ Real.exp B * radical3 P ^ (1 + ε) := by positivity
  have hExp : Real.exp B ≤ (G' g : ℝ) :=
    (derive_integer_point_bound.exp_growth_le_iterate_ninety_nine hL.1 g).trans (by exact_mod_cast hL.2 g)
  calc |((y a : ℝ) - y b)| ≤ (M : ℝ) := hab'
    _ ≤ Real.exp B * radical3 P ^ (1 + ε) := by
      rcases le_or_gt (M : ℝ) 0 with h | h
      · exact h.trans hR
      · rw [← Real.exp_log h, Real.rpow_def_of_pos hMemRadical, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ 1 + ε)
        nlinarith
    _ ≤ (G' g : ℝ) * radical3 P ^ (1 + ε) := by gcongr

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
