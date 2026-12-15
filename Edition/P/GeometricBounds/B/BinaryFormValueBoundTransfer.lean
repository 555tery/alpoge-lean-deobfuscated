/- Reading edition
Absorbs degree-dependent powers of the coefficient bound into a lifted growth function to
derive uniform binary form value bounds for degrees at least three.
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

namespace uniform_binary_form_value_transfer

theorem copy_sum_product_le_lift (G G' : ℕ → ℕ) (hL : Lift G G') {g d : ℕ} (hDegLe77 : d ≤ g)
    (hd : 3 ≤ d) :
    ResidueVector d * ResidueVector d ^ (d - 2) * (G g : ℝ) ≤ G' g := by
  obtain ⟨⟨hmono, hLinearGrowth⟩, hlift⟩ := hL
  have hinf : ∀ b, b ≤ G b := fun b =>
    le_trans (le_trans (by omega : b ≤ b + 2) (Nat.le_self_pow (by omega) (b + 2))) (hLinearGrowth b)
  have h2 : G (G g) ≤ G' g := by
    have hm := hmono.monotone_iterate_of_le_map (hinf g)
    have hIterateTwoLe : G^[2] g ≤ G^[99] g := hm (by norm_num)
    exact le_trans hIterateTwoLe (hlift g)
  set a := G g with hA6
  have ha : (g + 2) ^ (g + 2) ≤ a := hLinearGrowth g
  have hExp : (d + 2) ^ 3 * (d - 1) ≤ a + 1 :=
    calc (d + 2) ^ 3 * (d - 1) ≤ (d + 2) ^ 3 * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a + 1 := le_trans ha (Nat.le_succ a)
  have hEstimate20 : 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ G' g :=
    calc 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ 2 ^ (a + 1) * (a + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hExp) (by omega)
      _ ≤ (a + 2) ^ (a + 1) * (a + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 2) ^ (a + 2) := by ring
      _ ≤ G a := hLinearGrowth a
      _ ≤ G' g := h2
  have hNormProd : ResidueVector d * ResidueVector d ^ (d - 2) = (2 : ℝ) ^ ((d + 2) ^ 3 * (d - 1)) := by
    unfold ResidueVector
    rw [← pow_succ', ← pow_mul, show d - 2 + 1 = d - 1 by omega]
  rw [hNormProd]
  exact_mod_cast hEstimate20

end uniform_binary_form_value_transfer

open uniform_binary_form_value_transfer in
theorem uniform_binary_form_value_transfer : RootSeparationToBinaryFormValues := by
  intro hsize hLinComb G G' hL hw g d hDegLe77 hd f hf hD x y V hxy hV hV0
  have hw' := hw g d hDegLe77
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := ArithmeticCore.MilnorWood2.ArithmeticModel.binary_radical_reduction.exists_complex_root_factorization2 f d hf
  obtain ⟨hProdDeriv, p, β, hg, hgl, hEq3, hβ, hBetaPowBound2⟩ :=
    ArithmeticCore.MilnorWood2.ArithmeticModel.transform_reduction ArithmeticCore.MilnorWood2.ArithmeticModel.discr_root_formula
      f d x y V α hf hα hxy hV hV0
  have hNonzero : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [hProdDeriv, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hLinComb d (by omega) α x y hNonzero
  obtain ⟨-, hdisc⟩ := ArithmeticCore.MilnorWood2.ArithmeticModel.discr_root_formula ℤ ℂ f d α hfNe hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with hMonic71
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, hMonic71]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨-, -, hM, -⟩ := hsize d f hfNe hf
  have hM' := hM α hα
  have hDiscrNe : p.discr ≠ 0 := hEq3 ▸ hD
  have hdiam := (hw' p hg hDiscrNe (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, hEq3] at hdiam
  rw [← hBetaPowBound2 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm hProdDeriv
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with hDiscrEq4
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have hMin2 : min |(f.discr : ℝ)| (radical3 f.discr * s) = s * min (radical3 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← hDiscrEq4, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (radical3 _) s]
  rw [hMin2] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set SymplecticGrowth := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set BoxColumn := ‖β a - β b‖
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hEpsDef
  set importedConstantZero : ℝ := ResidueVector d * ResidueVector d ^ (d - 2) * (G g : ℝ) with hB0
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ SymplecticGrowth := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have hIneq2 : 0 ≤ ResidueVector d := by unfold ResidueVector; positivity
  have hBasicBound : d - 1 = (d - 2) + 1 := by omega
  have hSize12 : 0 ≤ MilnorWood2.size f := Nat.cast_nonneg _
  have key : s * H ^ (d - 2) ≤ s * (importedConstantZero * radical3 V * min (radical3 f.discr) s *
      MilnorWood2.size f ^ (d - 2) * radical3 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (ResidueVector d * SymplecticGrowth ^ (d - 2) * Lp * BoxColumn) := by gcongr
      _ = ResidueVector d * (A * SymplecticGrowth) ^ (d - 2) * ((A * Lp) * BoxColumn) := by rw [hBasicBound]; ring
      _ ≤ ResidueVector d * (ResidueVector d * MilnorWood2.size f) ^ (d - 2) * (|(V : ℝ)| * BoxColumn) := by
          rw [← hVn]; gcongr
      _ ≤ ResidueVector d * (ResidueVector d * MilnorWood2.size f) ^ (d - 2) *
          ((G g : ℝ) * radical3 V * (s * min (radical3 f.discr) s) * radical3 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by rw [hB0]; ring
  have hfin := le_of_mul_le_mul_left key hs0
  have hMemRadical : ∀ m : ℤ, 0 ≤ radical3 m := fun m => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  have hR : 0 ≤ radical3 V * min (radical3 f.discr) s * MilnorWood2.size f ^ (d - 2) *
      radical3 (V * f.discr) ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (hMemRadical V) (le_min (hMemRadical _) hs0.le))
      (pow_nonneg hSize12 _)) (Real.rpow_nonneg (hMemRadical _) _)
  calc H ^ (d - 2) ≤ importedConstantZero * (radical3 V * min (radical3 f.discr) s * MilnorWood2.size f ^ (d - 2) *
        radical3 (V * f.discr) ^ ε) := hfin.trans_eq (by ring)
    _ ≤ (G' g : ℝ) * (radical3 V * min (radical3 f.discr) s * MilnorWood2.size f ^ (d - 2) *
        radical3 (V * f.discr) ^ ε) := mul_le_mul_of_nonneg_right (copy_sum_product_le_lift G G' hL hDegLe77 hd) hR
    _ = _ := by ring

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
