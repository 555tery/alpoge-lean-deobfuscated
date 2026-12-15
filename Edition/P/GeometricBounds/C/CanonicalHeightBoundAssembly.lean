/- Reading edition
Derives the canonical height bound by combining iterate growth, a lift inequality, and an
elementary real estimate converting a near-linear bound into one with factor 1 + 1/(g+1).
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

namespace derive_canonical_height_bound

theorem le_iterate_of_le_apply {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) : ∀ k b, b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_of_le_apply hG k b).trans (hG _)

theorem two_mul_growth_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {g g' : ℕ} (hg' : g' ≤ G g) :
    2 * G g' ≤ G' g := by
  obtain ⟨⟨hmono, hPowBound8⟩, CanMatch⟩ := hL
  have hG : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [hPowBound8 b]
  have hGOne : ∀ b, b ≤ G b := fun b => by linarith [hG b]
  have h3 : 2 * G g' ≤ G^[3] g := by
    have : G g' ≤ G (G g) := hmono hg'
    show 2 * G g' ≤ G (G (G g))
    linarith [hG (G (G g))]
  have hIterate2 : G^[3] g ≤ G^[99] g := by
    have : G^[99] g = G^[96] (G^[3] g) := by rw [← Function.iterate_add_apply]
    rw [this]
    exact le_iterate_of_le_apply hGOne 96 _
  exact h3.trans (hIterate2.trans (CanMatch g))

theorem sq_mul_succ_le_growth {G : ℕ → ℕ} (hG : Good G) {g d : ℕ} (hd : 4 ≤ d) (third_joint_of_generation_and_bounds : d ≤ g) :
    d ^ 2 * (g + 1) ≤ G g := by
  have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : d ^ 2 * (g + 1) ≤ (g + 2) ^ 3 := by
    have : d ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left third_joint_of_generation_and_bounds 2
    nlinarith
  exact h2.trans (h1.trans (hG.2 g))

theorem sub_le_of_coupled_linear_bounds {D Gg M x y S B₀ : ℝ} (hPowLe16 : 4 ≤ D) (hKey : D ≤ Gg) (hM : 0 < M)
    (hK : D + 1 ≤ M * (D - 2)) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + 1 / (D ^ 2 * (Gg + 1) + 1)) * (S + y) + B₀)
    (hyx : y ≤ D / (M * (D - 2)) * x) :
    x - y ≤ (1 + 1 / (Gg + 1)) * S + 2 * |B₀| := by
  set e : ℝ := 1 / (D ^ 2 * (Gg + 1) + 1) with heDef2
  have hGNonneg : 0 ≤ Gg := by linarith
  have hePos : 0 < e := by rw [heDef2]; positivity
  have hX : e * (D ^ 2 * (Gg + 1) + 1) = 1 := by
    rw [heDef2, one_div, inv_mul_cancel₀ (by positivity)]
  have hDistLe5 : (0 : ℝ) < D - 2 := by linarith
  set c : ℝ := D / (M * (D - 2)) with hcDef
  have hKPos : 0 < M * (D - 2) := by positivity
  have hCastC : c * (M * (D - 2)) = D := by rw [hcDef]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have hDAux3 : c * (D + 1) ≤ D := by linarith [mul_le_mul_of_nonneg_left hK hc0]
  set t : ℝ := 1 - c with htDef
  have hTPow3 : 1 ≤ (D + 1) * t := by rw [htDef]; nlinarith
  have ht : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have htLower : t ≤ 1 := by linarith
  set μ : ℝ := 4 * e / t with hMuDef2
  have hμ0 : 0 < μ := by positivity
  have h5 : 5 * (D + 1) ≤ D ^ 2 * (Gg + 1) + 1 := by nlinarith
  have hEpsilonFour : 4 * e * (D + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h5 hePos.le]
  have hμt : μ ≤ 4 * e * (D + 1) := by
    rw [hMuDef2, div_le_iff₀ ht]
    nlinarith
  have hμ1 : μ ≤ 1 := hμt.trans hEpsilonFour
  have hMuLe4 : 7 * μ / 12 ≤ 1 / (Gg + 1) := by
    have h1 : 7 * μ / 12 ≤ 7 * (e * (D + 1)) / 3 := by linarith
    refine h1.trans ?_
    have h7 : 7 * (D + 1) ≤ 3 * D ^ 2 := by nlinarith
    have hP : 7 * (D + 1) * (Gg + 1) ≤ 3 * (D ^ 2 * (Gg + 1) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ Gg + 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP hePos.le]
  have he_eq : e = μ * t / 4 := by rw [hMuDef2]; field_simp
  have key := Curves2.root_height_bound_of_valuation_bounds.sub_le_of_coupled_linear_bounds ht htLower (by rw [htDef]; ring) he_eq hμ0 hμ1
    hy hS hx hyx
  have hfin : (1 + 7 * μ / 12) * S ≤ (1 + 1 / (Gg + 1)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

end derive_canonical_height_bound

theorem derive_canonical_height_bound : RootsHeightToSuperellipticRoots := by
  intro hCB hCMul G G' hLift2 hDiv g d third_joint_of_generation_and_bounds m hMulLe hdm
  have hBoundAux3 : 4 ≤ d := by
    rcases (by omega : d ≤ 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h
    · have h' : d - 2 = 0 := by omega
      rw [h'] at hdm
      simp at hdm
    · subst h
      have := Nat.le_of_dvd (by norm_num) hMulLe
      norm_num at hdm
      omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have hCubeLe2 : 3 ≤ d := by omega
  have hg' : d ^ 2 * (g + 1) ≤ G g := derive_canonical_height_bound.sq_mul_succ_le_growth hLift2.1 hBoundAux3
      third_joint_of_generation_and_bounds
  have hconst := derive_canonical_height_bound.two_mul_growth_le_lift hLift2 hg'
  have hLeBound : d ≤ d ^ 2 * (g + 1) := by nlinarith
  have hgg' : g ≤ d ^ 2 * (g + 1) :=
    (Nat.le_succ g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDiv' := hDiv (d ^ 2 * (g + 1)) d hLeBound
  have hRecipEq : (1 : ℝ) / (((d ^ 2 * (g + 1) : ℕ) : ℝ) + 1) =
      1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1) := by push_cast; ring
  rw [hRecipEq] at hDiv'
  have hGPrimeBound4 : 2 * |(G (d ^ 2 * (g + 1)) : ℝ)| ≤ (G' g : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hconst
  have hPowLe16 : (4 : ℝ) ≤ d := by exact_mod_cast hBoundAux3
  have hKey : (d : ℝ) ≤ g := by exact_mod_cast third_joint_of_generation_and_bounds
  have hDistLe5 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hMBound2 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (d : ℝ) + 1 ≤ (m : ℝ) * ((d : ℝ) - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hdm)
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  have hConeBase := ArithmeticModel.finite_place_facts
  intro F E _ _ _ _ _ hr f α hinj hMapEq12
  have hD := hDiv' F E (hr.trans hgg') f α hinj hMapEq12
  have hL := hCMul F E d m f α hCubeLe2 hMulLe hinj hMapEq12
  obtain ⟨hiso, -, hk⟩ := hCB E d α hCubeLe2 hinj
  have hkReal : 0 ≤ localPairScore α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (hConeBase.1 F {w | ¬HasTwistedGoodReduction m f w} {w | ¬HasTwistedGoodReduction m f w}).1
  have hDiscr3 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hGRealNonneg : 0 ≤ (G' g : ℝ) := Nat.cast_nonneg _
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + 1 / ((g : ℝ) + 1)) *
        (primeSum2 {w | ¬HasTwistedGoodReduction m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with hnDef
    set S : ℝ := primeSum2 {w | ¬HasTwistedGoodReduction m f w} + Real.log |(NumberField.discr F : ℝ)|
      with hSDef
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ localPairScore α / m / n := by positivity
    have hx : diffHeight2 α / n ≤ (1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1)) *
        (S + localPairScore α / m / n) + (G (d ^ 2 * (g + 1)) : ℝ) := by
      have : primeSum2 {w | ¬HasGoodReductionAt4 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + localPairScore α / m / n := by rw [hSDef]; linarith
      have := mul_le_mul_of_nonneg_left this
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1))
      linarith
    have hyx : localPairScore α / m / n ≤ (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight2 α / n) := by
      have h1 : localPairScore α ≤ d * diffHeight2 α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ hDistLe5]; linarith
      have h2 : localPairScore α / m / n ≤ d * diffHeight2 α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hMBound2.le) hn.le
      calc localPairScore α / m / n ≤ d * diffHeight2 α / ((d : ℝ) - 2) / m / n := h2
        _ = (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight2 α / n) := by field_simp
    have key := derive_canonical_height_bound.sub_le_of_coupled_linear_bounds hPowLe16 hKey hMBound2 hK hy hS hx hyx
    rw [sub_div]
    linarith

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
