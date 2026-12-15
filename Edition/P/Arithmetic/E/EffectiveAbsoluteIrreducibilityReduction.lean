/- Reading edition
Combines absolute irreducibility rigidity with bounded factorization witnesses to obtain
effective conditions ensuring irreducibility after reduction modulo a prime.
-/

import P.Arithmetic.W.WeightedCoefficientHomogenization
import P.Arithmetic.F.FactorReductionComplexityBound
import P.Arithmetic.B.BivariatePolynomialMatrixRankCriteria
import P.Arithmetic.P.PolynomialMatrixEntryHouseBounds
import P.Arithmetic.R.RankPreservationOutsideExceptionalPrimes
import P.Arithmetic.C.ConstantsOfTheCurveDerivation
import P.Arithmetic.W.WeightedDegreeOfMonicFactors

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial SystemBoundWithLead
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace absoluteIrreducibilityReduction

theorem bidegree_of_rectangle {K : Type} [CommRing K] {a N : ℕ} {G : K[X][X]} (hG : RectangleRepresentation a N G) :
    D.bidegreeAtMost N (a * N) G :=
  ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

theorem wt_of_rectangle {K : Type} [Field K] {a N : ℕ} {G : K[X][X]} (hG : RectangleRepresentation a N G) :
    D.LaurentPoly a ((a * N : ℕ) : ℤ) G := by
  intro i hi
  have hILeN : i ≤ N := by
    by_contra h
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
  have h1 := hG.wt i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hILeN]
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by omega
  exact_mod_cast h3

theorem factor_reduction_const_le_pow_ten {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    D.quarticBound a N d ≤ (30 * a * N ^ 2 * d) ^ 10 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have hwAux : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have hNSqLe4 : N ^ 2 ≤ a * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hOneLeProd : 1 ≤ a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : N - 1 + 1 = N := by omega
  have hS : D.sexticBound a N ≤ 65536 * (a * N ^ 2) ^ 5 := by
    calc D.sexticBound a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * N) ^ 6 * (2 * (a * N)) ^ 4 := by gcongr <;> omega
      _ = 65536 * ((a * N ^ 2) ^ 4 * N ^ 2) := by ring
      _ ≤ 65536 * ((a * N ^ 2) ^ 4 * (a * N ^ 2)) := by gcongr
      _ = 65536 * (a * N ^ 2) ^ 5 := by ring
  have hR : D.differentialColumnCount a N ≤ 11 * (a * N ^ 2) := by
    unfold D.differentialColumnCount; rw [e1]; nlinarith
  have hSum7 : D.syzygyColumnCount a N ≤ 4 * (a * N ^ 2) := by
    unfold D.syzygyColumnCount; rw [e1]; nlinarith
  have hA : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * (a * N ^ 2) := by nlinarith
  have hB : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * (a * N ^ 2) := by nlinarith
  have hPowFive : a * N ^ 2 ≤ (a * N ^ 2) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hOneLePowFive : 1 ≤ (a * N ^ 2) ^ 5 := Nat.one_le_pow _ _ hw
  calc D.quarticBound a N d
      = d * ((3 * N + 1) * (3 * a * N + 1) + D.differentialColumnCount a N) *
          (D.sexticBound a N + (3 * N + 1) * (3 * a * N + 1) + D.differentialColumnCount a N + 3) +
        d * ((2 * N + 1) * (2 * a * N + 1) + D.syzygyColumnCount a N) *
          (D.sexticBound a N + (2 * N + 1) * (2 * a * N + 1) + D.syzygyColumnCount a N + 3) := rfl
    _ ≤ d * (27 * (a * N ^ 2)) * (65566 * (a * N ^ 2) ^ 5) +
        d * (13 * (a * N ^ 2)) * (65552 * (a * N ^ 2) ^ 5) :=
      add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
    _ = 2622458 * (d * (a * N ^ 2) ^ 6) := by ring
    _ ≤ 30 ^ 10 * (d ^ 10 * (a * N ^ 2) ^ 10) :=
      Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d) (Nat.pow_le_pow_right hw (by norm_num)))
    _ = (30 * a * N ^ 2 * d) ^ 10 := by ring

end absoluteIrreducibilityReduction

open absoluteIrreducibilityReduction in
theorem absolute_irreducibility_reduction : absoluteIrreducibilityReduction := by
  have h0 := D.rigidity_of_absolute_irreducibility
  have hp := D.bounded_witnesses_of_factorization
  intro a N d F _ _ ParameterInputIndex Λ hd ha hN hIntegrable hB hirr
  have hΛ : 0 ≤ Λ := hB.nonneg2
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.sexticBound a N := Nat.succ_le_of_lt (by unfold D.sexticBound; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.sexticBound a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.sexticBound a N); linarith
  have hTransferAux : D.dehomogenizeCoefficients (SystemBoundWithLead.of_le_const_level a N ParameterInputIndex) =
      ParameterInputIndex := dehomogenize_homogenized hIntegrable.deg.le hIntegrable.wt
  obtain ⟨hFirstEntryBound, hSecondEntryBound⟩ := D.matrix_entry_log_house_bounds a N F
      (SystemBoundWithLead.of_le_const_level a N ParameterInputIndex) Λ hΛ (homogenized_is_homogeneous_monic hIntegrable)
      (hB.of_le_const_level a N)
  rw [hTransferAux] at hFirstEntryBound hSecondEntryBound
  obtain ⟨hUnit4, hCNonneg2, hFirstRankSize, leftRestriction⟩ := D.exists_integer_preserving_rank d F hd _ _
      (D.differentialMatrix a N ParameterInputIndex) _ hl hFirstEntryBound
  obtain ⟨SymmetricOrbitExtensions, hSecondWithin, hSecondRankSize, rightRestriction⟩ :=
      D.exists_integer_preserving_rank d F hd _ _ (D.syzygyMatrix a N ParameterInputIndex) _ hl hSecondEntryBound
  have hGBound2 := hIntegrable.map (algebraMap (𝓞 F) F)
  obtain ⟨hMonicAux, hIrredSpec⟩ := h0 D.constant_mod_of_curve_derivation F N (up ParameterInputIndex)
      hGBound2.monic hGBound2.deg hN1 hirr
  obtain ⟨hFieldData, -, hFieldSpec2, -⟩ := D.polynomial_matrix_rank_criteria a N (𝓞 F) ParameterInputIndex F
      (algebraMap (𝓞 F) F) hN1 (bidegree_of_rectangle hGBound2)
  have hFieldResult := hFieldData fun u w hu _ hR => hMonicAux u w hu.1 hR
  have hIrredResult := hFieldSpec2 fun x y _ hy hxy => hIrredSpec x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hUnit4 * SymmetricOrbitExtensions, mul_ne_zero hCNonneg2 hSecondWithin, ?_, ?_⟩
  · calc integerLogHeight (hUnit4 * SymmetricOrbitExtensions) ≤ integerLogHeight hUnit4 +
      integerLogHeight SymmetricOrbitExtensions := HeightElimination.logHeight_mul_le2 _ _
      _ ≤ _ := add_le_add (hFirstRankSize.trans (D.log_height_arithmetic_bound _ _ _ _ Λ hΛ hC))
          (hSecondRankSize.trans (D.log_height_arithmetic_bound _ _ _ _ Λ hΛ hC))
      _ = (D.quarticBound a N d : ℝ) * (1 + Λ) := by unfold D.quarticBound; push_cast; ring
      _ ≤ base_proof a N d ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold base_proof
          exact_mod_cast factor_reduction_const_le_pow_ten ha hN
  · intro p _ φ hEAuxBound hpBound
    have hCastNeZero : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).mp h)
    have rR := leftRestriction (PrimeFieldClosure p) φ (hCastNeZero hUnit4 fun h =>
        hEAuxBound (dvd_mul_of_dvd_left h SymmetricOrbitExtensions))
    have relationSymbol := rightRestriction (PrimeFieldClosure p) φ (hCastNeZero SymmetricOrbitExtensions fun h =>
        hEAuxBound (dvd_mul_of_dvd_right h hUnit4))
    have hPowPos := hIntegrable.map φ
    obtain ⟨-, hResidueData, -, hResidueSpec⟩ := D.polynomial_matrix_rank_criteria a N (𝓞 F) ParameterInputIndex
        (PrimeFieldClosure p) φ hN1 (bidegree_of_rectangle hPowPos)
    by_contra hni
    rw [hPowPos.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hni fun h1 => by
      have := hPowPos.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨hDenNe, hCases⟩ := hp D.homogeneous_factor_bounds (PrimeFieldClosure p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      hPowPos.deg hpBound (wt_of_rectangle hPowPos)
    rcases hCases with ⟨u, w, hu, hw', hR, hCaseConclusion⟩ | ⟨x, y, hx, hy, hxy, hCaseConclusion⟩
    · have := hResidueData hDenNe u w hu hw' hR hCaseConclusion; omega
    · have := hResidueSpec x y hx hy hxy hCaseConclusion; omega

end ArithmeticCore.EffectiveDiophantineBounds
