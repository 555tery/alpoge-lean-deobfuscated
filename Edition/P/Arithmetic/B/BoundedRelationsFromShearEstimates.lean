/- Reading edition
Combines preservation of squarefreeness and normalized valuation loss under shear with
coefficient, Bézout and radical estimates to obtain bounded relation data.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace RelationDataFromShearAndBezout

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem squarefree_map_shear (hA : ShearIdentities) (hS : ShearPreservesSquarefree) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (shearMatrix j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem normalized_loss_shear_of_cross_mul (hSc : ProjectiveLossInvariance) (hSSpec : ShearLossInvariance) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (hPoint4 : (num - j * den) * b = den * a) :
    normalizedValuationLoss q (shearMatrix (j : 𝓞 F) G) num den = normalizedValuationLoss q G a b := by
  have h := hSSpec F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden hPoint4

theorem sheared_coeff_bound_nonneg (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end RelationDataFromShearAndBezout

open RelationDataFromShearAndBezout in
theorem bounded_relations_of_shear_estimates : RelationDataFromShearAndBezout := by
  intro hPAux hDiscr3 hA hS hSc hSSpec hFStep hSplitData hSplit4 hBezoutAux F _ _ q r G B a b hq hr hG hsq hB hcoeff hb hVal2
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    exact hVal2 (by simp [evalBinaryForm])
  obtain ⟨num, den, j, hPoint4, hden, hy, hlead, hCoeffEq5, hKey2, hnum, hDenLog, hgcd⟩ :=
    hPAux F q G B a b hGNeZero hG hB hcoeff hb hVal2
  have hG' : (shearMatrix (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have hSqrtNonneg := squarefree_map_shear hA hS (j : 𝓞 F) G hsq
  obtain ⟨Target2, du, hErrorLe, hΔ, hdisc, hDeltaBounds⟩ :=
    hDiscr3 F q (shearMatrix (j : 𝓞 F) G) _ (by omega) hG' hSqrtNonneg hlead (sheared_coeff_bound_nonneg _ q B hB) hCoeffEq5
  obtain ⟨ζ, α, s, hs, hZetaPow2, hZetaSpec10, hKey5, hα⟩ := hFStep F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, hNumAbs, hsplit, hSlice, hAux5⟩ := hSplit4 F r hr _ hy
  obtain ⟨haStep, tb, M₀, hM, hBezout, hBezoutDen, hBezoutLog⟩ := hBezoutAux F num den hden
  have hMemRadical := hSplitData F q (shearMatrix (j : 𝓞 F) G) num den hden hy
  rw [normalized_loss_shear_of_cross_mul hSc hSSpec q G hG a b num den j hb hden hPoint4] at hMemRadical
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, haStep, tb, M₀, Target2, du, hErrorLe⟩, ?_⟩
  exact
    { numEq := hPoint4
      controlled_approx_of_same_point := hZetaPow2
      split := hsplit
      exists_bounded_integral_representative := hBezout
      additional_joint_input_proof := hdisc
      hDenom6 := hden
      ySpec := hy
      nonzero3 := ⟨hs, hn, hM, hΔ⟩
      aeval_lead_ne_zero := hlead
      baseData20 := hG'
      coeff := hCoeffEq5
      logHeightLe := hDeltaBounds
      placeBound2 := hKey2
      numLogLe := hnum
      denLogLe := hDenLog
      gcdLogLe := hgcd
      hLogScaleLe := hZetaSpec10
      zetaLogLe := hKey5
      betaLogLe2 := hα
      absLogLe := hNumAbs
      monomialBound := hSlice
      radicalLower := hAux5
      radical := hMemRadical
      denIntLogLe := hBezoutDen
      auxLogLe := hBezoutLog }

end ArithmeticCore.Gadget
