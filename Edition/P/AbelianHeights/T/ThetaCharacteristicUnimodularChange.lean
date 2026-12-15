/- Reading edition
Proves theta functions with real characteristics are invariant under conjugating τ by a
unimodular integer matrix when the characteristics transform by the transpose and inverse,
by reindexing the lattice.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

private lemma int_mulVec_cast {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    (fun j => (((A *ᵥ n) j : ℤ) : ℂ)) =
      A.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (n j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private lemma ofReal_mulVec2 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    (fun j => (((A *ᵥ x) j : ℝ) : ℂ)) =
      A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private def transposeMulVecEquiv {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun m := (U⁻¹)ᵀ *ᵥ m
  left_inv n := by
    show (U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ n) = n
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv m := by
    show Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ m) = m
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

theorem theta_unimodular_invariance : thetaUnimodularFormula := by
  intro g τ _ U hU α β
  set realMatrix := U.map (Int.cast : ℤ → ℝ) with hContainment
  set DifferentialHeightBounds := U.map (Int.cast : ℤ → ℂ) with hFamilyAux4
  have hComplexMap : realMatrix.map (Complex.ofReal : ℝ → ℂ) = DifferentialHeightBounds := by
    simp [hContainment, hFamilyAux4, Matrix.map_map, Function.comp_def]
  have hDetUnit : IsUnit realMatrix.det := by
    have h := hU.map (Int.castRingHom ℝ)
    rw [RingHom.map_det] at h
    exact h
  have hβ : realMatrix *ᵥ (realMatrix⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv realMatrix hDetUnit, one_mulVec]
  unfold thetaRealCharacteristic
  conv_rhs => rw [← (transposeMulVecEquiv U hU).tsum_eq]
  congr 1
  funext n
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  have hshift : (fun j => ((((transposeMulVecEquiv U hU) n) j : ℤ) : ℂ) +
      (((realMatrixᵀ *ᵥ α) j : ℝ) : ℂ)) = DifferentialHeightBoundsᵀ *ᵥ u := by
    have h1 := int_mulVec_cast Uᵀ n
    have h2 := ofReal_mulVec2 realMatrixᵀ α
    rw [transpose_map] at h1 h2
    rw [← hFamilyAux4] at h1
    rw [hComplexMap] at h2
    change (fun j => (((Uᵀ *ᵥ n) j : ℤ) : ℂ) + (((realMatrixᵀ *ᵥ α) j : ℝ) : ℂ)) = _
    funext j
    rw [congrFun h1 j, congrFun h2 j, ← Pi.add_apply, ← mulVec_add]
    rfl
  have hMulVecEq : DifferentialHeightBounds *ᵥ (fun j => (((realMatrix⁻¹ *ᵥ β) j : ℝ) : ℂ)) = fun j => (β j : ℂ) := by
    have h3 := ofReal_mulVec2 realMatrix (realMatrix⁻¹ *ᵥ β)
    rw [hComplexMap, hβ] at h3
    exact h3.symm
  have hq : u ⬝ᵥ (DifferentialHeightBounds * τ * DifferentialHeightBoundsᵀ) *ᵥ u = (DifferentialHeightBoundsᵀ *ᵥ u) ⬝ᵥ τ *ᵥ (DifferentialHeightBoundsᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hl : (DifferentialHeightBoundsᵀ *ᵥ u) ⬝ᵥ (fun j => (((realMatrix⁻¹ *ᵥ β) j : ℝ) : ℂ)) =
      u ⬝ᵥ fun j => (β j : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hMulVecEq]
  rw [hshift, hq, hl]

end ArithmeticCore.AbelianHeights2
