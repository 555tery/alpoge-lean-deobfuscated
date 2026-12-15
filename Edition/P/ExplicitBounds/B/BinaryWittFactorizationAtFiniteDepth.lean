/- Reading edition
Uses separated Witt linear factors to obtain the finite-depth factorization conditions for
homogeneous binary forms with squarefree reduction and nonvanishing leading coefficient.
-/

import P.ExplicitBounds.S.SquarefreeBinaryWittFactorization

section

noncomputable section
namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem binary_witt_factorization_at_depth : wittFactorizationStatement := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := exists_separated_witt_linear_factors p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : wittEvalForm p n F = eval₂Hom
      (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))))
      (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p))
          (MvPolynomial.map (Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) F) := by
    rw [wittEvalForm, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hProdEq : wittEvalForm p n F = ∏ i, linearWittForm p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [linearWittForm]
  rw [hProdEq]

end ArithBounds.RothTheorem2
