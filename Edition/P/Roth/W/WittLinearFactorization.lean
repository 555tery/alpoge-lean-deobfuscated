/- Reading edition
Lifts a squarefree homogeneous binary integer form modulo a prime into pairwise
non-proportional Witt-vector linear factors over the residue closure.
-/

module
public import P.Roth.W.WittLinearFactorSplitting

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem witt_linear_factorization : TruncatedWittLinearFactorization := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := exists_witt_linear_factorization p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : binaryFormWittEval p n F = eval₂Hom (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p)
      (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))))
      (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) (MvPolynomial.map (Int.castRingHom
          (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) F) := by
    rw [binaryFormWittEval, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hProdEq : binaryFormWittEval p n F = ∏ i, wittLinearForm p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [wittLinearForm]
  rw [hProdEq]

end ArithmeticCore.Roth2
