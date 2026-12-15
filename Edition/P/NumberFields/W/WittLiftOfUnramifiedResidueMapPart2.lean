/- Reading edition
Constructs a Witt vector lift of a residue homomorphism when the rational prime lies
outside the square of its kernel, using a simple characteristic polynomial root.
-/

import P.NumberFields.C.ComplementaryIdealAndResidueGeneratorPart2
import P.NumberFields.S.SimpleResidueRootFromIdealFactorizationPart2
import P.NumberFields.S.SimpleRootLiftingToWittVectorsPart2
import P.NumberFields.F.FullDegreeFromSimpleResidueRootPart2
import P.NumberFields.W.WittHomFromCharacteristicRootPart2
import P.NumberFields.R.ResidueHomEqualityFromGeneratorPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

theorem exists_witt_lift_of_unramified : WittLiftOfUnramifiedResidue := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, hJProp, hJSpan, hθ, hThetaGen, hgen⟩ := exists_complement_and_generator P ψ hP
  obtain ⟨hr, hd⟩ := generator_is_simple_charpoly_root P ψ J θ hJProp hJSpan hθ hThetaGen hgen
  obtain ⟨β, hβ, hBetaEq⟩ := exists_witt_lift_of_simple_root P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := exists_witt_hom_of_charpoly_root P θ (minpoly_degree_of_simple_root P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, residue_hom_ext_of_generator P _ ψ J θ hJProp hθ hThetaGen hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, hBetaEq]

end ArithmeticCore.NumberFields
