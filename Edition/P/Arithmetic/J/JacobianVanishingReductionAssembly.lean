/- Reading edition
Combines a bounded construction for Witt polynomial evaluations with three auxiliary
hypotheses and the unit Jacobian vanishing criterion to derive a further reduction.
-/

import P.Arithmetic.F.FilteredWittCoordinateInverseStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

theorem tangent_substitution_filtration : BoundedWittTranslationInverse → ActiveKeySubstitutionBound → PerturbedWittJetBound →
    DirectionalSegmentCoeffBound → JacobianThickeningVanishing → TangentSubstitutionFiltration := by
  intro hC hL hO hR hAvoid3 p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    hSmall36 hxv hu hSetAux hI hA
  by_cases hkLt5 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have hQNonneg := hAvoid3 p m t k K S σ ν ρ Q x hkLt5 hSmall36 (IsUnit.of_mul_eq_one _ ha')
    subst hQNonneg
    have h0 : segmentPoint p m x v (0 : JetCoeffIndex K (m + 1) (σ ⊕ ν)) = 0 := by simp [segmentPoint]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have hTransc3 : t ≤ k := Nat.le_of_not_lt hkLt5
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk hTransc3 hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        hSetAux hI')
      (fun I' hI' hSlotAdd => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ hSmall36
        (fun l => (hxv l).1) hu hg hI' hSlotAdd) hI hA

end ArithmeticCore.FixedDegree2
