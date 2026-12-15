/- Reading edition
Shows evaluation commutes with substituting constants into an option-indexed polynomial
and combines size, derivation, analyticity and minimal coefficient inputs to obtain a
bounded inverse at a root.
-/

module
public import P.Arithmetic.J.JacobianDerivationLiftPrerequisites

public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2

namespace RootInverseBound

theorem aeval_aeval_option_elim2 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end RootInverseBound

theorem bounded_inverse_of_components : HomogeneousLiftAssembly := by
  intro hInvSize hDerivationAux hAnalyticOn hConstDef2 hESpec3 ι F _ _ _ _ T ρ x h g hx ⟨W, hWNeZero, hNatDeg2, hW⟩
  obtain ⟨β, hHNonneg, hEvalBound7, hMin2⟩ := hConstDef2 ι T W g hWNeZero hNatDeg2
  obtain ⟨D, hD⟩ := hDerivationAux ι T ρ
  refine ⟨(splitOptionPolynomial T W).coeff β, hHNonneg, hEvalBound7, ?_⟩
  rw [← RootInverseBound.aeval_aeval_option_elim2]
  have key := hAnalyticOn (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (restrictedJacobian2 T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (splitOptionPolynomial T W)) β
    (fun j => hx.1 j j.2) (hInvSize ι F T ρ x hx) (fun k j => hD k j) ((hESpec3 ι T ρ h W).trans hW)
    (fun β' hβ' => hMin2 β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
