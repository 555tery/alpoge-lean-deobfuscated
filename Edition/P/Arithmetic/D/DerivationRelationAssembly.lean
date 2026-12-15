/- Reading edition
Combines implicit differentiation and generic root specialization with conditional
spanning, tangency and integrality results to establish the joint derivation statement.
-/

module
public import P.Arithmetic.D.DerivationAndIntegralRelationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

theorem derivation_relations_of_components (hEvalFormula4 : DerivationEvalFormula) (hroots : GenericRootVanishingTransfer) (hSpanning2 : DerivationSpanningAssembly)
    (htan : DerivationTangencyAssembly) (hint : IntegralRelationsAssembly) : genericGeneratorsFromIntegralEquation := by
  intro place hPlace ext a G G' hG hGPrime γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, hDSpec⟩ := hSpanning2 hPlace hEvalFormula4 γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place hPlace ext hEvalFormula4 hroots a G G' hG hGPrime γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, hDSpec, ?_⟩
  intro S' _ _ t' evalMap _ hRegular b
  exact ⟨htan hPlace ext hEvalFormula4 hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' evalMap hRegular,
    fun I y hI hYProp l => (hq b).2 S' t' evalMap hRegular I y hI hYProp l⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
