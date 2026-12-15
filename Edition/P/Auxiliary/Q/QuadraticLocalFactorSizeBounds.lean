/- Reading edition
Derives two local factor bounds with size 1000(x + 2)²(s + 1), allowing the initial
parameter to increase from x′ to x.
-/

module

public import P.Auxiliary.S.SelectorGadgetSpecifications
import P.Auxiliary.P.PairGadgetFromFourVertexFactors
import P.Auxiliary.T.TaggedGadgetFromFourVertexFactors

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
variable [Val] {D i x x' w s : ℕ} {p : GadgetParams}
theorem local_factor_bound_of_le (h : HasFourVertexRepresentation D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    HasPairGadget D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (FourVertexGadgets.reduced_data_of_four_vertex_rep h).elim fun S => FourVertexGadgets.has_pair_gadget_of_vertex_data S hx hs
theorem local_factor_bound (h : HasFourVertexRepresentation D i p x w s) (hs : w ≤ s) : HasTaggedGadget D i p x w (1000 *
    (x + 2) ^ 2 * (s + 1)) :=
  (FourVertexGadgets.reduced_data_of_four_vertex_rep h).elim fun S => FourVertexGadgets.has_tagged_gadget_of_vertex_data S hs

end AuxiliaryTheory.SignedSumProduct
