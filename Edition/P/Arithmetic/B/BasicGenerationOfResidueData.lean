/- Reading edition
Proves the basic generation property directly, without using the bounded fibers
hypothesis, from general facts about places above a valuation ring containing the
rationals.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.C.ComponentResidueFunctionField
import P.Arithmetic.C.CompositeValuationSubringSpecs

namespace ArithmeticCore.Pipeline

theorem basic_generated_holds (_h : HypBoundedFibers) : ResidueAndCompositeValuationProperties := by
  intro K L _ _ _ _ _ _ W hW
  have h1 := ComponentValuations.residueField_isAlgClosed2 W
  have h2 := ComponentValuations.residueField_charZero W hW
  refine ⟨h1, h2, fun V => ⟨ComponentValuations.residue_field_has_graph_size_bound V, ComponentValuations.exists_scalar_valuation_eq V, ComponentValuations.label_symmetry_iff_transcendental_residue V,
    fun x hx => ⟨ComponentValuations.transcendental_of_residue_transcendental2 V hx, ComponentValuations.aeval_mem_iff_coeff_mem V hx⟩⟩, fun b => ?_, fun Q => ComponentValuations.place_composite_above_and_spec Q⟩
  have := ComponentValuations.residue_field_has_graph_size_bound b.1
  exact ComponentValuations.branch_ring_above_and_spec b

end ArithmeticCore.Pipeline
