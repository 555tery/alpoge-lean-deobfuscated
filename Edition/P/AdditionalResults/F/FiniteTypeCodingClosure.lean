/- Reading edition
Combines primitive recursive list enumerations and code manipulation results to establish
closure rules for finite types and their encoded elements.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
import P.AdditionalResults.P.PrimitiveRecursiveFiniteCodeRanges

set_option autoImplicit false
namespace Complexes.FiniteTypeCoding
open FirstOrder3

theorem sort_closure_properties : IndexTypeClosure := by
  intro Γ ι _ κ _ n
  refine ⟨bounded_mem_iff_primrec_list_range.2 primrec_list_range_unit, fun h => bounded_mem_iff_primrec_list_range.2 (primrec_list_range_fin h), fun h => ⟨bounded_mem_iff_primrec_list_range.2 (bounded_mem_iff_primrec_list_range.1 h).opt, fun h' => bounded_mem_iff_primrec_list_range.2 ((bounded_mem_iff_primrec_list_range.1 h).encodes_fn h'),
    fun h' => ⟨bounded_mem_iff_primrec_list_range.2 ((bounded_mem_iff_primrec_list_range.1 h).encodes_prod_map (bounded_mem_iff_primrec_list_range.1 h')), bounded_mem_iff_primrec_list_range.2 ((bounded_mem_iff_primrec_list_range.1 h).encodes_sum_map (bounded_mem_iff_primrec_list_range.1 h'))⟩⟩, fun _ => .rfl,
    fun v => primrec_pair_code_iff (u := fun a => NatCoded.cd (v a).1) (v := fun a => NatCoded.cd (v a).2), fun w i h h' => ?_,
    fun v h => ⟨exists_primrec_comp Primrec.succ h, (exists_primrec_comp primrec_encode_inl h :), (exists_primrec_comp prob h :), fun v' h' => ?_, fun A h' => exists_primrec_comp_two primrec_encode_getD h' h⟩, _, Primrec.const 0, fun _ => rfl⟩
  · obtain ⟨g, p, q⟩ := exists_primrec_comp_two (primrec_decode_list_getD 0) h h'
    exact ⟨g, p, fun a => (apply_eq_decode_ofFn_getD (NatCoded.cd ∘ w a) (i a)).trans (q a)⟩
  · obtain ⟨g, p, q⟩ := h
    obtain ⟨g', p', q'⟩ := h'
    exact ⟨_, Primrec.eq.comp p p', fun a => by rw [← q, ← q']; exact NatCoded.inj.eq_iff.symm⟩

end Complexes.FiniteTypeCoding
