/- Reading edition
Proves the value group step by approximating elements at a finer level and showing
elements of the adjoined field lie in the level's valuation ring.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField

theorem value_group_step : ValueGroupStep := by
  intro c hR L Ω _ _ _ t hb N b
  obtain ⟨hApproxCtl, π, -, -, hValEq⟩ := hR L Ω t hb N
  have hmem : ∀ a ∈ L⟮t⟯, a ∈ N.1 := fun a ha => N.1.algebraMap_mem ⟨a, ha⟩
  have htReal2 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.positiveOrderInf N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.positiveOrderInf N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ a ∈ N.1, size2 (b.1 a) = 0 := fun a ha => by
      rw [show a = ((⟨a, ha⟩ : N.1) : Ω) from rfl, hValEq b ⟨a, ha⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t htReal2] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 := by
        refine N.1.sub_mem htReal2 (hmem _ ?_)
        exact IntermediateField.algebraMap_mem L⟮t⟯ c'
      rw [hz _ hm] at hc'; norm_num at hc'
  refine ⟨hpos, ?_, fun a ha => ⟨(π b).order3 ⟨a, ha⟩, hValEq b ⟨a, ha⟩⟩⟩
  have := hApproxCtl
  obtain ⟨z, hz⟩ := c.valNeZero L N.1 (π b)
  refine ⟨z, z.2, ?_⟩
  rw [hValEq b z, hz]
  simp

end ArithmeticCore.ValuedFunctionFields
