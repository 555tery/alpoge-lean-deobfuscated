/- Reading edition
Proves the reduction statement for standard charts by passing through a finite algebraic
extension generated over L(t) and transferring valuation data to the residue setting.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField

theorem place_value_criterion : PlaceValueCriterion := by
  intro c hR L Ω _ _ _ t hb b a ha
  have hfin : FiniteDimensional L⟮t⟯ (IntermediateField.adjoin L⟮t⟯ {a}) :=
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral
  let N : FiniteIntermediateField L t := ⟨IntermediateField.adjoin L⟮t⟯ {a}, hfin⟩
  obtain ⟨hApproxCtl, π, -, -, hValEq⟩ := hR L Ω t hb N
  have hmem : ∀ x ∈ L⟮t⟯, x ∈ N.1 := fun x hx => N.1.algebraMap_mem ⟨x, hx⟩
  have htReal2 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.positiveOrderInf N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.positiveOrderInf N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ x ∈ N.1, size2 (b.1 x) = 0 := fun x hx => by
      rw [show x = ((⟨x, hx⟩ : N.1) : Ω) from rfl, hValEq b ⟨x, hx⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t htReal2] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 :=
        N.1.sub_mem htReal2 (hmem _ (IntermediateField.algebraMap_mem L⟮t⟯ c'))
      rw [hz _ hm] at hc'; norm_num at hc'
  have := hApproxCtl
  let a' : N.1 := ⟨a, IntermediateField.mem_adjoin_simple_self L⟮t⟯ a⟩
  have hlg : 0 ≤ size2 (b.1 a) := by
    unfold size2
    exact neg_nonneg.mpr (Real.log_nonpos (by positivity) (by exact_mod_cast ha))
  have hControl4 : (π b).OrderAtLeast3 0 a' := by
    right
    have h := hValEq b a'
    change size2 (b.1 a) = _ at h
    rw [h] at hlg
    exact_mod_cast nonneg_of_mul_nonneg_left hlg hpos
  have h1 := c.valMul L N.1 (π b) a' hControl4
  refine ⟨(π b).val a', ?_⟩
  have hcoe : a - algebraMap L Ω ((π b).val a') = ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω) := rfl
  rw [hcoe]
  rcases h1 with h0 | h1
  · rw [h0]; simp
  · have h := hValEq b (a' - algebraMap L N.1 ((π b).val a'))
    have hl : 0 < size2 (b.1 ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω)) := by
      rw [h]
      have : (1 : ℝ) ≤ ((π b).order3 (a' - algebraMap L N.1 ((π b).val a')) : ℝ) := by exact_mod_cast h1
      nlinarith
    by_contra hn
    rw [not_lt] at hn
    have : size2 (b.1 ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω)) ≤ 0 := by
      unfold size2
      exact neg_nonpos.mpr (Real.log_nonneg (by exact_mod_cast hn))
    linarith

end ArithmeticCore.ValuedFunctionFields
