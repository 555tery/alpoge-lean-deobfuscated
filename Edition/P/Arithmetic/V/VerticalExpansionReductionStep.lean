/- Reading edition
Reduces a vertical expansion statement to tensor box data and auxiliary bounds, combining
several hypotheses about operators, expansions and parameters into the reduction.
-/

import P.Arithmetic.A.AbstractTraceIdentityStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

theorem local_formula_of_tau_identities : LocalFormulaOfInputs := by
  intro hb hc hw he k A B ι _ _ _ Y n boxTensor Γ π D e r q T T₀ T₁ T₂ α α₀ α₁ α₂ N τ hg h h₀ h₁ h₂ hT hα hτ
  obtain ⟨s, hs, hRealization⟩ := he k A B ι Y n boxTensor Γ π D e r q T α N τ hg h hα hτ
  obtain ⟨D', N', b⟩ := h.hExistsBound6
  obtain ⟨D₀, N₀, b₀⟩ := h₀.hExistsBound6
  obtain ⟨D₁, N₁, b₁⟩ := h₁.hExistsBound6
  obtain ⟨D₂, N₂, b₂⟩ := h₂.hExistsBound6
  have up : ∀ {U E n'}, Y.HasBoundedShift U E n' → E ⊆ D' ∪ D₀ ∪ D₁ ∪ D₂ → n' ≤ N' + N₀ + N₁ + N₂ →
      Y.HasBoundedShift U (D' ∪ D₀ ∪ D₁ ∪ D₂) (N' + N₀ + N₁ + N₂) := fun u h1 h2 => ((hb k A B Y).2.2 _ _ _ u).1 _ _ h1 h2
  have c := up b (fun x hx => by simp [hx]) (by omega)
  have c₀ := up b₀ (fun x hx => by simp [hx]) (by omega)
  have c₁ := up b₁ (fun x hx => by simp [hx]) (by omega)
  have c₂ := up b₂ (fun x hx => by simp [hx]) (by omega)
  have e1 := (hc k A B Y s T T _ _ hs c c).1
  have e2 := (hc k A B Y s _ _ _ _ hs (((hb k A B Y).2.2 _ _ _ c₀).2.1 _ c₂)
    (((hb k A B Y).2.2 _ _ _ c).2.1 _ c₁)).1
  have e3 := hw k A B Y s n _ _ _ _ hs h₀ h₂
  have hEstimate12 := hw k A B Y s n _ _ _ _ hs h h₁
  rw [← hT, e1] at e2
  push_cast at hRealization ⊢
  linear_combination 6 * e2 + e3 + hEstimate12 - 6 * hRealization

end ArithmeticCore.ValuedFunctionFields.Conjugation
