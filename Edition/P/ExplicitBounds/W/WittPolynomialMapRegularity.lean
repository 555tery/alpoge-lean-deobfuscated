/- Reading edition
Combines the polynomial map property modulo a stabilizer with four further properties of
Witt coordinates over fields of characteristic p.
-/

import P.ExplicitBounds.W.WittCorrectionOperatorWeightBounds
import P.ExplicitBounds.W.WittCorrectionRelationWeightProducts
import P.ExplicitBounds.W.WittRelationDerivativeBounds
import P.ExplicitBounds.F.FrobeniusDerivativeDenominatorBounds
import P.ExplicitBounds.W.WittCoordinateRenaming
import P.ExplicitBounds.W.WeightedWittHomogenization

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem witt_denominator_clearing_operator (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : Construction6.WittDenominatorClearingOperator p K n den num := by
  intro c t hn ht hden hnum hNumDen
  exact ⟨clearedTaylorOperator p K n den num t, fun N A => correction_mul_left_polynomial den num t N A,
    correction_one_eq_den_pow den num hn ht,
    fun τ t₀ γ A h0 hτ hA => correction_weight_le den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => correction_relation_weight_bound den num hn ht hden hnum hNumDen hb hA hV⟩

theorem jump_iterate_property : Construction6.wittToolkit := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => witt_denominator_clearing_operator p K n α β den num, witt_derivative_weight_bound p K n,
      witt_derivative_estimate p K n,
    witt_reindex_properties p K n, clear p K n⟩

end ArithBounds.WittRegularity
