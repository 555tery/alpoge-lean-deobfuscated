/- Reading edition
Extracts a finite positivity criterion from the assumed existence of bounds and applies a
second implication to obtain the stated positivity conclusion.
-/

module
public import P.Roth.S.SimpleRecurrencePositivityCriteria
public import P.Roth.I.IntegerRecurrencePositivityDecision

public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem positivity_of_finite_criterion (hEffective3 : ComputableNonnegativityBounds) (hInput15 : positivityDecisionFromFiniteBound) :
    positivityDecisionFromConstant := by
  intro hA C hCAux hC
  obtain ⟨_, N', _, hN', _, hfin⟩ := hEffective3 hA C hCAux hC
  exact hInput15 N' hN' hfin

end ArithmeticCore.Roth2.Subspace2
