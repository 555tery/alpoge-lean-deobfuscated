/- Reading edition
States effective and computable height bounds for roots of monic polynomials with
homogeneous binary-form coefficients under a discriminant-type condition, deriving both
from corresponding imported statements.
-/

import P.Arithmetic.P.PrimeSelectionAndGramBoundAssembly

namespace ArithmeticCore.BinaryFormRootHeights
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure WeightedMonicForm (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def normInAdjoinRoot (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def coefficientPartialDerivative (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def weightedDirectionalDerivative (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * coefficientPartialDerivative 0 G + C (MvPolynomial.C β) * coefficientPartialDerivative 1 G + C lm * derivative G
structure WeightedCurveData (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : WeightedMonicForm a N G
  lam : lm.IsHomogeneous (a - 1)
  geometricallyIrreducible : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ normInAdjoinRoot G (derivative G) →
      h ∣ normInAdjoinRoot G (weightedDirectionalDerivative G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def multivariateCoeffHeightSum (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, StatementData.ht (P.coeff m)
noncomputable def nestedCoeffHeightSum (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, multivariateCoeffHeightSum (G.coeff i)
end
def weightedCurveHeightBound (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), WeightedCurveData a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    StatementData.ht t ≤ A * (1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β +
        multivariateCoeffHeightSum lm + Real.log |(discr F : ℝ)|)
def EffectiveRootHeightBound : Prop := ∀ a N d : ℕ, ∃ A : ℝ, weightedCurveHeightBound a N d A
def ComputableRootHeightBound : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, weightedCurveHeightBound a N d (A (a, N, d))

theorem additional_window_estimate_of_laws {a N d : ℕ} {A : ℝ} (h : ArithmeticCore.D.weightedCurveHeightBound a N d A) :
    weightedCurveHeightBound a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.geometricallyIrreducible, hD.R⟩ s t hst

theorem effectiveBound_of_imported (h : ArithmeticCore.D.weightedCurveHeightBoundExists) : EffectiveRootHeightBound :=
    fun a N d => (h a N d).imp fun _ => additional_window_estimate_of_laws

theorem computableBound_of_imported (h : ArithmeticCore.D.computableWeightedCurveHeightBound) : ComputableRootHeightBound := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => additional_window_estimate_of_laws (hc a N d)⟩

end ArithmeticCore.BinaryFormRootHeights
