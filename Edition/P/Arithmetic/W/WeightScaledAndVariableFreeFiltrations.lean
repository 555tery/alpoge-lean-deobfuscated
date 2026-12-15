/- Reading edition
Defines a rescaled weight filtration on Witt coordinate polynomials and a filtration of
polynomials avoiding a given variable, then uses them to prove existence of a truncated
Witt inverse with weight control.
-/

module
public import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements
public import P.Arithmetic.W.WittGeometricInverseAndHomogenization

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace BoundedWittInverseNumerator

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def scaledWeightFiltration5 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F γ := (weightAtMost p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := pow_mem_weight_le (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (weightAtMost p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mul_mem_weightAtMost (p := p) ha hb
    show a * b ∈ weightAtMost p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def variableExclusionFiltration (u : CoordIndex dep) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end BoundedWittInverseNumerator

theorem bounded_witt_inverse_numerator : BoundedWittInverseNumerator := by
  intro p _ K _ _ ι dep m y
  refine ⟨ArithmeticCore.UniformSelection.IsSplitGadget.wittInverseNumerator (m + 1) y, ?_, ?_, ?_⟩
  · rw [ArithmeticCore.UniformSelection.IsSplitGadget.truncate_mul_inverse_numerator]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WittAuxiliary.HasWittDegreeBound (BoundedWittInverseNumerator.scaledWeightFiltration5 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ weightAtMost p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := ArithmeticCore.UniformSelection.IsSplitGadget.inverse_numerator_degree_bound (m + 1) hI j hj
    change _ ∈ weightAtMost p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact ArithmeticCore.UniformSelection.IsSplitGadget.inverse_numerator_degree_bound (Φ := BoundedWittInverseNumerator.variableExclusionFiltration K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end ArithmeticCore.Gadget.MonicPolynomialData
