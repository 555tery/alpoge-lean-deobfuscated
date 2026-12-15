/- Reading edition
Shows that a denominator with nonzero zeroth Witt coefficient at some evaluation has
nonzero associated Frobenius power for positive truncation length.
-/

module
public import P.Arithmetic.W.WittAuxiliaryNormDivisibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

namespace DenominatorFrobeniusPowerNonzero

theorem coeff_zero_eval2 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem eval_witt_denominator_constant_coeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [evalWittPolynomial, coe_eval₂Hom, coeff_zero_eval2, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, coeff_zero_eval2]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [wittVariables, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end DenominatorFrobeniusPowerNonzero

open DenominatorFrobeniusPowerNonzero in
theorem denominator_frobenius_power_ne_zero : DenominatorFrobeniusPowerNonzero := by
  intro p _ K _ n α β den x hn hx hEq
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) hEq
  rw [denominatorFrobeniusPower, map_pow, eval_witt_denominator_constant_coeff p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
