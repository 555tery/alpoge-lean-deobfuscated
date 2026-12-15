/- Reading edition
Constructs complex maps extending a compatible family of rational linear maps between
period matrices so that pulling back and taking products preserves the function regularity
predicate and translation invariance.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.T.ThetaTranslationAndProductRealization
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

open AbelianVarietyArithmetic Hypotheses Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {A B C : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A}
variable {l : ℕ}

theorem exists_product_pullback_maps {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace n'} {N : ℕ} (h : EquivariantBasisChanges Ω Ω' φ N)
    (hPos22 : CellAssignment Ω) (hCellOmegaPrime : CellAssignment Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (withTensor a) = withTensor (φ i a)) ∧
      ∀ F, IsHolomorphicAtIdentity Ω' 1 F → IsHolomorphicAtIdentity Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, translateWitt 1 (withTensor (φ i w)) F = F) →
        translateWitt 1 (withTensor w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => exists_continuous_real_extension (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => denseRange_withTensor.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, sym_withTensor]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨IsHolomorphicAtIdentity.abelianProd hPos22 (l := fun _ => 1) (fun _ => hCellOmegaPrime)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => denseRange_withTensor.induction_on
      (p := fun x => remaining_condition Ω' (T i x) = A i *ᵥ remaining_condition Ω x) x
      (isClosed_eq (by unfold Transcendence.K.remaining_condition hcLe2; fun_prop) (by unfold Transcendence.K.remaining_condition hcLe2; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [Transcendence.K.translateWitt, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end diagonalEqualizer.stepFiber

end
