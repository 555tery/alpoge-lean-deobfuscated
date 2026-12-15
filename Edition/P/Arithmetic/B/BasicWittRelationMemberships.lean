/- Reading edition
Proves the basic relation memberships for the stacked Witt family by rewriting Frobenius
lifts of monomials as Frobenius constant coefficients and pushing evaluation through
variable pullbacks.
-/

module
public import P.Arithmetic.W.WittDeterminantVanishingSteps

public section

noncomputable section
namespace ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure

namespace BasicRelationMemberships

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def iteratedFrobeniusCoeff3 (ι : Type) : WittVector p (JetCoeffIndex K n ι) →+* JetCoeffIndex K n ι :=
  (iterateFrobenius (JetCoeffIndex K n ι) p (n - 1)).comp WittVector.constantCoeff

theorem iteratedFrobeniusCoeff_apply3 {ι : Type} (x : WittVector p (JetCoeffIndex K n ι)) :
    iteratedFrobeniusCoeff3 p K n ι x = x.coeff 0 ^ p ^ (n - 1) := by
  simp [iteratedFrobeniusCoeff3, iterateFrobenius_def, WittVector.constantCoeff_apply]

theorem frobeniusLift_X_eq {ι : Type} (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => n) K (X l) = iteratedFrobeniusCoeff3 p K n ι (wittVariables p (fun _ : ι => n) K l) := by
  simp [wittFrobeniusSubstitution, iteratedFrobeniusCoeff_apply3]

theorem frobeniusLift_rename_monomial_eq {σ ι : Type} (v : σ → ι) (s : σ →₀ ℕ) :
    wittFrobeniusSubstitution p (fun _ : ι => n) K (rename v (monomial s (1 : K))) =
      iteratedFrobeniusCoeff3 p K n ι (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => n) K (v l)) (monomial s 1)) := by
  rw [eval₂_monomial, monomial_eq]
  simp [map_finsuppProd, frobeniusLift_X_eq]

omit [CharP K p] in
theorem map_pull_wittVariables {σ ι : Type} (e : σ → ι) (s : σ) :
    WittVector.map (pull p K n e).toRingHom (wittVariables p (fun _ : σ => n) K s) = wittVariables p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [wittVariables, pull, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [wittVariables, h]

omit [CharP K p] in
theorem map_pull_evalWittPolynomial {σ ι α : Type} (e : σ → ι) (x : α → WittVector p (JetCoeffIndex K n σ))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom (evalWittPolynomial p K x P) =
      eval₂ (WittVector.map C) (fun l => WittVector.map (pull p K n e).toRingHom (x l)) P := by
  rw [evalWittPolynomial, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  ext y j
  simp [WittVector.map_coeff, algebraMap_eq]

omit [Fact p.Prime] [CharP K p] in
theorem relationSpace_mono7 {ι κ : Type} {k₀ k : ℕ} (h : k₀ ≤ k) (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) :
    relationSpace p K n k₀ r ≤ relationSpace p K n k r :=
  Submodule.map_mono (inf_le_inf_left _ (restrictSupport_mono K
    (Set.ofPred_subset_ofPred.2 fun _ ha => ha.trans (by exact_mod_cast h))))

end BasicRelationMemberships

open BasicRelationMemberships in
theorem basic_relation_memberships_holds : BasicRelationsFromConstCoeff := by
  intro jump_iterate_property hPlaceBound4 p _ K α β σ μ _ _ _ _ _ n d k a E den num e u mon hn hk i
  have hb := fun q => hPlaceBound4 p K n k (stackedRelationFamily p K n den num e u a E mon) q hn hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (.inr (.inl false), i)
    rw [← iteratedFrobeniusCoeff_apply3] at h
    simp only [stackedRelationFamily, clearedSubstitution, eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, map_sub, map_mul] at h
    simp only [auxVariableFrobenius, copyDenominatorFrobenius, frobeniusLift_X_eq, ← iteratedFrobeniusCoeff_apply3]
    convert h using 3
    rfl
  · have h := hb (.inr (.inl true), i)
    rw [← iteratedFrobeniusCoeff_apply3] at h
    simp only [stackedRelationFamily, clearedSubstitution, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, map_sub, map_mul, map_pow] at h
    simp only [auxVariableFrobenius, frobeniusLift_X_eq]
    exact h
  · intro b j
    have h := hb (.inr (.inr (b, j)), i)
    rw [← iteratedFrobeniusCoeff_apply3] at h
    simp only [stackedRelationFamily, clearedSubstitution, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_rename, map_sub, map_mul,
      map_add] at h
    simp only [auxVariableFrobenius, copyFormFrobenius, frobeniusLift_X_eq, frobeniusLift_rename_monomial_eq]
    convert h using 4
    rfl
  · intro k₀ hk₀
    have hinj : Function.Injective fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    have hInjective : Function.Injective fun l : β => ((.inl l : β ⊕ Bool ⊕ μ × μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    refine le_trans (((jump_iterate_property p K n).2.2.2.1 _ hinj).2.2.2.2 _ (rel p K n (den i) (num i))
      (stackedRelationFamily p K n den num e u a E mon) k₀ hInjective fun l j _ => ?_) (relationSpace_mono7 p K n hk₀ _)
    congr 1
    simp only [rel, map_sub, map_mul, map_pull_evalWittPolynomial, map_pull_wittVariables, stackedRelationFamily, clearedSubstitution, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_rename]
    rfl

end ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
