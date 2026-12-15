/- Reading edition
Shows that polynomial relations among lifted modular forms and E4, E6 persist after
applying a field automorphism σ and permuting forms whose q-expansion coefficients σ
permutes compatibly.
-/

module
public import P.Arithmetic.W.WeightedModularAlgebraGaloisCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults StatementData UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace GaloisRelationsTransfer

noncomputable def galoisTwistedGenerators {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (j : ι ⊕ Fin 2) : ℂ :=
  σ (weightedGenerators k g (Sum.map (⇑u⁻¹) id j) x)

theorem aeval_galoisTwisted {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    MvPolynomial.aeval (galoisTwistedGenerators k g σ u x) P =
      σ (MvPolynomial.aeval (weightedGenerators k g)
        (MvPolynomial.rename (Sum.map (⇑u⁻¹) id) (P.map (σ.symm : ℂ →+* ℂ))) x) := by
  have key : (MvPolynomial.aeval (galoisTwistedGenerators k g σ u x) : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom =
      (σ : ℂ →+* ℂ).comp ((Pi.evalRingHom (fun _ : ℍ × ℂ => ℂ) x).comp
        ((MvPolynomial.aeval (weightedGenerators k g)).toRingHom.comp
          ((MvPolynomial.rename (Sum.map (⇑u⁻¹) id)).toRingHom.comp
            (MvPolynomial.map (σ.symm : ℂ →+* ℂ))))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      simp [galoisTwistedGenerators]
  exact congrArg (fun F : MvPolynomial (ι ⊕ Fin 2) ℂ →+* ℂ => F P) key

theorem aeval_galoisTwisted_eq_zero (hMulTZeroEqHalf : GaloisConjugateRelations) {N : ℕ} {ι : Type} [Fintype ι] {k : ι → ℕ}
    {g : ∀ i, ModularForm (Gamma N) (k i)} {σ : ℂ ≃+* ℂ} {u : Equiv.Perm ι} (x : ℍ × ℂ) (hN : 1 ≤ N)
    (hk : ∀ i, k (u i) = k i)
    (hcoeff : ∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m)
    {P : MvPolynomial (ι ⊕ Fin 2) ℂ} (hP : MvPolynomial.aeval (weightedGenerators k fun i => g i) P = 0) :
    MvPolynomial.aeval (galoisTwistedGenerators k (fun i => g i) σ u x) P = 0 := by
  have hk' : ∀ i, k (u⁻¹ i) = k i := fun i => by
    simpa using (hk (u⁻¹ i)).symm
  have hg : ∀ a b, a = b → ∀ m, (qExpansion N (g a)).coeff m = (qExpansion N (g b)).coeff m := by
    rintro a b rfl m
    rfl
  have hCoeffEq5 : ∀ i m, σ.symm ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u⁻¹ i))).coeff m := by
    intro i m
    rw [RingEquiv.symm_apply_eq, hcoeff]
    exact hg _ _ (by simp) m
  have h := hMulTZeroEqHalf N ι k g σ.symm u⁻¹ hN hk' hCoeffEq5 P hP
  rw [aeval_galoisTwisted]
  rw [h]
  simp

end GaloisRelationsTransfer

open GaloisRelationsTransfer in
theorem galois_conjugate_relations : GaloisRelationsTransfer := by
  intro hMulTZeroEqHalf N ι _ k g σ u τ μ hN hk hcoeff
  set coneGenerators := weightedGenerators k fun i => g i
  let Φ : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (galoisTwistedGenerators k (fun i => g i) σ u (τ, μ))
  have hA : weightedModularAlgebra k (fun i => g i) = (MvPolynomial.aeval coneGenerators).range :=
    Algebra.adjoin_range_eq_range_aeval ℂ coneGenerators
  let f : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] weightedModularAlgebra k (fun i => g i) :=
    (Subalgebra.equivOfEq _ _ hA).symm.toAlgHom.comp (MvPolynomial.aeval coneGenerators).rangeRestrict
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hA).symm.surjective.comp (MvPolynomial.aeval coneGenerators).rangeRestrict_surjective
  have hVal2 : ∀ P, (f P : ℍ × ℂ → ℂ) = MvPolynomial.aeval coneGenerators P := fun P => rfl
  have hKer : RingHom.ker f.toRingHom ≤ RingHom.ker Φ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : MvPolynomial.aeval coneGenerators P = 0 := by
      rw [← hVal2]
      exact congrArg Subtype.val hP
    exact aeval_galoisTwisted_eq_zero hMulTZeroEqHalf (τ, μ) hN hk hcoeff h0
  let ψ := AlgHom.liftOfSurjective f hf Φ hKer
  have hgen : ∀ j, ψ (weightedGenerator k (fun i => g i) j) = galoisTwistedGenerators k (fun i => g i) σ u (τ, μ) j := by
    intro j
    have he : weightedGenerator k (fun i => g i) j = f (MvPolynomial.X j) := by
      apply Subtype.ext
      rw [hVal2]
      simp [weightedGenerator, coneGenerators]
    rw [he, AlgHom.liftOfSurjective_apply]
    simp [Φ]
  refine ⟨ψ, fun i => ?_, ?_, ?_⟩
  · rw [hgen]; simp [galoisTwistedGenerators, weightedGenerators, weightLift2]
  · rw [hgen]; simp [galoisTwistedGenerators, weightedGenerators, weightLift2]
  · rw [hgen]; simp [galoisTwistedGenerators, weightedGenerators, weightLift2]

end ArithmeticCore.ExtendedVars.RationalPlaces
