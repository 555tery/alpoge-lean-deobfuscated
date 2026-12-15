/- Reading edition
Shows integral extensions inherit injectivity of ring maps, and builds a field embedding
sending a primitive element to a chosen root and parameters to their images.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields

noncomputable section

open Polynomial ArithmeticCore.V

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization

private theorem injective_of_integral_comp {R D L : Type*} [CommRing R] [Nontrivial R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.IsIntegral R D] [Field L] (f : D →+* L)
    (hf : Function.Injective (f.comp (algebraMap R D))) : Function.Injective f := by
  rw [injective_iff_map_eq_zero']
  intro x
  refine ⟨fun hx => ?_, fun hx => hx ▸ map_zero f⟩
  have hUnderBot : (RingHom.ker f).under R = ⊥ := by
    rw [Ideal.under_def, RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact hf
  have := Ideal.eq_bot_of_under_eq_bot hUnderBot
  rw [← RingHom.mem_ker, this, Ideal.mem_bot] at hx
  exact hx

theorem exists_embedding_of_root {F K : Type} [Field F] [CharZero F] [Field K] (r : ℕ) (t : Fin r → F) (θ : F)
    (P : Polynomial (MvPolynomial (Fin r) ℚ)) (ψ : MvPolynomial (Fin r) ℚ →+* K) (hψ : Function.Injective ψ)
    (ρ : K) (ht : AlgebraicIndependent ℚ t) (hgen : IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤)
    (hP : P.Monic) (hirr : Irreducible P)
    (hθ : P.eval₂ (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0)
    (hρ : P.eval₂ ψ ρ = 0) : ∃ ι : F →+* K, ι θ = ρ ∧ ∀ i, ι (t i) = ψ (MvPolynomial.X i) := by
  have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime hirr.prime
  have : Module.Finite (MvPolynomial (Fin r) ℚ) (AdjoinRoot P) := hP.finite_adjoinRoot
  let liftF : AdjoinRoot P →+* F := AdjoinRoot.lift (MvPolynomial.aeval t).toRingHom θ hθ
  let liftK : AdjoinRoot P →+* K := AdjoinRoot.lift ψ ρ hρ
  have hInjective : Function.Injective liftF := by
    refine injective_of_integral_comp (R := MvPolynomial (Fin r) ℚ) liftF ?_
    have : liftF.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = (MvPolynomial.aeval t).toRingHom :=
      RingHom.ext fun x => by simp [liftF, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact ht
  have hfK : Function.Injective liftK := by
    refine injective_of_integral_comp (R := MvPolynomial (Fin r) ℚ) liftK ?_
    have : liftK.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = ψ :=
      RingHom.ext fun x => by simp [liftK, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact hψ
  let L := FractionRing (AdjoinRoot P)
  let j : L →+* F := IsFractionRing.lift hInjective
  have hRootImage : j (algebraMap (AdjoinRoot P) L (AdjoinRoot.root P)) = θ := by
    simp [j, liftF, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  have hGenImage : ∀ i, j (algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i))) = t i := by
    intro i
    simp [j, liftF, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]
  let E : IntermediateField ℚ F := j.fieldRange.toIntermediateField fun x => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ x
  have hE : IntermediateField.adjoin ℚ (insert θ (Set.range t)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨_, hRootImage⟩
    · exact ⟨_, hGenImage i⟩
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y ∈ E := hE (hgen ▸ IntermediateField.mem_top)
    exact hy
  let e : L ≃+* F := RingEquiv.ofBijective j ⟨j.injective, hsurj⟩
  refine ⟨(IsFractionRing.lift hfK).comp e.symm.toRingHom, ?_, fun i => ?_⟩
  · have : e.symm θ = algebraMap (AdjoinRoot P) L (AdjoinRoot.root P) := by
      rw [e.symm_apply_eq]
      exact hRootImage.symm
    simp [this, liftK, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  · have : e.symm (t i) = algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i)) := by
      rw [e.symm_apply_eq]
      exact (hGenImage i).symm
    simp [this, liftK, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]

end ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization
