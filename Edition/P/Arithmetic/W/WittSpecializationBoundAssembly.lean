/- Reading edition
Shows that coefficient maps preserve the required form conditions, identifies Witt
specialization with coefficient reduction and combines two bounds by adding their
constants.
-/

import P.Arithmetic.H.HeightBoundReductionFramework
import P.Arithmetic.R.RelationDegreeAndHouseBounds

namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def combinedHeightConstant (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem is_homogeneous_of_map_injective2 {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem HomogeneousMonicForm.coord_dual_map {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : HomogeneousMonicForm a N G) (φ : R →+* K) : WeightedMonicForm a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem reduce_mod_p_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduceForm σ G = G.map (MvPolynomial.map (wittConstCoeff.comp σ)) := by
  rw [reduceForm, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem combine_specialization_bounds {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : DivisorDegreeModPStatement cg) (hi : IrreducibleModPStatement ci) :
    FullDataModPStatement (combinedHeightConstant cg ci) := by
  intro a N d F _ _ hd paramIndex α₁ β₁ lamInt Λ hΛ hFBound hData hDataAux hMonoEq hAlphaAux hBetaStep hLamStep
  obtain ⟨towerFactor, hTowerFactorNeZero, hTowerAux, hTowerSpec⟩ :=
      hg a N d F hd paramIndex α₁ β₁ lamInt Λ hΛ hFBound hData hDataAux hMonoEq hAlphaAux hBetaStep hLamStep
  obtain ⟨Ei, hEiNeZero, hEiAux, hEiSpec⟩ := hi a N d F hd paramIndex α₁ β₁ lamInt Λ hΛ hFBound hData hDataAux hMonoEq
  refine ⟨towerFactor * Ei, mul_ne_zero hTowerFactorNeZero hEiNeZero, ?_, fun p _ σ hSigmaCond hkp => ?_⟩
  · calc integerLogHeight (towerFactor * Ei) ≤ integerLogHeight towerFactor + integerLogHeight Ei :=
      HeightElimination.logHeight_mul_le2 _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add hTowerAux hEiAux
      _ = (combinedHeightConstant cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [combinedHeightConstant, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ towerFactor := fun h => hSigmaCond (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => hSigmaCond (dvd_mul_of_dvd_right h towerFactor)
    have lambdaHomogeneous : lamInt.IsHomogeneous (a - 1) :=
      is_homogeneous_of_map_injective2 (IsFractionRing.injective (𝓞 F) F) hData.lambdaHomogeneous
    refine ⟨hData.a1, hData.N2, ?_, lambdaHomogeneous.map _, hEiSpec p σ hpi hkp, hTowerSpec p σ hpg hkp⟩
    rw [reduce_mod_p_eq_map]
    exact hFBound.coord_dual_map _

end ArithmeticCore.D
