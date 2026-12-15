/- Reading edition
Combines balanced factorizations, numerical estimates, extended coordinate and relation
bounds, and stage hypotheses to establish the reduction for the enlarged system.
-/

import P.NumberFields.B.BalancedFactorizationStatements
import P.NumberFields.W.WittFactorExtensionVanishingCriteria
import P.NumberFields.E.ExtendedSystemBoundStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

private theorem map_extended_point {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (extendedPoint4 z U V l)) = extendedPoint4 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem map_extended_relation_polys {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (extendedRelations4 ρ u m i)) = extendedRelations4 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [extendedRelations4, map_rename]
  · simp [extendedRelations4]

private theorem is_unit_of_prod_is_unit {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

theorem reduction_of_factorization_and_bounds (hP : BoundedFactorization2) (hN : FactorizationParameterBounds) (hMainStep5 : ExtendedPointHeightBounds) (hStep62 : ExtendedRelationBounds2)
    (hSt : ExtendedStageAndNormBounds) (hK : FactorExtensionVanishingDescent) : balancedToNonzeroVanishingReduction := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJBound
  intro z ρ u g τ γ M hz hρ hu hM hSpec
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hPhiAux, hJNonneg2, hB', hKLe, hDerived⟩ := hN F B k J hk hJBound
  have hFactorization : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm2 (z (u j)) ≤ logNorm2 U ∧
      logHouse U ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧ logHouse V ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧
      logHouse m ≤ Real.log (9 * balanceConstant F ^ 2) ∧ logNorm2 m ≤ Real.log (9 * balanceConstant F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m hProps6 using hFactorization
  have hKLeDegBound : k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hThreeKLe : 3 * k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hCardLe : Fintype.card (ExtendedVariable ι s) ≤ extendedDegreeBound2 k := by
    simp only [ExtendedVariable, Fintype.card_sum, Fintype.card_fin]
    omega
  have hCardKappaLe : Fintype.card (ExtendedRelation κ s) ≤ extendedDegreeBound2 k := by
    simp only [ExtendedRelation, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (extendedDegreeBound2 k) ≤ rescaledRuleBound B k := by
    unfold rescaledRuleBound extendedDegreeBound2
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have hAuxEstimate := hMainStep5 F ι s J z u τ U V hPhiAux hDerived hz fun j => ⟨(hProps6 j).2.2.2.2.1, (hProps6 j).2.2.2.2.2.1⟩
  have hMainEst := hStep62 F ι κ s k (rescaledRuleBound B k) (B (extendedDegreeBound2 k)) J z ρ u U V m hk hQ hPhiAux hρ fun j =>
    ⟨(hProps6 j).1, (mul_le_mul_of_nonneg_left (hProps6 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hStep⟩ := hSt F ι s k J z u g γ M U V m hk hs hPhiAux hKLe
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hSpec
    fun j => ⟨(hProps6 j).2.1, (hProps6 j).2.2.1, (hProps6 j).2.2.2.1, (hProps6 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hpSpec⟩ := hB F (ExtendedVariable ι s) (ExtendedRelation κ s) n s (extendedDegreeBound2 k) (2 * J) hCardLe hCardKappaLe hn
    (hnk.trans hKLeDegBound) (hs.trans hKLeDegBound) hJNonneg2 (extendedPoint4 z U V) (extendedRelations4 ρ u m) (extendedStageVariable u s) g (extendedWeight2 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) hAuxEstimate hMainEst hst hM' hStep
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKLeDegBound hkp, ?_⟩
  rw [map_extended_point, map_extended_relation_polys] at hpSpec
  refine hK p ι κ n s k (extendedDegreeBound2 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hThreeKLe ?_ (fun j hj => (hu j hj).1) hpSpec
  have hProdUnit : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact is_unit_of_prod_is_unit _ hProdUnit

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
