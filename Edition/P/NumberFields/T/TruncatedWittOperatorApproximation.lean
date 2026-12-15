/- Reading edition
Uses a family of truncated operators with power and error estimates to obtain the required
Witt character approximation under an additional hypothesis.
-/

import P.NumberFields.W.WittCharacterDualityCriteria

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality MvPolynomial

theorem approximation_of_truncated_operators (h : CharacterGeneratorEvaluation) : TruncatedCharacterDuality := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, hTruncation, hOperatorSpec⟩ := exists_truncated_operator_family (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hRealization, hVal⟩ := ht.exists_universal_realization
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hCoeffZero : ∀ I l i, dep l ≤ i → p ^ i ≤ slotDegree p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [hRealization, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hTruncation]
    exact deriv_eq_zero_of_weight_ge (hN.trans (prime_le_indexWeight_of_overflow ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hNuSpec⟩ := hT.exists_restricted_action hc K (Finset.univ.sup dep) fun I l => hCoeffZero I l _ (hM l)
  have hNuZero : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hCoeffZero I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : weightedCoeffBound p K ν T := hNuSpec ▸ weightedCoeffBound_prod_branchSelector hp hNuZero _
  have hε : ∀ I, ((is_trivial_scaling p K N).comp f.toLinearMap) (T.coeff I) = conjugationEndomorphism p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hRealization, coeffFunctional_apply, ← constant_coeff_diff (p := p), ← hTruncation]
    rfl
  refine ⟨_, map_restrictSupport_eq_annihilator hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (wittCharacterProduct dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero hNuZero hM y, ← hNuSpec, ← hVal]
  have hinv : ∀ y y' : CoordinateFamily p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [hOperatorSpec, hOperatorSpec, ← translate_witt_add, hy, translate_witt_zero, AlgHom.id_apply]
  rw [← annihilator_map_dualMap_eq_comap (hOperatorSpec y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, unitFunctional_mul]

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
