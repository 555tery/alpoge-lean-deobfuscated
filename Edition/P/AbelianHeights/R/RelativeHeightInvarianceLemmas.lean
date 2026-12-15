/- Reading edition
Proves relative Faltings-type height is invariant under scaling and under passing to
models representing the same form, and assembles existence of regular models via theta
specializations.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain MvPolynomial

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem relFaltingsHeight_smul (h₀ : relHeightFormula) (h₁ : archProductFormula)
    (h₂ : finiteProductFormula) (h₃ : archSqNormSmul) (h₄ : finLogNormSmul) (m : ImportedTopFormModel L K g)
    (c : L) (hc : c ≠ 0) (hfin : (Function.support m.finLogNorm2).Finite)
    (hFinNormFinite : ∀ w, m.finLogNorm2 w ≠ ⊤ ∧ m.finLogNorm2 w ≠ ⊥) (hreg : m.Regular2) :
    (m.smul c hc).relFaltingsHeight2 = m.relFaltingsHeight2 := by
  obtain ⟨hsupp, hsum⟩ := h₂ L c hc
  set a : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => -((placeOrder2 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) with ha
  have hF : ∀ w, m.finLogNorm2 w = ((m.finLogNorm2 w).toReal : EReal) :=
    fun w => (EReal.coe_toReal (hFinNormFinite w).1 (hFinNormFinite w).2).symm
  have hF' : ∀ w, (m.smul c hc).finLogNorm2 w = (((m.finLogNorm2 w).toReal + a w : ℝ) : EReal) := by
    intro w
    rw [h₄ g L K m c hc w, EReal.coe_add, ← hF w]
  have hSuppFinite4 : (Function.support fun w => (m.finLogNorm2 w).toReal).Finite := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, EReal.toReal_zero]
  have hASuppFinite : (Function.support a).Finite := by
    refine hsupp.subset fun w hw h0 => hw ?_
    simp only [ha, h0, neg_zero]
  have hSmulProp : (m.smul c hc).Regular2 := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    rw [h₃ g L K m c hc s]
    refine ⟨ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hs)) (hreg s).1.ne', ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hreg s).2
  have hSmulSuppFinite : (Function.support (m.smul c hc).finLogNorm2).Finite := by
    refine (hSuppFinite4.union hASuppFinite).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hw
    rw [hF' w, h.1, h.2]
    simp
  have hLogNormFinite : ∀ w, (m.smul c hc).finLogNorm2 w ≠ ⊤ ∧ (m.smul c hc).finLogNorm2 w ≠ ⊥ := fun w => by
    rw [hF' w]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have e₁ : ∀ w, ((m.smul c hc).finLogNorm2 w).toReal = (m.finLogNorm2 w).toReal + a w := fun w => by
    rw [hF' w, EReal.toReal_coe]
  have hArchEq : ∀ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log ((m.smul c hc).archSqNorm2 s).toReal =
      Real.log ‖s c‖ + (1 / 2 : ℝ) * Real.log (m.archSqNorm2 s).toReal := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    have hpos : 0 < (m.archSqNorm2 s).toReal := ENNReal.toReal_pos (hreg s).1.ne' (hreg s).2.ne
    rw [h₃ g L K m c hc s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hs)) hpos.ne', Real.log_pow]
    push_cast
    ring
  have hsa : ∑ᶠ w, a w = -Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [ha, finsum_neg_distrib, hsum]
  rw [h₀ g L K _ hSmulProp hSmulSuppFinite hLogNormFinite, h₀ g L K m hreg hfin hFinNormFinite, EReal.coe_eq_coe_iff]
  simp only [e₁]
  rw [finsum_add_distrib hSuppFinite4 hASuppFinite, hsa, Finset.sum_congr rfl fun s _ => hArchEq s,
    Finset.sum_add_distrib, h₁ L c hc]
  ring

end ImportedTopFormModel

theorem exists_theta_specialization (h : thetaIdealPrime) {g : ℕ} (M : ℕ) (L : Type) [Field L]
    (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : sourceSiegel τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
      isThetaRealization L i τ M F ρ := by
  have := h g M L i τ hτ
  let Q := MvPolynomial (ThetaCharacteristic g M) L ⧸ thetaRelationIdeal L i τ M
  refine ⟨FractionRing Q, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ L _), ?_⟩
  unfold isThetaRealization
  ext P
  simp only [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [IsFractionRing.to_map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem relFaltingsHeight_eq_of_same_form (h₅ : formInEqOfTripleEq) (h₆ : commonRingEnlargement)
    (h₇ : archSqNormOfLe) (h₈ : archSqNormOfTripleEq) (m m' : ImportedTopFormModel L K g)
    (hSameForm : m.representsSameForm m') : m.relFaltingsHeight2 = m'.relFaltingsHeight2 := by
  have hfin : ∀ w, m.finLogNorm2 w = m'.finLogNorm2 w := by
    intro w
    unfold ImportedTopFormModel.finLogNorm2 ImportedTopFormModel.logNormSet2
    simp only [h₅ g L K m m' hSameForm]
  obtain ⟨n, n', hle, hx, hf, hle', hx', hf', hFinalProp⟩ := h₆ g L K m m'
  have hn : n.representsSameForm n' := by
    have e₁ : m.tripleForm = n.tripleForm := by simp only [ImportedTopFormModel.tripleForm, hf, hx]
    have e₂ : m'.tripleForm = n'.tripleForm := by simp only [ImportedTopFormModel.tripleForm, hf', hx']
    unfold ImportedTopFormModel.representsSameForm
    rw [← e₁, ← e₂]
    exact hSameForm
  have hArchEq : ∀ s, m.archSqNorm2 s = m'.archSqNorm2 s := fun s => by
    rw [h₇ g L K m n hle hx hf s, h₈ g L K n n' hFinalProp hn s, ← h₇ g L K m' n' hle' hx' hf' s]
  unfold relFaltingsHeight2 ImportedTopFormModel.finLogNormSum2
  simp only [hfin, hArchEq]

end ImportedTopFormModel

theorem exists_regular_model_of_reductions (h₁ : thetaDifferentiableLine) (h₂ : thetaIdealPrimeOfDiff)
    (h₃ : thetaIdealHomogeneous) (h₄ : transcBasisOfIdeal)
    (h₅ : regularModelOfBasis) : existsRegularModel :=
  h₅ (h₄ h₃ (h₂ h₁))

theorem exists_regular_model_specialization (hP : thetaIdealPrime) (hR : existsRegularModel) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
        isScaledEmbedding i (thetaConstant M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
          isThetaRealization L i τ M F ρ ∧ ∃ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 := by
  obtain ⟨M₀, h₀, hR'⟩ := hR g
  refine ⟨M₀, h₀, fun M hM hd τ hτ L _ _ i y hy => ?_⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := exists_theta_specialization hP M L i τ hτ
  exact ⟨F, _, _, ρ, hρ, hR' M hM hd τ hτ L i y hy F ρ hρ⟩

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

end ImportedTopFormModel

theorem logNormSet_nonempty_of_lattice (h₁ : logLatticeNormalForm) (h₂ : logNormNonemptyOfNormal) :
    logNormSetNonempty :=
  h₂ h₁

end ArithmeticCore.AbelianHeights2
