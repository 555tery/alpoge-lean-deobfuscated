/- Reading edition
Combines complexity estimates, finite rule systems and number field vanishing reduction to
obtain prime selection bounds and a uniform coordinate update Gram bound.
-/

import P.Arithmetic.W.WittLiftAuxiliaryStatements
import P.Arithmetic.C.ComputableBoundsFromUniformExposure

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem five_le_curve_bound (a N : ℕ) : 5 ≤ hCompat8 a N := Nat.le_add_left 5 _

theorem curve_bound_succ_le (a N : ℕ) : degreeBound17 a N + 1 ≤ hCompat8 a N := by
  unfold hCompat8
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem curve_bound_le_extended_bound (a N d : ℕ) : hCompat8 a N ≤ scaledPrimeThreshold a N d := by
  unfold scaledPrimeThreshold
  nlinarith [Nat.zero_le (hCompat8 a N)]

theorem twice_mul_curve_bound_le (a N d : ℕ) : 2 * d * hCompat8 a N ≤ scaledPrimeThreshold a N d := by
  unfold scaledPrimeThreshold
  nlinarith [Nat.zero_le (hCompat8 a N)]

theorem five_mul_le_bound (a N d : ℕ) : 5 * d ≤ scaledPrimeThreshold a N d := by
  have := five_le_curve_bound a N
  unfold scaledPrimeThreshold
  nlinarith

theorem five_le_bound (a N d : ℕ) : 5 ≤ scaledPrimeThreshold a N d := le_trans (five_le_curve_bound a N) (curve_bound_le_extended_bound a N d)

theorem additional_window_estimate_of_laws {coeffBound6 : ℕ → ℕ → ℕ → ℕ} (hF : HeightBoundStatement coeffBound6) (hA : AuxPolynomialModPStatement) (hP : EmbeddingProductNonvanishingStatement) {a N d J₀ Q : ℕ}
    (hO : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (scaledPrimeThreshold a N d) J₀ Q) :
    weightedCurveHeightBound a N d ((coeffBound6 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, paramIndex, m0, z, tauExt, M, hJLe, hJQ, hTauNonneg, hz, hρ, hnx, hγ, hMBound, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, hSigma, hkp, -, hpBound⟩ := hO F hd J z (rho2 paramIndex m0) (fun _ => 0) (fun _ => degreeBound17 a N + 1)
    (fun l => tauExt * wt a l) (fun _ => d * degreeBound17 a N * tauExt) M hJLe hJQ hz hρ
    (fun j _ => ⟨le_trans (curve_bound_succ_le a N) (curve_bound_le_extended_bound a N d), hnx, by positivity, hγ⟩)
    hMBound hMk
  have hk : hCompat8 a N < p := lt_of_le_of_lt (curve_bound_le_extended_bound a N d) hkp
  obtain ⟨taggedIndex, hG, hPowNeZero⟩ := hP a N d (scaledPrimeThreshold a N d) p σ paramIndex m0 z tauExt hTauNonneg (twice_mul_curve_bound_le a N d) fun i => by
    obtain ⟨α', β', alpha, hFBound, hDAux, hDistBound, hxz, hx, hm, hEval⟩ := hp p (σ i) hSigma hkp
    exact hA a N p hk (paramIndex.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' alpha hFBound hDAux hDistBound hxz hx hm hEval
  exact hPowNeZero (hpBound taggedIndex hG)

theorem prime_selection_of_rule_systems {importedConstantSizeC importedBlockSize : ℕ → ℕ} (hC : IntegerVanishingReduction importedConstantSizeC) (hO : numberFieldVanishingReduction importedBlockSize) (d k : ℕ) (hk : 5 * d ≤ k) (hkBound6 : 5 ≤ k) :
    ∃ 𝒯 : List RuleSystem, (∀ T ∈ 𝒯, T.WellFormed ∧ T.k ≤ importedConstantSizeC (importedBlockSize k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.IsGradeExposed J₀ Q) →
      NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * importedConstantSizeC (importedBlockSize k)) (((Q + 1) * importedConstantSizeC (importedBlockSize k) + 1) * importedBlockSize k) := by
  have hs := hO.1 k
  have hkLeSize : k ≤ importedBlockSize k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (importedBlockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem assemble_rule_system_reduction {importedConstantSizeC importedBlockSize : ℕ → ℕ} {coeffBound6 : ℕ → ℕ → ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction importedConstantSizeC) (hO : numberFieldVanishingReduction importedBlockSize)
    (hF : HeightBoundStatement coeffBound6) (hA : AuxPolynomialModPStatement) (hP : EmbeddingProductNonvanishingStatement) : weightedCurveHeightBoundExists := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := prime_selection_of_rule_systems hC hO d (scaledPrimeThreshold a N d) (five_mul_le_bound a N d) (five_le_bound a N d)
  obtain ⟨J₀, Q, hH⟩ := exists_common_grade_exposure hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, additional_window_estimate_of_laws hF hA hP (h J₀ Q hH)⟩

end ArithmeticCore.D

namespace ArithmeticCore.D

def HasBoundedAlgebraicRelation4 (B importedBlockSize : ℕ → ℕ) (coeffBound6 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  coeffBound6 a N d * (B (importedBlockSize (scaledPrimeThreshold a N d)) + (B (importedBlockSize (scaledPrimeThreshold a N d)) + 1) * importedBlockSize (scaledPrimeThreshold a N d) + 1)

theorem bounds_of_block_size {B importedBlockSize : ℕ → ℕ} {coeffBound6 : ℕ → ℕ → ℕ → ℕ} (hB : uniformIntegerVanishing B) (hO : numberFieldVanishingReduction importedBlockSize)
    (hF : HeightBoundStatement coeffBound6) (hA : AuxPolynomialModPStatement) (hP : EmbeddingProductNonvanishingStatement) : WeightedCurveHeightBoundFamily (HasBoundedAlgebraicRelation4 B importedBlockSize coeffBound6) := by
  intro a N d
  have h5 := five_le_bound a N d
  have hComplexity := five_mul_le_bound a N d
  generalize hk : scaledPrimeThreshold a N d = k at h5 hComplexity
  have hs := hO.1 k
  have hkLeSize : k ≤ importedBlockSize k := le_trans (by nlinarith) hs
  have hc : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 k (B (importedBlockSize k)) ((B (importedBlockSize k) + 1) * importedBlockSize k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact additional_window_estimate_of_laws hF hA hP hc

end ArithmeticCore.D
