/- Reading edition
Defines signed Fricke modularity with and without a level bound, derives ordinary Fricke
modularity, and formulates sufficient hypotheses for period and derivative bounds.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

def SignedFrickeModularity : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = ((W.LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

def LevelBoundedSignedFrickeModularity : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ M ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, (if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) ∧
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

theorem fricke_modularity_of_signed (h : SignedFrickeModularity) : WeierstrassFrickeModularity := by
  intro W hW
  obtain ⟨M, f, w, hM, hq, hw, hf⟩ := h W hW
  refine ⟨M, f, hM, hq, ?_⟩
  rcases hw with rfl | rfl
  · exact ⟨1, by simpa using hf⟩
  · exact ⟨-1, by simpa using hf⟩

def ModularInputsImplyPeriodBounds : Prop :=
  CompatiblePeriodPairExists → WeierstrassLFunction → weightedRadicalDividesLevel → RealPeriodLowerBound →
      RegulatorInvariantSizeLowerBound →
    modularDegreeUpperBound → LDerivativePeriodRegulatorBound → LevelBoundedSignedFrickeModularity →
        ModularPeriodDegreeBound ∧ LDerivativeTorsionPeriodBound

end ArithmeticResults
