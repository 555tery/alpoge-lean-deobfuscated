/- Reading edition
Combines injectivity, bound, and torsion hypotheses to show that equivalent period
matrices differ by a symplectic congruence matrix, and that level and congruence
conditions hold for levels divisible by some M0.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open Matrix

theorem congruence_of_finite_order (g M : ℕ) (hmul : symplecticActionCompatible)
    (hfin : stabilizerFiniteOrder) (hProdBound9 : congruenceTorsionFree)
    (hcong : levelCongruenceModThree g M) : levelStabilizerTrivial g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, hOrder13⟩ := hfin g γ τ hγ.1 hτ hfix
    exact hProdBound9 _ γ 3 k le_rfl hk hOrder13 h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have hFixed : siegelAction (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, hOrder13⟩ := hfin g (-γ) τ hneg hτ hFixed
    have h1 : -γ = 1 := hProdBound9 _ (-γ) 3 k le_rfl hk hOrder13 h
    rw [← neg_neg γ, h1]

theorem exists_symplectic_congruence2 (hB : ThetaTorsionProjectiveInvariance) (hE : ThetaImageInclusionFromTorsion)
    (holoLift : ThetaHolomorphicLift) (thetaConst2 : ThetaLiftConstantPeriodDifferences) (affineConst : AffineOfConstantPeriodDifferences)
    (hInj : ThetaProjectiveSeparation) (hIndexJ : SymplecticCongruenceOfAffineLift) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' → ProjectivelyEqualThetaConstants M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          IsCongruentToIdentity (M * 2) γ ∧ τ' = siegelAction γ τ := by
  obtain ⟨K, hK, hKBound⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM hDivMod2 τ τ' hτ hτ' hAllZ => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ hDivMod2
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ hDivMod2
  have hBPair := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hAllZ
  obtain ⟨F, hFSpec, hF⟩ := holoLift g 2 τ τ' le_rfl hτ hτ' (hKBound M hM hKM τ τ' hτ hτ' hBPair)
  have hper := thetaConst2 g 2 τ τ' F le_rfl hτ hτ' hFSpec.continuous hF
  obtain ⟨R, b, hRb⟩ := affineConst g 2 τ F two_pos hτ hFSpec hper
  have hF' : ∀ z, ProjectivelyEqualThetaVectors 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have hTranslate : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ scaledPeriodVector τ M p q + b =
      scaledPeriodVector τ' M p q + ((2 : ℕ) : ℂ) • periodVector2 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (scaledPeriodVector τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := hBPair p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hIndexJ g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' hTranslate

theorem level_structure_eventually (hB : ThetaTorsionProjectiveInvariance) (hE : ThetaImageInclusionFromTorsion)
    (holoLift : ThetaHolomorphicLift) (thetaConst2 : ThetaLiftConstantPeriodDifferences) (affineConst : AffineOfConstantPeriodDifferences)
    (hInj : ThetaProjectiveSeparation) (hIndexJ : SymplecticCongruenceOfAffineLift) (hS : levelGroupCongruence)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → thetaProjectiveDeterminesOrbit g M := by
  obtain ⟨K, hK, hC⟩ := exists_symplectic_congruence2 hB hE holoLift thetaConst2 affineConst hInj hIndexJ g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hDivMod2 τ τ' hτ hτ' hAllZ => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ hDivMod2) τ τ' hτ hτ' hAllZ
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ hDivMod2)
    (dvd_trans ⟨K * K₂, by ring⟩ hDivMod2) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact hAllZ

theorem congruence_eventually (hB : ThetaTorsionProjectiveInvariance)
    (hE : ThetaImageInclusionFromTorsion) (holoLift : ThetaHolomorphicLift) (thetaConst2 : ThetaLiftConstantPeriodDifferences)
    (affineConst : AffineOfConstantPeriodDifferences) (hInj : ThetaProjectiveSeparation) (hIndexJ : SymplecticCongruenceOfAffineLift)
    (hWellDefined : symplecticActionWellDefined) (hmul : symplecticActionCompatible) (hIdentity14 : identityActsTrivially)
    (hgen : existsTrivialStabilizerPoint) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → levelCongruenceModThree g M := by
  obtain ⟨K, hK, hC⟩ := exists_symplectic_congruence2 hB hE holoLift thetaConst2 affineConst hInj hIndexJ g
  obtain ⟨τ₀, hTauHalf, hTauSpec⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM hDivMod2 γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left hDivMod2 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ hDivMod2) τ₀ (siegelAction γ τ₀) hTauHalf
    (hWellDefined g γ τ₀ hγ.1 hTauHalf).2 (hγ.2 τ₀ hTauHalf)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have hGInvMul : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have hGammaMulInv : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : siegelAction (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 hTauHalf).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' hTauHalf).1, hGInvMul, hIdentity14]
  have hGammaEq : γ = γ' * (δ * γ) := by rw [← mul_assoc, hGammaMulInv, one_mul]
  rcases hTauSpec (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [hGammaEq, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [hGammaEq, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end ArithmeticCore.AbelianHeights2
