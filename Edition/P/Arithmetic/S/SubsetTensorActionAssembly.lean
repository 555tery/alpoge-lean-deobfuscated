/- Reading edition
Proves scalar multiplication commutes with the summed tensor action over a subset of
SL2(𝔽ₚ) and assembles several theta inputs into a downstream statement whose conclusion is
defined elsewhere.
-/

module
public import P.Arithmetic.F.FiniteThetaSumsAndCyclotomicDescent

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace SubgroupSumAuxiliaryReduction

private def twoPow7 (m : ℕ) : ℕ := 2 ^ m

private lemma twenty_le_two_pow (m : ℕ) (h : 5 ≤ m) : 20 ≤ twoPow7 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma twenty_le_hugePrimeThreshold : 20 ≤ hugePrimeThreshold := twenty_le_two_pow (2 ^ 160) (by norm_num)

private lemma sumAction_const_mul {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    sumTensorActions ρ S (fun y => c * φ y) x = c * sumTensorActions ρ S φ x := by
  simp only [sumTensorActions, tensorAction, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma sumAction_mul_const {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    sumTensorActions ρ S (fun y => φ y * c) x = sumTensorActions ρ S φ x * c := by
  simp only [sumTensorActions, tensorAction, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end SubgroupSumAuxiliaryReduction

open SubgroupSumAuxiliaryReduction in
theorem theta_inputs_assembly : SubgroupSumAuxiliaryReduction := by
  intro hWeightStep hModControl hTruncatedSupport hSupportLimit hModAux hFiber hFiberBound4 hFiberEstimate5 hDiscr3 hMod hInt hGaloisCompat hUniformization5
    F _ _ W p n s k _ κ ρ H ι τ μ f ζ hΔ hPhiAux2 hType hκ hρ hμ hf hζ hGalois2 hNonzero
  have hPow20 : 20 ≤ p := twenty_le_hugePrimeThreshold.trans hPhiAux2
  obtain ⟨L, _, _, _, inclL, z, hcyc, hMapCompat, hz⟩ := hWeightStep F p ρ H ι f ζ hρ hζ hGalois2
  have hFun : (fun y => ι (f y)) = fun y => μ ^ k * etaTwist κ s τ y := funext hf
  have hCoord : IsScaledThetaSumValue W p s k κ ρ (Finset.univ.filter (· ∈ H)) z := by
    refine ⟨inclL, τ, μ, ?_, fun x => ?_⟩
    · rw [hMapCompat, hMapCompat]
      exact hμ
    · rw [hz x, hFun, sumAction_const_mul]
  obtain ⟨x, hx⟩ : ∃ x, sumTensorActions ρ (Finset.univ.filter (· ∈ H)) (thetaComponent κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero, hFun, sumAction_const_mul] at h1
    have h2 : sumTensorActions ρ (Finset.univ.filter (· ∈ H)) (etaTwist κ s τ) x =
        sumTensorActions ρ (Finset.univ.filter (· ∈ H)) (thetaComponent κ τ) x * ModularForm.eta τ ^ s :=
      sumAction_mul_const ρ _ _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have truncatedSupportFiber := hTruncatedSupport hInt (hModControl hMod (hModAux hMod))
  have supportFiberLimit := hSupportLimit hMod hGaloisCompat hUniformization5 (hModAux hMod) hFiber hFiberBound4 hFiberEstimate5 hDiscr3
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => truncatedSupportFiber F W p n s k κ ρ _ L z hΔ hPow20 hType hκ hρ hcyc hCoord w x,
    fun σ => supportFiberLimit F W p n s k κ ρ _ L z hΔ hPhiAux2 hType hκ hρ hCoord σ x⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
