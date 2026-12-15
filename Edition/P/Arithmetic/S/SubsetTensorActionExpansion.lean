/- Reading edition
Expands the summed tensor action over a finite subset of SL2(𝔽ₚ) as an explicit sum and
uses theta modularity inputs to prove a statement defined elsewhere.
-/

module
public import P.Arithmetic.F.FiniteThetaSumsAndCyclotomicDescent
public import P.Arithmetic.N.NormalizerThetaPowerModularity

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

private theorem sumAction_eq_sum {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    sumTensorActions ρ S φ x = ∑ g ∈ S, tensorAction ρ g φ x := by
  simp [sumTensorActions, Finset.sum_apply]

open NormalizerThetaPowerModularity in
theorem tensor_action_sum_consequence : ThetaSumModularityReduction := by
  intro hTLower hAuxThm p n s k _ κ ρ S x hp20 hT hS hW
  obtain ⟨hSlash2, hExp⟩ := hTLower p n s k κ ρ hp20 hT hS hW
  choose f hf _ _ _ using hAuxThm p n s k κ ρ hp20 hT hS hW
  choose a b hab _ using hExp
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ S,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = thetaComponent κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * sumTensorActions ρ S (thetaComponent κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
  have hη : ∀ τ : ℍ, ModularForm.eta τ ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  have hgZeroSlash : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) τ =
      (p : ℂ) ^ 144 * (∑ z, c γ z * thetaComponent κ τ z) ^ 24 := by
    intro γ τ
    rw [ModularForm.SL_slash_apply, hg₀]
    have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
    have thetaLevel : etaTwist κ s (γ • τ) = fun y => tensorAction ρ
        (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
        (fun y => thetaComponent κ τ y * ModularForm.eta τ ^ s) y * denom γ τ ^ k := by
      funext y
      have h := hSlash2 γ τ y
      rw [ModularForm.SL_slash_apply] at h
      rw [show (fun y => thetaComponent κ τ y * ModularForm.eta τ ^ s) = etaTwist κ s τ from rfl, ← h,
        _root_.zpow_neg, zpow_natCast]
      field_simp
    have hC : sumTensorActions ρ S (thetaComponent κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * thetaComponent κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : sumTensorActions ρ S (thetaComponent κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          sumTensorActions ρ S (etaTwist κ s (γ • τ)) x := by
        rw [sumAction_eq_sum, sumAction_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (tensor_action_mul_const_apply ρ h _ _ x).symm
      rw [L, thetaLevel, sumAction_eq_sum]
      simp_rw [tensor_action_mul_const_apply, tensor_action_comp]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [tensorAction, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := eta_pow_twentyfour_transform γ τ
    have hw := weight_eq_of_admissible_params hT
    have key : sumTensorActions ρ S (thetaComponent κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * thetaComponent κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc sumTensorActions ρ S (thetaComponent κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = sumTensorActions ρ S (thetaComponent κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = sumTensorActions ρ S (thetaComponent κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (sumTensorActions ρ S (thetaComponent κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * thetaComponent κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * thetaComponent κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have hTwentyFour := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [hTwentyFour, _root_.zpow_neg, zpow_natCast]
    field_simp
  have hNormLtDiv : ∀ τ, sumTensorActions ρ S (thetaComponent κ τ) x = ∑ z, c 1 z * thetaComponent κ τ z := by
    intro τ
    rw [sumAction_eq_sum]
    simp only [hc, map_one, mul_one, tensorAction, Finset.sum_mul]
    exact Finset.sum_comm
  have hThetaSumPow : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (p : ℂ) ^ 144 * (∑ z, c γ z * thetaComponent κ τ z) ^ 24 =
      Periodic.qParam p τ ^ n * (∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ) ^ 24 := by
    intro γ τ
    have hq : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have h2 : ∑ z, c γ z * thetaComponent κ τ z =
        Periodic.qParam (24 * p) τ ^ n * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hB]
      field_simp
    have h3 : ∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ = (p : ℂ) ^ 6 * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, h3, ← qParam_mul_twentyfour_pow]
    ring
  have hFun : ∀ γ : SL(2, ℤ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) =
      (fun τ : ℍ => Periodic.qParam p τ ^ n) * (∑ z, ((p : ℂ) ^ 6 * c γ z) • B z) ^ 24 := by
    intro γ
    funext τ
    rw [hgZeroSlash, hThetaSumPow]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcR : ∀ γ z, (p : ℂ) ^ 6 * c γ z ∈ cyclotomicIntegers p := by
    intro γ z
    rw [hc, Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ => ?_
    rw [show (p : ℂ) ^ 6 = ∏ _i : Fin 3, (p : ℂ) ^ 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul],
      ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have hqParamPowMDiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr
      fun w hw => by
      simp [ofComplex_apply_of_im_pos hw]
  have hDifferentiable4 : ∀ z, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B z) := by
    intro z
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo (f z))
    have h2 : DifferentiableOn ℂ (fun w => ModularForm.eta w ^ s * Periodic.qParam (24 * p) w ^ n)
        {w : ℂ | 0 < w.im} := fun w hw =>
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow s).mul
        ((Periodic.differentiable_qParam w).pow n)).differentiableWithinAt
    refine (h1.div h2 fun w hw => mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hw))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _))).congr fun w hw => ?_
    have e1 := ModularForm.eta_ne_zero hw
    have e2 : Periodic.qParam (24 * p) w ≠ 0 := Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw, hB, hf, etaTwist]
    field_simp
  have hint : ∀ γ : SL(2, ℤ), HasCyclotomicQExpansion p (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) := by
    intro γ
    rw [hFun γ]
    have hq : HasCyclotomicQExpansion p (fun τ : ℍ => Periodic.qParam p τ ^ n) :=
      cyclotomic_qexp_of_hasSum (fun m => if m = n then 1 else 0)
        (fun m => by split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]) hqParamPowMDiff fun τ => by
          convert hasSum_ite_eq n (Periodic.qParam p τ ^ n) using 1
          funext m
          split_ifs with h <;> simp [h]
    have hBint : ∀ z, HasCyclotomicQExpansion p (B z) := fun z =>
      cyclotomic_qexp_of_hasSum (fun m => (b z m : ℂ)) (fun m => intCast_mem _ _) (hDifferentiable4 z)
        fun τ => by rw [hB]; exact (hab z τ).2
    exact hq.mul ((cyclotomic_qexp_finset_sum _ _ fun z _ => (hBint z).smul (hcR γ z)).pow 23)
  have hMulLe : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₀ := by
    have e : g₀ = (fun τ : ℍ => Periodic.qParam p τ ^ n) *
        (∑ z, ((p : ℂ) ^ 6 * c 1 z) • B z) ^ 24 := by
      rw [← hFun 1]
      funext τ
      rw [hgZeroSlash, hg₀, hNormLtDiv]
    rw [e]
    exact mdifferentiable_mul hqParamPowMDiff (mdifferentiable_pow (mdifferentiable_sum_smul _ _ _ hDifferentiable4) 24)
  refine ⟨{ toFun := g₀
            slash_action_eq' := ?_
            holo' := hMulLe
            bdd_at_cusps' := fun hc' => ?_ }, hg₀, fun γ i => (hint γ).2.2 i⟩
  · intro A hA
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hγ' : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 := Gamma_mem'.mp hγ
    funext τ
    have e := hgZeroSlash γ τ
    rw [ModularForm.SL_slash] at e
    refine e.trans ?_
    rw [hg₀, hNormLtDiv]
    simp only [hc, hγ', map_one]
  · rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    exact fun γ _ => (hint γ).2.1

end ArithmeticCore.ExtendedVars.RationalPlaces
