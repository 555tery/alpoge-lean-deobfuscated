/- Reading edition
Develops closure properties of cyclotomic q-expansions and combines theta transformations
with the eta power identity to study modularity of normalizer sums raised to the
twenty-fourth power.
-/

module
public import P.Arithmetic.A.AveragedThetaValueStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

namespace NormalizerThetaPowerModularity

variable {p : ℕ} [Fact p.Prime]

theorem tensor_action_comp (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (h g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : tensorAction ρ h (tensorAction ρ g φ) = tensorAction ρ (h * g) φ := by
  funext x
  simp only [tensorAction, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [map_mul, Matrix.mul_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]

theorem tensor_action_mul_const_apply (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    tensorAction ρ g (fun y => φ y * c) x = tensorAction ρ g φ x * c := by
  simp only [tensorAction, Finset.sum_mul, mul_assoc]

theorem averageOverNormalizer_apply (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    averageOverNormalizer ρ J φ x = ∑ g ∈ cartanNormalizer J, tensorAction ρ g φ x := by
  simp [averageOverNormalizer, Finset.sum_apply]

def HasCyclotomicQExpansion (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) : Prop :=
  AnalyticAt ℂ (cuspFunction p f) 0 ∧ IsBoundedAtImInfty f ∧
    ∀ m, (qExpansion p f).coeff m ∈ cyclotomicIntegers p

theorem cyclotomic_qexp_of_hasSum {f : ℍ → ℂ} (c : ℕ → ℂ) (hc : ∀ m, c m ∈ cyclotomicIntegers p)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hs : ∀ τ : ℍ, HasSum (fun m => c m * Periodic.qParam p τ ^ m) (f τ)) :
    HasCyclotomicQExpansion p f := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs' : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam p τ ^ m) (f τ) := by
    simpa [smul_eq_mul] using hs
  have hper : Periodic (f ∘ ofComplex) p := periodic_comp_ofComplex fun τ => by
    have hq : Periodic.qParam p ↑((p : ℝ) +ᵥ τ) = Periodic.qParam p τ := by
      have hp' : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [coe_vadd]
      simp only [Periodic.qParam]
      rw [mul_add, add_div, Complex.exp_add, mul_div_assoc (2 * ↑Real.pi * Complex.I) ((p : ℝ) : ℂ),
        div_self hp', mul_one, Complex.exp_two_pi_mul_I, one_mul]
    exact (hs ((p : ℝ) +ᵥ τ)).unique (by rw [hq]; exact hs τ)
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion hp hs'
  have han := analyticAt_cuspFunction_zero hp hper hf hbdd
  refine ⟨han, hbdd, fun m => ?_⟩
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hp han hs').hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction p f)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion p f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have h3 := congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [← h3]
  exact hc m

theorem HasCyclotomicQExpansion.mul {f g : ℍ → ℂ} (hf : HasCyclotomicQExpansion p f) (hg : HasCyclotomicQExpansion p g) :
    HasCyclotomicQExpansion p (f * g) := by
  refine ⟨?_, Filter.BoundedAtFilter.mul hf.2.1 hg.2.1, fun m => ?_⟩
  · rw [cuspFunction_mul hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.mul hg.1
  · rw [qExpansion_mul hf.1 hg.1, PowerSeries.coeff_mul]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf.2.2 _) (hg.2.2 _)

theorem HasCyclotomicQExpansion.add {f g : ℍ → ℂ} (hf : HasCyclotomicQExpansion p f) (hg : HasCyclotomicQExpansion p g) :
    HasCyclotomicQExpansion p (f + g) := by
  refine ⟨?_, Filter.BoundedAtFilter.add hf.2.1 hg.2.1, fun m => ?_⟩
  · rw [cuspFunction_add hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.add hg.1
  · rw [qExpansion_add hf.1 hg.1, map_add]
    exact Subring.add_mem _ (hf.2.2 _) (hg.2.2 _)

theorem HasCyclotomicQExpansion.smul {f : ℍ → ℂ} (hf : HasCyclotomicQExpansion p f) {c : ℂ}
    (hc : c ∈ cyclotomicIntegers p) : HasCyclotomicQExpansion p (c • f) := by
  refine ⟨?_, Filter.BoundedAtFilter.smul c hf.2.1, fun m => ?_⟩
  · rw [cuspFunction_smul hf.1.continuousAt]
    exact hf.1.const_smul
  · rw [qExpansion_smul hf.1, PowerSeries.coeff_smul, smul_eq_mul]
    exact Subring.mul_mem _ hc (hf.2.2 _)

theorem cyclotomic_qexp_zero : HasCyclotomicQExpansion p 0 :=
  cyclotomic_qexp_of_hasSum 0 (fun _ => Subring.zero_mem _)
    (mdifferentiable_const : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun _ : ℍ => (0 : ℂ)) fun _ => by simp [hasSum_zero]

theorem HasCyclotomicQExpansion.pow {f : ℍ → ℂ} (hf : HasCyclotomicQExpansion p f) (m : ℕ) :
    HasCyclotomicQExpansion p (f ^ (m + 1)) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [_root_.pow_succ]; exact ih.mul hf

theorem cyclotomic_qexp_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, HasCyclotomicQExpansion p (f i)) : HasCyclotomicQExpansion p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) cyclotomic_qexp_zero hf

theorem mdifferentiable_mul {f g : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f * g) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at *
  exact hf.mul hg

theorem mdifferentiable_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → ℍ → ℂ)
    (hf : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f i)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (∑ i ∈ s, c i • f i) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h := fun i => (UpperHalfPlane.mdifferentiable_iff.mp (hf i)).const_smul (c i)
  convert DifferentiableOn.sum (u := s) fun i _ => h i using 1
  funext w
  simp [Finset.sum_apply]

theorem mdifferentiable_pow {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (m : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ^ m) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at *
  exact hf.pow m

omit [Fact p.Prime] in
theorem weight_eq_of_admissible_params {n s k : ℕ} (hT : admissibleParams p n s k) : 24 * k = 36 + 12 * s := by
  rcases hT.2.2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> norm_num

theorem qParam_mul_twentyfour_pow (τ : ℂ) : Periodic.qParam (24 * p) τ ^ 24 = Periodic.qParam p τ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem eta_pow_twentyfour_transform (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ↑(γ • τ) ^ 24 = denom γ τ ^ 12 * ModularForm.eta ↑τ ^ 24 := by
  have h := congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) τ
  have h' : ModularForm.discriminant (γ • τ) * denom γ τ ^ (-12 : ℤ) = ModularForm.discriminant τ := by
    rw [← ModularForm.SL_slash_apply]
    exact h
  simp only [ModularForm.discriminant] at h'
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  rw [_root_.zpow_neg, show ((12 : ℤ)) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast] at h'
  field_simp at h'
  linear_combination h'

end NormalizerThetaPowerModularity

open NormalizerThetaPowerModularity in
theorem normalizer_theta_power_modularity : NormalizerThetaPowerModularity := by
  intro hTLower hAuxThm p n s k _ κ ρ J x hp20 hT hS hW
  obtain ⟨hSlash2, hExp⟩ := hTLower p n s k κ ρ hp20 hT hS hW
  choose f hf _ _ _ using hAuxThm p n s k κ ρ hp20 hT hS hW
  choose a b hab _ using hExp
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ cartanNormalizer J,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = thetaComponent κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * averageOverNormalizer ρ J (thetaComponent κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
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
    have hC : averageOverNormalizer ρ J (thetaComponent κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * thetaComponent κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : averageOverNormalizer ρ J (thetaComponent κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          averageOverNormalizer ρ J (etaTwist κ s (γ • τ)) x := by
        rw [averageOverNormalizer_apply, averageOverNormalizer_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (tensor_action_mul_const_apply ρ h _ _ x).symm
      rw [L, thetaLevel, averageOverNormalizer_apply]
      simp_rw [tensor_action_mul_const_apply, tensor_action_comp]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [tensorAction, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := eta_pow_twentyfour_transform γ τ
    have hw := weight_eq_of_admissible_params hT
    have key : averageOverNormalizer ρ J (thetaComponent κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * thetaComponent κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc averageOverNormalizer ρ J (thetaComponent κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = averageOverNormalizer ρ J (thetaComponent κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = averageOverNormalizer ρ J (thetaComponent κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (averageOverNormalizer ρ J (thetaComponent κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * thetaComponent κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * thetaComponent κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have hTwentyFour := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [hTwentyFour, _root_.zpow_neg, zpow_natCast]
    field_simp
  have hNormLtDiv : ∀ τ, averageOverNormalizer ρ J (thetaComponent κ τ) x = ∑ z, c 1 z * thetaComponent κ τ z := by
    intro τ
    rw [averageOverNormalizer_apply]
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
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul], ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have hqParamPowMDiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr fun w hw => by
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
