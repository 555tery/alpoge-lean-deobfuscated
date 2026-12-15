/- Reading edition
Proves auxiliary height transfer and monotonicity of integral presentation data, and shows
ideal vanishing survives reduction modulo primes after rescaling by an invertible integer.
-/

import P.NumberFields.E.ExplicitInequalityStatements
import P.Vojta.W.WittRootSplittingAndChartEstimates
import P.Vojta.W.WittMonotonicityAndQuotientHeights

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory ArithmeticCore.V ArithmeticCore.V.PeriodRepresentation Polynomial NumberField

theorem period_transfer_of_level_downward_closure : PeriodTransferOfLevelDownwardClosure := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE intervalProjection2 hτ hℬ hB F _ _ J c t ϑ a b hD hc hCoeffBound3 htJ hComparisonStep hDNe2 hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hWEval : (𝒜.W.map (evalParamsVars c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (evalParamsVars c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact intervalProjection2 F c t ϑ hc hDNe2 hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalCoeffPoly, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := aeval_loss_weight_at_neg_one_eq_one hN hE hτ F
  have hBD : evalParamsVars c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDNe2 hWEval hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hWitness := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hWitness
  rw [ht't] at hWitness
  simp only [show t' (.inr none) = ϑ from rfl] at hWitness
  obtain ⟨u, hu, -, hWitness⟩ := hWitness
  have hη : (𝒜.W.map (evalParamsVars c t)).eval ϑ * u = 0 := by rw [hWEval, zero_mul]
  have hAD : evalParamsVars c t 𝒜.D ≠ 0 := hDNe2
  have hRatio : ∀ f, evalCoeffPoly c t' 0 (ℬ.β f) / evalParamsVars c t' ℬ.D =
      evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D := by
    intro f
    obtain ⟨-, hUnique, -⟩ := hWitness f
    have h := hUnique (evalCoeffPoly c t' 0 (ℬ.β f) / evalParamsVars c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, evalParamsVars c t' ℬ.D * Z w = evalCoeffPoly c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalCoeffPoly c t ϑ (𝒜.z f i) / evalParamsVars c t 𝒜.D := by
    intro f Z hDataZ
    obtain ⟨hBetaUnit, -, hStrict⟩ := hWitness f
    obtain ⟨h1, h2, h3, h4⟩ := hStrict Z hDataZ
    simp only [hη, neg_zero] at h1 h2 h3
    have hBetaNe : ((𝒜.β f).map (evalParamsVars c t)).eval ϑ ≠ 0 := hBetaUnit.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hBetaNe (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hBetaNe)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hDataZ : ∀ f w, evalParamsVars c t' ℬ.D * (evalCoeffPoly c t' 0 (ℬ.z f w) / evalParamsVars c t' ℬ.D) =
      evalCoeffPoly c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have hZeroHeightBound : StatementData.ht (0 : F) ≤ C * J := by
    have h0 : StatementData.ht (0 : F) = 0 := by simp [StatementData.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ StatementData.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hComparisonStep
  refine hB F J c t' 0 a b hD hc hCoeffBound3 ?_ hZeroHeightBound hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hComparisonStep, htJ _]
  · rw [evalCoeffPoly, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hRatio f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact finite_place_le_one_of_cases w (hzf w) (key (b w) _ (hDataZ (b w)) i)
  · intro v i
    exact infinite_place_le_one_of_cases v (hzi v) (key (a v) _ (hDataZ (a v)) i)
  · rw [show (fun f => evalCoeffPoly c t' 0 (ℬ.β f) / evalParamsVars c t' ℬ.D) = _ from funext hRatio]
    exact hδ

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2

end

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)
open ArithmeticCore.V.Vojta (Bounded2)
open ArithmeticCore.V.Vojta.TransferCertificate.LiftingBoundStep (hasWeightedAuxiliarySubspace_mono2 polynomial_bound_mono)
open Fintype (card)

namespace quotientHeightStep

theorem integral_presentation_mono (hL : heightScaleProperties) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : IntegralPresentationData den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (hIndexJ : 0 ≤ J) : IntegralPresentationData den num k' B' ρ J c z τ M where
  transferCost := ((hL F).2 B').2.2 B hB |>.trans h.transferCost
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  hDenNeZero2 := h.hDenNeZero2
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hIndexJ)⟩

end quotientHeightStep

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2

end

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
  ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open StatementData (ht)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open Fintype (card)

namespace QuotientHeightStep

theorem vanishes_on_ideal_of_reduction {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : VanishesOnIdeal I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : VanishesOnIdeal I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := HeightEstimates2.eval_homogeneous_scale (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have hXZero : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := HeightEstimates2.eval_homogeneous_scale (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hSqrtBound3 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hSqrtBound3, hXZero, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem log_norm_le_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have h := ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2
  rw [div_le_iff₀ hd]
  linarith

end QuotientHeightStep

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2

end
