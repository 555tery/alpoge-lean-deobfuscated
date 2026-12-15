/- Reading edition
Combines shift chain estimates, interpolation, distinct root factorization and
factorial-scaled integrality to show that admissible small variations of minimal
polynomial coefficients vanish.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.M.MinimalPolynomialRigidityViaRootBounds

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity ArithmeticCore.V.ArithmeticRigidity.Interpolation

namespace MinimalPolynomialRigidityReduction

theorem aeval_integer_linear_form {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem segmentPoint_C_mul {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    segmentPoint e v (MvPolynomial.C k * f) = (k : A) * segmentPoint e v f := by
  unfold segmentPoint
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem segmentPoint_integer_linear_form {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    segmentPoint y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.segmentPoint_finset_sum]
  simp only [segmentPoint_C_mul, CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.segment_point_X]

theorem sum_comp_eq_sum_fiber_card_mul {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_indicator_mul_eq_coordinate {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end MinimalPolynomialRigidityReduction

open MinimalPolynomialRigidityReduction in
theorem minpoly_rigidity_reduction : MinimalPolynomialRigidityReduction := by
  intro hPairModel hSetup hExistsSplit hInterpBound B c d n m Φ π z ξ hnB hc hCond hz hd v hv
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have hBPos : 0 < B := by omega
  have hKPos : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero hKPos.ne' (pow_ne_zero _ hBPos.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have hIntegralRat : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, rootsF, hinj, hsplit⟩ := hExistsSplit (z 0) d hIntegralRat hd
  obtain ⟨zc, hzcDef⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (rootsF a) := ⟨_, rfl⟩
  have hzcApply : ∀ a, zc a = τ (rootsF a) := fun a => by rw [hzcDef]
  have hSplitC : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have hTauComp : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← hTauComp, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hzcApply]
  have hzcRoot : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hSplitC]
    exact CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.prod_linear_eval_root_eq_zero zc a
  have hExistsConj : ∀ b, ∃ a, zc a = z b := fun b => by
    apply CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.exists_root_of_prod_eval_eq_zero
    rw [← hSplitC, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io hzc using hExistsConj
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (hzcRoot a)
  choose preimage2 hPreimage4 using hcz
  have hzcInj : Function.Injective zc := by rw [hzcDef]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective preimage2 := fun a a' h => hzcInj (by rw [← hPreimage4, ← hPreimage4, h])
    simpa using Fintype.card_le_of_injective preimage2 this
  have hdLeB : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible hIntegralRat).separable
  obtain ⟨R, hR⟩ := hSetup d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have hBetaVecEq : coefficientVariation zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc hSplitC
  have hCoeffZcEq : constraintCoeffs zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [constraintCoeffs]
    rw [← hSplitC, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hCoeffRootsEq : constraintCoeffs rootsF = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [constraintCoeffs]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hBetaIoEq : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, hzc]
  set w := NormedField.toAbsoluteValue ℂ with hwDef
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have hwProp : ShiftChainCondition w B (1 / B) := (hPairModel B hBPos).1
  set Λ : ℝ := 1 / c with hLambdaDef
  have hΛ : 0 ≤ Λ := by positivity
  have hLamLtOne : Λ < 1 := by rw [hLambdaDef, div_lt_one (by linarith)]; exact hcR
  have hwEvalLe : ∀ i, w (segmentPoint (constraintCoeffs zc) (coefficientVariation zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (constraintCoeffs zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := hv i
    have e₁ : segmentPoint (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((segmentPoint (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.segmentPoint_comp_ringHom
                (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.aeval_comp_ring_hom2 (Rat.castHom ℂ) _ (ξ i)
    rw [hCoeffZcEq, hBetaVecEq, e₁, e₂, hw, hw, CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.complex_norm_ratCast,
        CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.complex_norm_ratCast]
    have h₂ : ((c : ℚ) : ℝ) * |((segmentPoint (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [hLambdaDef, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have hFiberSumZero : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with hLamDef
    have hLamLowerBound : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [hLamDef, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have hAevalLinZero : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [aeval_integer_linear_form, hLamDef, ← sum_comp_eq_sum_fiber_card_mul S io zc]
      simp only [hzc]
      exact hz.fibre a'
    have hLinearEvalEqSum : segmentPoint zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [segmentPoint_integer_linear_form, hLamDef, ← sum_comp_eq_sum_fiber_card_mul S io β]
    by_contra hNonzero
    rw [← hLinearEvalEqSum] at hNonzero
    have h₁ := hCond.2 lam hLamLowerBound ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / segmentPoint zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) hwProp hzcInj hΛ hwEvalLe
      (by rw [hAevalLinZero, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ hNonzero, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hBPos.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have hBetaNormBound : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hLamLowerBound : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [aeval_integer_linear_form, sum_indicator_mul_eq_coordinate, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← hPreimage4 a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (preimage2 a)
    have h₁ := hCond.2 (fun b => if b = a then (1 : ℤ) else 0) hLamLowerBound ℂ w
        (1 / B) Λ zc β _ hwProp hzcInj hΛ hwEvalLe hle
    rw [segmentPoint_integer_linear_form, sum_indicator_mul_eq_coordinate, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, hzc 0⟩
  have hIntegralAll : ∀ b, IsIntegral ℤ (rootsF b) := by
    intro b
    have hMinpolyEq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (rootsF b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.prod_linear_eval_root_eq_zero rootsF b
    rw [hP, hMinpolyEq, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have hTauRadical : FieldCounting.radicalIntegral m (τ (rootsF a₀)) := by rw [← hzcApply, ha₀]; exact hz.radical
  have hXiAtOne : ControlsLinearForms B 1 ξ := ⟨hCond.1, fun lam hl => hCond.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := hInterpBound B d m F Φ τ rootsF R
      (fun i : Fin d => P.coeff i) v a₀ ξ hdLeB hXiAtOne hinj hIntegralAll hTauRadical hCoeffRootsEq
    (hR F rootsF hsplit) fun i => (hv i).2
  have hScaledAevalEq : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have hAevalZeroIntegral : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [hScaledAevalEq, ← ha₀, hzcApply]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.map_aeval_rat]
  have hAevalPi : FieldCounting.fibreSumZero π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [hScaledAevalEq, ← Finset.mul_sum, ← hBetaIoEq, hFiberSumZero a', mul_zero]
  have hAevalNormLt : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have hKPowLtC : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [hScaledAevalEq, norm_mul, Complex.norm_natCast, hBetaIoEq]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (hBetaNormBound _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [hLambdaDef]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr hKPowLtC) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ hAevalZeroIntegral hAevalPi hAevalNormLt
  rw [hScaledAevalEq, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (hzcRoot a)
  funext i
  have := congrFun hBetaVecEq i
  rw [hβ₀, CountingFieldsBounds2.Interpolation.MinimalPolynomialGrowthRigidity.rootCoeffVariation_zero, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ArithBounds.CountingFieldsBounds2.TowerConstants2
