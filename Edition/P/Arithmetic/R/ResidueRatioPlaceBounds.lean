/- Reading edition
Combines first-order power series evaluation, root invariant identities and extension of
absolute values to derive placewise estimates for residue ratios.
-/

module
public import P.Arithmetic.N.NonarchimedeanLocalFactorReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial NumberField ArithmeticCore.One ArithmeticCore.UniformSelection.PolyNorms

namespace LocalTangentBoundOfRootEstimates

theorem constant_coeff_aeval_eq_eval2 {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.eval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem coeff_one_aeval_eq_sum_pderiv {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.eval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.eval _), map_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem exists_root_invariant_log_deriv_lift (hS : ReflectedAuxiliaryListProperties) {L : Type} [Field L] [CharZero L] {d : ℕ} {t u : Fin d → ℚ}
    {γ : Fin d → PowerSeries ℚ} (hγ : IsRootInvariantTangentLift t u γ) {s : PowerSeries L}
    (hs : s ∈ reflectedAuxiliaryList (fun l => PowerSeries.map (algebraMap ℚ L) (γ l))) :
    ∃ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s = (MvPolynomial.eval t f : L) ∧
        logDerivativeAtZero s = (directionalLogDeriv t u f : L) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap ℚ L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries ℚ) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap ℚ L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap ℚ L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : ∀ l, PowerSeries.constantCoeff (γ l) = t l := fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have hc' : (fun l => PowerSeries.constantCoeff (γ l)) = t := funext hc
  have hConstCoeffEval : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.eval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constant_coeff_aeval_eq_eval2, hc']
  have hLinearCoeffEval : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l := by
    rw [coeff_one_aeval_eq_sum_pderiv, hc']
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap ℚ L)).toRatAlgHom (MvPolynomial.aeval γ f)) =
      algebraMap ℚ L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) := fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, hConstCoeffEval, map_eq_zero_iff _ (algebraMap ℚ L).injective] at h0
    rw [hγ.2 _ hs₀ (hConstCoeffEval.trans h0), map_zero]
  · rw [hm, hConstCoeffEval, eq_ratCast]
  · rw [logDerivativeAtZero, hm, hm, hConstCoeffEval, hLinearCoeffEval, eq_ratCast, eq_ratCast, directionalLogDeriv, Rat.cast_div]

theorem prod_x_sub_c_monic_degree_and_roots {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem signed_prod_comp_one_sub {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem exists_alg_closed_abv_extension2 (hE : NonarchimedeanExtensionToAlgClosed) {F : Type} [Field F] [NumberField F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ w 2 = 2) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ, fun z => ?_,
      Or.inr ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_ofNat]
      norm_num

theorem bounds2 (hS : ReflectedAuxiliaryListProperties) (hA : RootSeriesFactorization) (hR : RootValuationLogDerivativeTransfer) (hT : NonarchimedeanRootLogDerivativeBound)
    {F : Type} [Field F] [NumberField F] (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → ℚ)
    (γ : Fin d → PowerSeries ℚ) (hd : Module.finrank ℚ F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (hGeneric9 : IsRootInvariantTangentLift (lmulCharpolyCoeffs d x₀) u γ) {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L)
    (w' : AbsoluteValue L ℝ) (hAbsExtension : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ w 2 = 2)
    (hLogBound28 : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f : F) ≤ 1) :
    w (residueRatio x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (residueRatio x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ≠ 0 →
        padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f)) < 1) →
        w x₀ = 1 → w (residueRatio x₀ u) < 1 := by
  have hcard : Fintype.card (F →ₐ[ℚ] L) = d := (AlgHom.card ℚ F L).trans hd
  obtain ⟨η, hη, hChartAux⟩ := hA F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd hGeneric9
  set i₀ := Fintype.equivFinOfCardEq hcard ι.toRatAlgHom
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀]
  have hEtaConstCoeff : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(hChartAux i₀).1, hσ]
  have hCoeffOne : PowerSeries.coeff 1 (η i₀) = ι (residueRatio x₀ u) := by rw [(hChartAux i₀).2, hσ]
  have hsym : ∀ s ∈ reflectedAuxiliaryList (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (logDerivativeAtZero s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := exists_root_invariant_log_deriv_lift hS hGeneric9 hs
    refine ⟨h0, ?_⟩
    rw [hj, ← map_ratCast ι, hAbsExtension]
    exact hLogBound28 f hf
  obtain ⟨hm₁, hn₁, he₁⟩ := prod_x_sub_c_monic_degree_and_roots η
  obtain ⟨hm₂, hn₂, he₂⟩ := prod_x_sub_c_monic_degree_and_roots fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← signed_prod_comp_one_sub, ← hη] at hm₂ hn₂ he₂
  have hSymLeft := fun s hs => hsym s (List.mem_append_left _ hs)
  have hSymRight := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hEtaConstCoeff
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (residueRatio x₀ u) := by simp [hCoeffOne, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hEtaConstCoeff, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (logDerivativeAtZero (η i₀)) = w (residueRatio x₀ u) / w x₀ := by rw [logDerivativeAtZero, hEtaConstCoeff, hCoeffOne, map_div₀, hAbsExtension, hAbsExtension]
  have hj₂ : w' (logDerivativeAtZero (1 - η i₀)) = w (residueRatio x₀ u) / w (1 - x₀) := by
    rw [logDerivativeAtZero, hy0, hy1, map_div₀, AbsoluteValue.map_neg, hAbsExtension, hAbsExtension]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, hAbsExtension]
  refine ⟨?_, fun q hq hPrimeAux hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hSymLeft).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy hSymRight).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have := Fact.mk hq
  have hQ : ∀ r : ℚ, w' (r : L) = padicNorm q r := fun r => by rw [← map_ratCast ι, hAbsExtension, hwq]
  have hNonarchimedean : IsNonarchimedean w' := by
    refine hna.resolve_right fun h2 => ?_
    have h := hQ 2
    rw [← map_ratCast ι, hAbsExtension, Rat.cast_ofNat, h2] at h
    have : padicNorm q ((2 : ℕ) : ℚ) ≤ 1 := padicNorm.of_nat 2
    have : (2 : ℝ) ≤ 1 := by rw [h]; exact_mod_cast this
    norm_num at this
  have hFactorialValueOne : w' (d.factorial : L) = 1 := by
    have h := hQ d.factorial
    rw [Rat.cast_natCast] at h
    rw [h, (padicNorm.nat_eq_one_iff _).2 fun h' => absurd ((hq.dvd_factorial).1 h') (not_le.2 hPrimeAux)]
    simp
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hNonarchimedean hFactorialValueOne hSymLeft
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hNonarchimedean hFactorialValueOne hSymRight
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun ρ hρ hcong hRhoAux => ?_⟩
  have hQValueInv : w' (q : L) = (q : ℝ)⁻¹ := by
    have h := hQ q
    rw [Rat.cast_natCast] at h
    rw [h, padicNorm.padicNorm_p_of_prime]
    push_cast
    rfl
  have hRhoValueLeOne : w' (ρ : L) ≤ 1 := by
    rw [hQ]
    exact_mod_cast hρ
  have hc : ∀ s ∈ rootInvariants2 d (monicOfCoeffs fun l => PowerSeries.map (algebraMap ℚ L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w' (logDerivativeAtZero s - ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := exists_root_invariant_log_deriv_lift hS hGeneric9 (List.mem_append_left _ hs)
    have hWitness : MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ≠ 0 := fun hWitness => hs0 (h0 (by rw [hc0, hWitness, Rat.cast_zero]))
    refine ⟨padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f), ?_, ?_⟩
    · rw [hc0, hQ, padicNorm.eq_zpow_of_nonzero hWitness]
      push_cast
      rfl
    · have h := hQ (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f))
      push_cast at h
      rw [hj, h]
      exact_mod_cast hcong f hf hWitness
  obtain ⟨e, -, he0, he1⟩ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hSymLeft).2 q ρ hq hPrimeAux hNonarchimedean hQValueInv hRhoValueLeOne hc
  rw [hEtaConstCoeff, hAbsExtension, hRhoAux] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by exact_mod_cast hq.pos)] at h
    have hlq : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hlq
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, hRhoAux, div_one] at he1
  exact he1

end LocalTangentBoundOfRootEstimates

theorem residue_ratio_place : LocalTangentBoundOfRootEstimates := by
  intro hS hA hR hT hE F _ _ w d x₀ u γ hd hx0 hx1 hGeneric9 hw 𝒮 hLogBound28
  obtain ⟨L, _, _, _, ι, w', hAbsExtension, hna⟩ := LocalTangentBoundOfRootEstimates.exists_alg_closed_abv_extension2 hE w hw
  exact LocalTangentBoundOfRootEstimates.bounds2 hS hA hR hT w x₀ u γ hd hx0 hx1 hGeneric9 ι w' hAbsExtension hna hLogBound28

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
