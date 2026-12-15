/- Reading edition
Computes constant and linear coefficients of polynomials evaluated at power series,
describes root invariants, and embeds absolute values into algebraically closed fields to
prove the local log-factor bound.
-/

import P.Arithmetic.T.TangentHeightReductionFramework
import P.Arithmetic.N.NonarchimedeanAlgebraicClosureExtension
import P.Arithmetic.C.CoprimeNaturalAbsoluteValue

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial NumberField ArithmeticCore.One

namespace ResidueRatioPlaceReduction

theorem constantCoeff_aeval3 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem coeff_one_aeval_eq_sum_pderiv {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval3]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem exists_symbol_poly_with_coeff_data (hS : ReflectedAuxiliaryListProperties) {k L : Type} [Field k] [NumberField k] [Field L] [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : IsRootInvariantTangentLift t u γ) {s : PowerSeries L}
    (hs : s ∈ reflectedAuxiliaryList (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s = algebraMap k L (MvPolynomial.aeval t f) ∧
        logDerivativeAtZero s = algebraMap k L (directionalLogDeriv t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have hCoeffZero : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval3, hc]
  have hLinearCoeffEval : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [coeff_one_aeval_eq_sum_pderiv, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) := fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, hCoeffZero, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (hCoeffZero.trans h0), map_zero]
  · rw [hm, hCoeffZero]
  · rw [logDerivativeAtZero, hm, hm, hCoeffZero, hLinearCoeffEval, directionalLogDeriv, map_div₀]

theorem prod_linear_monic_degree_roots {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem prod_linear_comp_one_sub {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem exists_abs_extension_alg_closed (hE : ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound.NonarchimedeanExtensionToAlgClosed) {F : Type} [Field F] [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ, fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp

theorem bounds2 (hS : ReflectedAuxiliaryListProperties) (hA : RootSeriesFactorization) (hR : RootValuationLogDerivativeTransfer) (hT : NonarchimedeanRootLogDerivativeBound)
    (hC : rootLogDerivRationalExponent) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (hGamma16 : IsRootInvariantTangentLift (lmulCharpolyCoeffs k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (hExtend6 : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (hLogBound28 : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (directionalLogDeriv (lmulCharpolyCoeffs k d x₀) u f)) ≤ 1) :
    w (residueRatio x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (residueRatio x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (directionalLogDeriv (lmulCharpolyCoeffs k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (residueRatio x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => hExtend6 _
  let iotaAlg : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, hEta2⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd hGamma16
  set i₀ := Fintype.equivFinOfCardEq hcard iotaAlg
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, iotaAlg]
  have hEtaConstCoeff : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(hEta2 i₀).1, hσ]
  have hCoeffOne : PowerSeries.coeff 1 (η i₀) = ι (residueRatio x₀ u) := by rw [(hEta2 i₀).2, hσ]
  have hsym : ∀ s ∈ reflectedAuxiliaryList (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (logDerivativeAtZero s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := exists_symbol_poly_with_coeff_data hS hGamma16 hs
    exact ⟨h0, by rw [hj, hk]; exact hLogBound28 f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := prod_linear_monic_degree_roots η
  obtain ⟨hm₂, hn₂, he₂⟩ := prod_linear_monic_degree_roots fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prod_linear_comp_one_sub, ← hη] at hm₂ hn₂ he₂
  have hSymLeft := fun s hs => hsym s (List.mem_append_left _ hs)
  have hSymRight := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hEtaConstCoeff
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (residueRatio x₀ u) := by simp [hCoeffOne, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hEtaConstCoeff, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (logDerivativeAtZero (η i₀)) = w (residueRatio x₀ u) / w x₀ := by rw [logDerivativeAtZero, hEtaConstCoeff, hCoeffOne, map_div₀, hExtend6, hExtend6]
  have hj₂ : w' (logDerivativeAtZero (1 - η i₀)) = w (residueRatio x₀ u) / w (1 - x₀) := by
    rw [logDerivativeAtZero, hy0, hy1, map_div₀, AbsoluteValue.map_neg, hExtend6, hExtend6]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, hExtend6]
  refine ⟨?_, fun q hq hPrimeAux hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hSymLeft).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy hSymRight).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have hwqLt : w' (q : L) < 1 := by rw [← map_natCast ι, hExtend6]; exact hwq
  have hNonarch : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have hFactOne : w' (d.factorial : L) = 1 :=
    natCast_eq_one_of_coprime L w' q d.factorial hq hNonarch hwqLt fun h => absurd (hq.dvd_factorial.1 h) (not_le.2 hPrimeAux)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hNonarch hFactOne hSymLeft
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hNonarch hFactOne hSymRight
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong hBound => ?_⟩
  have hRhoLe : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ rootInvariants2 d (monicOfCoeffs fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w' (logDerivativeAtZero s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := exists_symbol_poly_with_coeff_data hS hGamma16 (List.mem_append_left _ hs)
    have hWitness : MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 := fun hWitness => hs0 (h0 (by rw [hc0, hWitness, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf hWitness
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hSymLeft hq hPrimeAux
    hNonarch hwqLt hN hRhoLe hc
  rw [hEtaConstCoeff, hExtend6, hBound] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have hLogNe : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hLogNe
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, hBound, div_one] at he1
  exact he1

end ResidueRatioPlaceReduction

theorem residue_ratio_place_reduction : ResidueRatioPlaceReduction := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 hGamma16 hw 𝒮 hLogBound28
  obtain ⟨L, _, _, _, ι, w', hExtend6, hna⟩ :=
    ResidueRatioPlaceReduction.exists_abs_extension_alg_closed ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound.extend_nonarchimedean_absolute_value w hw
  exact ResidueRatioPlaceReduction.bounds2 hS hA hR hT hC w x₀ u γ hd hx0 hx1 hGamma16 ι w' hExtend6 hna hLogBound28

end ArithmeticCore.UniformExplicitBoundsForm
