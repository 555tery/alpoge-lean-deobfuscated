/- Reading edition
Develops the theta interpolation criterion using the exponential function exp(πit),
including primitivity of exp(πi/M²) of order 2M² and equivalence with scaled complex theta
value tuples.
-/

import P.Periods.M.MinorRankAndOrthogonalAnnihilators
import P.Periods.T.ThetaInterpolationCoefficientFormula
import P.Periods.H.HeightBoundsForThetaRelations

open ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

open Finset Matrix ArithmeticCore.AbelianHeights2 MvPolynomial BoundedFourierSystems

variable {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {g M : ℕ} {ζ : R}
  {y : BoundedCoordinatePair (Fin g) M → R}

theorem theta_criterion_map_injective_iff {φ : R →+* S} (h : Function.Injective φ) :
    ThetaInterpolationCriterion (φ ζ) (φ ∘ y) ↔ ThetaInterpolationCriterion ζ y := by
  have h₁ : ∀ j, φ ζ ^ j = 1 ↔ ζ ^ j = 1 := fun j => by rw [← map_pow, map_eq_one_iff φ h]
  refine and_congr (by simp only [ne_eq, h₁]) (and_congr (by
    simp only [Function.comp, map_ne_zero_iff φ h]) ?_)
  rw [← minor_rank_map_of_injective h (gramConstrainedSum2 ζ), ← minor_rank_map_of_injective h fun o : Option _ => o.elim _ (gramConstrainedSum2 ζ)]
  refine Eq.congr (congrArg _ (funext fun o => funext fun μ => ?_)) (by simp only [map_gramConstrainedSum])
  cases o <;> simp [map_gramConstrainedSum]

theorem ThetaInterpolationCriterion.isPrimitiveRoot (h : ThetaInterpolationCriterion ζ y) (hM : M ≠ 0) : IsPrimitiveRoot ζ (2 * M ^ 2) := by
  exact .mk_of_lt ζ (by positivity) h.1.1 fun j h₀ hj => h.1.2 j (mem_Ioo.2 ⟨h₀, hj⟩)

private theorem modEq_half_iff_reducesTo (hM : M ≠ 0) (h₄ : 4 ∣ M) (b : BoundedCoordinatePair (Fin g) M)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ModEqPair (M / 2) (integerRepresentatives b) ((M / 4) • l) ↔
      TorsionCongruent 2 (boundedToRealPair b) (scaledLatticePoint 4 l) := by
  obtain ⟨m, rfl⟩ := h₄
  have m₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  have key (u : ℕ) (v k : ℤ) : (u : ℝ) / (4 * m : ℕ) - ((4 : ℕ) : ℝ)⁻¹ * v = ((2 : ℕ) : ℝ)⁻¹ * k ↔
      (u : ℤ) - m * v = (2 * m : ℕ) * k := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  rw [show 4 * m / 2 = 2 * m by omega, show 4 * m / 4 = m by omega]
  simp only [ModEqPair, TorsionCongruent, scaledLatticePoint, boundedToRealPair, integerToRealPair, integerRepresentatives,
    Prod.ext_iff, funext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, key,
      forall_and]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨k, h, h'⟩ => ⟨fun i => ⟨_, h i⟩, fun i => ⟨_, h' i⟩⟩⟩
  choose k hk using h
  choose k' hk' using h'
  exact ⟨(k, k'), hk, hk'⟩

theorem forall_quarter_iff_exists_cover (hM : M ≠ 0) (h₄ : 4 ∣ M) (p : BoundedCoordinatePair (Fin g) M → Prop) :
    (∀ a : BoundedCoordinatePair (Fin g) 4, ∃ b, ModEqPair (M / 2) (integerRepresentatives b) ((M / 4) • integerRepresentatives a) ∧
      p b) ↔ ∃ χ, CoversQuarterClasses χ ∧ ∀ c, p (χ c) := by
  simp only [modEq_half_iff_reducesTo hM h₄]
  refine ⟨fun h => ?_, fun ⟨χ, hχ, hp⟩ a => (hχ _ (reduces_to_zero_iff.2 ⟨_, rfl⟩)).elim fun c hc =>
    ⟨_, hc, hp c⟩⟩
  choose χ h₁ h₂ using fun c : BoundedCoordinatePair (Fin g) 2 => h (fun i => (c.1 i).castLE (by
    norm_num), fun i => (c.2 i).castLE (by norm_num))
  refine ⟨χ, fun q hq => ?_, h₂⟩
  obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 hq
  have lt (x : ℤ) : (x % 2).toNat < 2 := by omega
  refine ⟨(fun i => ⟨_, lt (l.1 i)⟩, fun i => ⟨_, lt (l.2 i)⟩), (h₁ _).trans
    (TorsionCongruent.symm ⟨(fun i => l.1 i / 2, fun i => l.2 i / 2), ?_⟩)⟩
  have key (x : ℤ) :
    ((4 : ℕ) : ℝ)⁻¹ * x - ((4 : ℕ) : ℝ)⁻¹ * (((x % 2).toNat : ℤ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ *
    (x / 2 : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (show x = (x % 2).toNat + 2 * (x / 2) by omega)
    push_cast at this ⊢
    linarith
  exact Prod.ext (funext fun i => key _) (funext fun i => key _)

theorem aeval_formalTheta_eq_zero (hM : M ≠ 0) {G : MvPolynomial (ThetaCharacteristic g M) ℂ}
    (h : ∀ q ∈ thetaNullLocus g M, eval q G = 0) : aeval (formalThetaConstant M (expPiI (2 / M ^ 2))) G = 0 := by
  have one : IsPeriodMatrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨isSymm_one.smul _, by
    convert PosDef.one (n := Fin g) (R := ℝ) using 1
    ext i j
    by_cases e : i = j <;> simp [one_apply, e]⟩
  obtain ⟨ξ, hξ⟩ := exists_period_coords_of_is_symm hM one.1
  refine HasFourierExpansion.eq_zero_of_represents_zero (H := {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)}) (fun η hη =>
    ?_) is_open_period_domain
    ⟨ξ, show IsPeriodMatrix (periodMatrixOfCoords M ξ) from hξ.symm ▸ one⟩ fun η hη t => siegel_period_shift_of_im_nonneg hη (by
      simp)
  convert HasFourierExpansion.aeval (thetaConstant_hasFourierExpansion hM) G η hη using 1
  exact (h _ ⟨_, hη, 1, one_ne_zero, (one_smul _ _).symm⟩).symm

private theorem phase_eq_pow (b : BoundedCoordinatePair (Fin g) M) :
    characteristicPhase4 b = expPiI (1 / M ^ 2) ^ ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ) := by
  rw [characteristicPhase4, expPiI, expPiI, ← Complex.exp_nat_mul, mul_left_comm, dotProduct, Nat.cast_sum,
    Finset.sum_mul]
  refine congrArg (fun s => Complex.exp (_ * s)) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [complexifyVector, boundedToRealPair]
  push_cast
  ring

private theorem isPrimitiveRoot_exp_inv_sq2 (hM : M ≠ 0) :
    IsPrimitiveRoot (expPiI (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [expPiI]
  push_cast
  ring_nf

private theorem vanishes_on_cone_iff (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) {D : ℕ} (c : (Fin D →
    BoundedCoordinatePair (Fin g) M) → ℂ) :
    (∀ q ∈ thetaNullLocus g M, eval q (∑ μ, C (c μ) * ∏ j, X (μ j)) = 0) ↔
      ∀ d, c ⬝ᵥ gramConstrainedSum2 (t := dimensionLevelPowerBound g M ^ 3 * D) (expPiI (1 / M ^ 2)) d = 0 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have sq : expPiI (1 / M ^ 2) ^ 2 = expPiI (2 / M ^ 2) := by
    rw [sq, ← exp_pi_i_add, ← add_div, one_add_one_eq_two]
  have coeff : ∀ (d) (n : Sym2 (Fin g) →₀ ℕ), (∀ i j, n s(i, j) = d i j) →
      c ⬝ᵥ gramConstrainedSum2 (t := dimensionLevelPowerBound g M ^ 3 * D) (expPiI (1 / M ^ 2)) d = MvPowerSeries.coeff
        n
        (aeval (formalThetaConstant M (expPiI (2 / M ^ 2))) (∑ μ, C (c μ) * ∏ j,
          X (μ j) : MvPolynomial _ ℂ)) := fun d n h => by
    simp only [dotProduct, map_sum, map_mul, map_prod, aeval_C, aeval_X,
      MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul,
        interpolation_entry_eq_theta_coeff _ hM (isPrimitiveRoot_exp_inv_sq2 hM).pow_eq_one h, sq,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h d => ?_, fun h => (vanishing_iff_jet_coeffs_zero g M hL h₄ D _ ?_).2 fun n hn => ?_⟩
  · by_cases hd : ∀ i j, d i j = d j i
    · rw [coeff d (Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => d i j, fun i j =>
        congrArg _ (hd i j)⟩))
        fun _ _ => rfl, aeval_formalTheta_eq_zero hM h, map_zero]
    · obtain ⟨i, j, hd⟩ := by simpa only [not_forall] using hd
      simp only [dotProduct, interpolation_entry_zero_of_asymm _ hd, mul_zero, sum_const_zero]
  · exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
  · rw [← coeff (fun i j => ⟨n s(i, j), Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hn)⟩) n
      fun _ _ => rfl, h]

theorem thetaNull_iff_exists_periodMatrix (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) {e : R →+* ℂ} (he : Function.Injective e)
    (hζ : e ζ = expPiI (1 / M ^ 2)) : ThetaInterpolationCriterion ζ y ↔ ∃ Ω, IsPeriodMatrix Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧
      thetaNullValue M Ω = κ • (e ∘ y) := by
  classical
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have prim := isPrimitiveRoot_exp_inv_sq2 hM
  have ne (b : BoundedCoordinatePair (Fin g) M) : characteristicPhase4 b ≠ 0 := exp_pi_i_ne_zero _
  have cone : (∃ Ω, IsPeriodMatrix Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ thetaNullValue M Ω = κ • (e ∘ y)) ↔
      (fun b => characteristicPhase4 b * e (y b)) ∈ thetaNullLocus g M := by
    refine exists_congr fun Ω => and_congr_right fun h => ⟨fun ⟨κ, hNonzero55, k⟩ => ⟨κ⁻¹, inv_ne_zero hNonzero55,
      funext fun b => ?_⟩,
      fun ⟨κ, hNonzero55, k⟩ => ⟨κ⁻¹, inv_ne_zero hNonzero55, funext fun b => mul_left_cancel₀ (ne b) ?_⟩⟩
    · rw [Pi.smul_apply, thetaValue_eq_phase_mul_theta h.1,
        show theta7 Ω (boundedToRealPair b) = κ * e (y b) from congrFun k b,
        smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ hNonzero55]
    · rw [thetaNullValue, ← thetaValue_eq_phase_mul_theta h.1, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        Function.comp,
        congrFun k b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hNonzero55]
  rw [cone, thetaCone_iff_homogeneous_vanishing g M hL h₄, ← theta_criterion_map_injective_iff he, hζ, ThetaInterpolationCriterion, forall_quarter_iff_exists_cover hM h₄,
    minor_rank_cons_eq_iff_mem_span,
    mem_span_iff_dot_product_zero, and_iff_right ⟨prim.pow_eq_one, fun j hj =>
      prim.pow_ne_one_of_pos_of_lt (mem_Ioo.1 hj).1.ne' (mem_Ioo.1 hj).2⟩]
  refine and_congr (by simp [ne]) ⟨fun h G hG rel => ?_, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := BoxCounting.exists_monomial_expansion5 _ G hG
    simpa [dotProduct, phase_eq_pow] using h c ((vanishes_on_cone_iff hL h₄ c).1 rel)
  · simpa [dotProduct, phase_eq_pow] using h _ (IsHomogeneous.sum _ _ _ fun μ _ =>
      IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _)
      ((vanishes_on_cone_iff hL h₄ c).2 hc)

end Reduction24.PeriodEncodingEnumeration
