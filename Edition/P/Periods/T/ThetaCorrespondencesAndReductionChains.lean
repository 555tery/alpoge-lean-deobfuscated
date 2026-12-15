/- Reading edition
Derives theta and first derivative transformation formulas, extends compatible changes of
periods to reduction chains, and establishes integral translation and level-two
nonvanishing properties.
-/

import P.ExplicitBounds.T.ThetaCoordinateSeparationAndImmersion
import P.Periods.T.TransformedThetaCoordinateBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : SymplecticAutomorphism ν} {κ : ℂ}

theorem SymplecticAutomorphism.ThetaTransforms.translate_theta_transform (h : T.ThetaTransforms Ω W κ) (c a : RealCoordinatePair ν) :
    twisted_translate 1 c (theta7 Ω) a =
    κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c)) * twisted_translate 1
      (T.map c + scaledLatticePoint 2 T.unitCharacteristic) (theta7 W) (T.map a) := by
  rw [twisted_translate, h.2.2, twisted_translate, twisted_translate, map_add, add_assoc, ← T.sym_map,
    symplectic_add_left, symplectic_add_right]
  simp only [ofReal_one, one_mul, ofReal_add, exp_pi_i_add]
  ring

theorem det_option_block_eq (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j =>
      k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem SymplecticAutomorphism.ThetaTransforms.exists_first_jet_transform_matrix (h : T.ThetaTransforms Ω W κ) (hPeriod12 : IsPeriodMatrix Ω)
    (hW : IsPeriodMatrix W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      jets2 Ω c = (κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c))) • jets2 W
        (T.map c + scaledLatticePoint 2 T.unitCharacteristic) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_option_block_eq A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.translate_theta_transform c 0
    simp only [twisted_translate, map_zero, zero_add, symplecticPairing3, Prod.fst_zero, Prod.snd_zero,
      dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, exp_pi_i_zero, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, jets_none_eq_theta_char hPeriod12.1, jets_none_eq_theta_char hW.1, this,
      symplecticPairing3]
  | some j =>
    obtain ⟨P, hP⟩ := hPeriod12.exists_period_map_equiv
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := hasDerivAt_translate_theta_char2 hPeriod12 c a
    have h2 := (hasDerivAt_translate_theta_char2 hW (T.map c + scaledLatticePoint 2 T.unitCharacteristic) (T.map a)).const_mul
      (κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c)))
    simp only [h.translate_theta_transform c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem SymplecticAutomorphism.exists_affine_compatible (T : SymplecticAutomorphism ν) :
    ∃ γ : ThetaTransformation3 ν, ∀ Ω W κ, IsPeriodMatrix Ω → IsPeriodMatrix W → T.ThetaTransforms Ω W κ →
      γ.AffineCompatible Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (scaledLatticePoint n l) = scaledLatticePoint n l' := fun n l =>
    (T.inverseMap l).imp fun l' e => by rw [scaledLatticePoint, scaledLatticePoint, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (scaledLatticePoint 2 T.unitCharacteristic)),
    fun a => expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map a)), fun n a a' => ?_, ⟨T.unitCharacteristic, by
      simp⟩,
    fun a => norm_ex_ofReal _, fun M l _ => ?_⟩, fun Ω W κ hPeriod12 hW h => ⟨κ, h.1, fun a => ?_,
      fun A => ?_⟩⟩
  · simp only [TorsionCongruent, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.forwardMap l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, scaledLatticePoint, scaledLatticePoint, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, scaledLatticePoint, scaledLatticePoint, symplectic_smul_left, symplectic_smul_right,
      symplectic_lattice_pair, expPiI, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.unitCharacteristic.1 ⬝ᵥ l'.2 - T.unitCharacteristic.2 ⬝ᵥ l'.1)]
    generalize T.unitCharacteristic.1 ⬝ᵥ l'.2 - T.unitCharacteristic.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, twisted_translate, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.exists_first_jet_transform_matrix hPeriod12 hW
    have e : (of fun i j => jets2 Ω (A i) j) = of (fun i j =>
      (κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map (A i)))) *
        ((of fun i j => jets2 W (T.map (A i) + scaledLatticePoint 2 T.unitCharacteristic) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [jetDeterminant2, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, jetDeterminant2]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem SymplecticAutomorphism.ThetaTransforms.exists_norm_theta_eq (h : T.ThetaTransforms Ω W κ) (c : RealCoordinatePair ν) :
    ∃ a, ‖theta7 Ω a‖ = ‖κ‖ * ‖theta7 W c‖ := by
  refine ⟨T.map.symm (c - scaledLatticePoint 2 T.unitCharacteristic), ?_⟩
  rw [h.2.2, twisted_translate, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one,
    one_mul,
    norm_ex_ofReal, one_mul]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem ForwardStep.isPeriodMatrix (s : ForwardStep Ω W) (h : IsPeriodMatrix Ω) : IsPeriodMatrix W := by
  cases s with
  | translate S hS => exact siegel_add_symmetric_int h hS
  | rotate U hU => exact siegel_unimodular_congruence h hU
  | invert i => exact isPeriodMatrix_partialInversionMatrix h i

theorem exists_theta_norm_translate2 (h : IsPeriodMatrix Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm)
    (c : RealCoordinatePair ν) :
    ∃ a, ‖theta7 (Ω + S.map (↑)) c‖ = ‖theta7 Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_theta_transform_translation hS
  obtain ⟨a, ha⟩ := (hT Ω h).exists_norm_theta_eq c
  exact ⟨a, by simp [ha]⟩

theorem exists_theta_norm_unimodular2 (h : IsPeriodMatrix Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det)
    (c : RealCoordinatePair ν) :
    ∃ a, ‖theta7 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖theta7 Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_theta_transform_unimodular hU
  obtain ⟨a, ha⟩ := (hT Ω h).exists_norm_theta_eq c
  exact ⟨a, by simp [ha]⟩

theorem exists_theta_norm_sq_partial_inv2 (h : IsPeriodMatrix Ω) (i : ν) (c : RealCoordinatePair ν) :
    ∃ a, ‖theta7 (partialInversion i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖theta7 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (partial_inversion_theta_compatible h i).exists_norm_theta_eq c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using diagonal_im_pos h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc,
    mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem exists_change_of_surjective_transform (T : SymplecticAutomorphism ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z,
    IsPeriodMatrix Z → IsPeriodMatrix (f Z))
    (h₂ : ∀ Z, IsPeriodMatrix Z → ∃ Y, IsPeriodMatrix Y ∧ f Y = Z) (h₃ : ∀ Z, IsPeriodMatrix Z →
      ∃ κ, T.ThetaTransforms Z (f Z) κ) (h : IsPeriodMatrix Ω) :
    ∃ γ : ThetaTransformation3 ν, γ.IsBijectiveOnPeriods ∧ γ.AffineCompatible Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.exists_affine_compatible
  have k : ∀ Z, IsPeriodMatrix Z → γ.AffineCompatible Z (f Z) :=
    fun Z hDataZ => (h₃ Z hDataZ).elim fun κ => hγ _ _ κ hDataZ (h₁ Z hDataZ)
  refine ⟨γ, ⟨fun Z hDataZ => ⟨_, h₁ Z hDataZ, k Z hDataZ⟩, fun Z hDataZ => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z hDataZ
  exact ⟨Y, hY, k Y hY⟩

theorem ForwardStep.exists_affine_compatible (s : ForwardStep Ω W) (h : IsPeriodMatrix Ω) :
    ∃ γ : ThetaTransformation3 ν, γ.IsBijectiveOnPeriods ∧ γ.AffineCompatible Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_theta_transform_translation hS
    have := exists_change_of_surjective_transform T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k =>
      siegel_add_symmetric_int k hS)
      (fun _ k => exists_siegel_add_symmetric_int_eq k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_theta_transform_unimodular hU
    have := exists_change_of_surjective_transform T (f := fun Z =>
      (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => siegel_unimodular_congruence k hU) (fun _ k => exists_siegel_unimodular_congr_eq k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact exists_change_of_surjective_transform _ (fun _ k => isPeriodMatrix_partialInversionMatrix k i)
      (fun _ k => exists_partial_inversion_preimage k i) (fun Z k => ⟨_, partial_inversion_theta_compatible k i⟩) h

theorem siegel_of_forward_steps (c : Relation.ReflTransGen ForwardStep Ω W) (h : IsPeriodMatrix Ω) :
    IsPeriodMatrix W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.isPeriodMatrix ih

theorem exists_change_of_forward_steps : ReductionStepRealization := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := ThetaTransformation3.exists_identity_change (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.exists_affine_compatible (siegel_of_forward_steps c h)
    obtain ⟨ε, hε⟩ := γ.exists_composite_change δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z hDataZ => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, hDataZ, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, hDataZ, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z hDataZ
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem theta_first_jet_translation_law : JetsQuasiperiodicity := fun _ _ h a =>
  ⟨jets_none_eq_theta_char h.1 a, fun m j => by rw [jets_add_integral, add_comm]⟩

theorem exists_nonzero_theta_level_two : ThetaNonvanishingInClass := by
  intro g Ω h q
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.theta_coordinates_ne_zero (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + boundedToRealPair b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e =>
    hb ?_⟩
  · ext i <;> simp [boundedToRealPair, scaledLatticePoint, integerToRealPair, div_eq_inv_mul]
  · simp [thetaCoordinates, twisted_translate, smul_smul, e]

end Reduction24

end
