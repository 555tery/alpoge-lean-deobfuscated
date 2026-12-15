/- Reading edition
Concludes that standard certificates exist with factorial denominator and enumeration
height bounds, given a family of parameter bound hypotheses.
-/

import P.Periods.C.CertificatesFromBoundedThetaValues
import P.Periods.U.UniformBoundsFromPeriodRepresentatives

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

open NumberField Presentation3

theorem standard_certificates_of_bounds {β S : ℕ → ℕ} (s : ∀ n, GeneratedByShort (β n) n (S n)) :
    MarkedPresentationExists β (fun n => (dimensionAdjustedFactorialBound (β n) (S n)).factorial) fun n k =>
      periodEnumerationHeightBound (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd hAux ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) hAux
  have : NeZero (certificateDenominator (dimension6 A) k) :=
    ⟨by unfold certificateDenominator relationDegree2; positivity⟩
  obtain ⟨e, he⟩ := isPrimitiveRoot_iff_exists_embedding2.1 root
  obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 A e).1
  obtain ⟨χ, hχ⟩ := (exists_period_data_and_finite_fixers K).1
  obtain ⟨_, hE, inv⟩ := (s n).exists_polarization2 K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.exists_affinePairCover2 hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (dimensionAdjustedFactorialBound (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : GaloisThetaSystem2 (dimension6 A) k (Points4 A (e.comp (algebraMap K AlgebraicClosureRat)))
    (pointwiseFixingSubgroup2 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).exists_bounded_split_torsion_values (presentationTorsionLevel (β n) k) K A e _ F d₁ d₂ hK good _
    (presentationTorsionLevel (dimension6 A) k) X (by unfold presentationTorsionLevel relationDegree2; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, hCover, classes, table⟩ :=
    exists_certificate_of_torsion_bounds (X := X) exists_period_data_and_finite_fixers galois_descent_of_period_matrices
    theta_reduction_criterion lattice_theta_spanning cover d₂ hn hK.1 ((inertia_discriminant_criterion K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans hAux))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [periodEnumerationHeightBound]
  refine ⟨m, C, valid, small, hCover, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he,
    X.isPeriodMatrix,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, lattice_cast_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end Reduction24.PeriodEncodingEnumeration
