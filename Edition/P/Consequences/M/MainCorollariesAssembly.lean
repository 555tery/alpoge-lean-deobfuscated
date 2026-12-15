/- Reading edition
Assembles the proven ingredient lemmas into the final elliptic curve counting corollaries,
their equivalences with the abc conjecture, computability of the explicit bounds, and the
primitive curve asymptotic.
-/

module

public import P.Consequences.C.CorollaryReductionSteps
public import P.Consequences.A.AbcSeventhPowerBound
public import P.Consequences.C.CurveToAbcTriple
public import P.Consequences.A.AxisCurveCountBound
public import P.Consequences.N.NaiveHeightBoxCount
public import P.Consequences.C.ComputableDiscriminantCountingBounds
public import P.Consequences.D.DerivedCountBound
public import P.Consequences.D.DiscriminantRegionVolume
public import P.Consequences.V.VolumeTailEstimate
public import P.Consequences.A.AsymptoticCountAssembly
public import P.Consequences.L.LargeCoefficientTail
public import P.Consequences.C.CurveBoxFiniteness
public import P.Consequences.A.AbcTripleToCurveFibres
public import P.Consequences.A.AbcFromEllipticCountingBounds
public import P.Consequences.J.JHeightVersusNaiveHeight
public import P.Consequences.J.JHeightCountBound
public import P.Consequences.R.RowwiseLatticeCount
public import P.Consequences.M.MoebiusZetaTenTailBound
public import P.Consequences.O.OmegaPowerBound
public import P.Consequences.N.NaiveHeightComparisons
public import P.Consequences.L.LocalExponentBounds
public import P.Consequences.M.MoebiusSievePrimitiveCount
public import P.Consequences.P.PrimitiveCurveAsymptotic
public import P.Consequences.R.RowLatticePointCount
public import P.Consequences.D.DiscriminantSliceVolumeApproximation
public import P.Consequences.S.ShortWeierstrassBasics
public import P.Consequences.D.DiscriminantRadicalCountingEstimate
public import P.Consequences.C.ConductorCountViaAbcTriples

public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData

theorem conductor_count_holds : ExplicitLargeHeightCountReduction :=
  conductor_count_of_steps abc_triple_of_curve radical_valuation_bound
    naive_height_conductor_relation abc_gives_power_bound abc_triple_fibre_bound two_pow_omega_le
    conductor_count_from_triples derive_radical_count_bound

theorem derived_count_holds : ExplicitConductorCountReduction :=
  derived_count_of_steps conductor_count_holds two_pow_omega_le axis_curve_count_bound
    naive_height_count_le derived_count_assembly

theorem jheight_count_holds : ExplicitJHeightCountReduction :=
  jheight_count_of_steps conductor_count_holds derived_count_holds
    jheight_le_naiveHeight jheight_count_from_bounds

theorem asymptotic_count_holds : ExplicitDiscriminantCountReduction :=
  asymptotic_of_steps conductor_count_holds disc_region_volume_spec
    volume_large_a_tail row_count_error slice_sum_volume_error_le box_finite
    box_count_from_row_counts primitive_count_moebius_inversion moebius_partial_sum_error
    primitive_count_of_ingredients large_A_tail_bound asymptotic_count_assembly

theorem abc_implies_conductor_bound : LargeHeightCountFromAbc :=
  conductor_bound_of_abc2 conductor_count_holds

theorem abc_implies_derived_bound : ConductorCountFromAbc :=
  derived_bound_of_abc derived_count_holds

theorem abc_implies_jheight_bound : JHeightCountFromAbc := jheight_bound_of_abc jheight_count_holds

theorem abc_implies_asymptotic : DiscriminantAsymptoticFromAbc := asymptotic_of_abc asymptotic_count_holds

theorem bound_functions_computable : CountingConstantsComputable := computable_derived_count_bounds

theorem computable_bounds_of_effective_abc2 (hA : EffectiveAbc)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ CoprimeRadicalCountFamily C) :
    (∃ D, Computable D ∧ LargeHeightCountFamily D) ∧ (∃ D, Computable D ∧ ConductorCountFamily D) ∧
      (∃ D, Computable D ∧ LargeJHeightCountFamily D) ∧ (∃ D, Computable D ∧ SignedDiscriminantCountFamily D) := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  obtain ⟨h₁, h₂, h₃, h₄⟩ := bound_functions_computable K C hK hC
  exact ⟨⟨_, h₁, conductor_count_holds K C hK' hC'⟩,
    ⟨_, h₂, derived_count_holds K C hK' hC'⟩, ⟨_, h₃, jheight_count_holds K C hK' hC'⟩,
    ⟨_, h₄, asymptotic_count_holds K C hK' hC'⟩⟩

theorem abc_of_conductor_count_bound (h : LargeHeightCountBound) : ExplicitEstimateStatements := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, naturalInequality_of_count_bound hε hC⟩

theorem abc_family_of_count_family (C : ℕ → ℕ) (h : LargeHeightCountFamily C) :
    ReciprocalNaturalInequalities fun n => max (C n) 2 := fun n => by
  simpa using naturalInequality_of_count_bound (by positivity) (h n)

theorem abc_of_jheight_count_bound (h : LargeJHeightCountBound) : ExplicitEstimateStatements := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, naturalInequality_of_jHeight_count_bound hC⟩

theorem conductor_count_iff_abc (hC : CoprimeRadicalCountBound) : LargeHeightCountBound ↔ ExplicitEstimateStatements :=
  ⟨abc_of_conductor_count_bound, fun hA => abc_implies_conductor_bound hA hC⟩

theorem jheight_count_iff_abc (hC : CoprimeRadicalCountBound) : LargeJHeightCountBound ↔ ExplicitEstimateStatements :=
  ⟨abc_of_jheight_count_bound, fun hA => abc_implies_jheight_bound hA hC⟩

theorem discRegion_volume_mem_unit {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < unitDiscriminantVolume σ ∧ unitDiscriminantVolume σ ≤ 1 :=
  ⟨(disc_region_volume_spec σ hσ).2.1, (disc_region_volume_spec σ hσ).2.2.1⟩

theorem primitive_count_asymptotic : TruncatedPrimitiveAsymptotic :=
  primitive_count_of_ingredients disc_region_volume_spec volume_large_a_tail
    (box_count_from_row_counts row_count_error slice_sum_volume_error_le box_finite)
    box_finite primitive_count_moebius_inversion moebius_partial_sum_error

theorem axis_count_bound_holds : ZeroCoefficientCountBound := axis_curve_count_bound two_pow_omega_le

end ArithmeticResults.DiscriminantCounting
