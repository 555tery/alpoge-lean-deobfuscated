/- Reading edition
Establishes coordinate valuation and logarithmic Jacobian identities for a transcendence
basis and iterates a valuation-ascent step to prove the approximate unit bound or
separation dichotomy.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace approx_unit_bound_of_iterated_step

theorem bounded_mono215 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem alg_of_size_mono2 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  unfold AlgOfSize2 Exceptional2 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono215 h hb, hz⟩

theorem graded_family_mono18 {d : ℕ} (X : DifferentialFieldPresentation d) {s s' N : ℕ} {e : Fin N → X.K} (h : s ≤ s') (he : X.StructuralData s e) :
    X.StructuralData s' e := by
  unfold DifferentialFieldPresentation.StructuralData at *
  exact ⟨he.1.trans h, fun i => alg_of_size_mono2 h (he.2 i)⟩

theorem valuation_size_mono {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : IsBoundedDivisorial s τ O) : IsBoundedDivisorial s' τ O := by
  unfold IsBoundedDivisorial at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => alg_of_size_mono2 h (hs i), hu⟩

theorem bounded_valuation_separation_mono {d : ℕ} (X : DifferentialFieldPresentation d) {s s' : ℕ} {b : X.K} {S : Set X.K} (h : s ≤ s')
    (hb : X.HasBoundedValuationSeparation s b S) : X.HasBoundedValuationSeparation s' b S := by
  unfold DifferentialFieldPresentation.HasBoundedValuationSeparation at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, valuation_size_mono h hO, alg_of_size_mono2 h hl, hbl, hS⟩

theorem coord_ne_zero4 {d : ℕ} (X : DifferentialFieldPresentation d) (i : Fin X.n) : X.τ i ≠ 0 :=
  X.basis.1.ne_zero i

theorem dimension_le_coord_count2 {d : ℕ} (X : DifferentialFieldPresentation d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  simpa using Fintype.card_le_of_injective X.T hT

theorem valuation_coord_eq_one {d : ℕ} (X : DifferentialFieldPresentation d) {O : ValuationSubring X.K} (hO : X.Good O) (i : Fin X.n) :
    O.valuation (X.τ i) = 1 := by
  unfold DifferentialFieldPresentation.Good at hO
  have hT : X.T i ≠ 0 := by
    intro h
    apply coord_ne_zero4 X i
    simp [DifferentialFieldPresentation.τ, h, X.zero]
  have := hO.2 (X.T i) 0 hT
  rwa [X.zero, sub_zero] at this

theorem alg_of_size_two_coord3 {d : ℕ} (X : DifferentialFieldPresentation d) (i : Fin X.n) : AlgOfSize2 2 X.τ (X.τ i) := by
  unfold AlgOfSize2 Exceptional2
  refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  · have h1 := (polynomial_bound_properties2 (Option (Fin X.n)) (Option (Fin X.n)) 0 0 0 0).2.2.1
    have hn := (polynomial_bound_properties2 (Option (Fin X.n)) (Option (Fin X.n)) 1 0
      (MvPolynomial.X (some i)) 0).2.2.2.2.1 (h1 (some i))
    exact (polynomial_bound_properties2 (Option (Fin X.n)) (Option (Fin X.n)) 1 0 (MvPolynomial.X none)
      (-MvPolynomial.X (some i)) ).2.2.2.2.2.1 (h1 none) hn
  · simp

theorem bounded_family_coords {d s : ℕ} (X : DifferentialFieldPresentation d) (hy : X.StructuralData s X.y) : X.StructuralData s X.τ := by
  unfold DifferentialFieldPresentation.StructuralData at *
  exact ⟨(dimension_le_coord_count2 X).trans hy.1, fun i => alg_of_size_mono2 (by omega) (alg_of_size_two_coord3 X i)⟩

theorem logJacDet_coords_eq_prod_inv {d : ℕ} (X : DifferentialFieldPresentation d) : placeVolumeSum X.D X.τ = ∏ i, (X.τ i)⁻¹ := by
  unfold placeVolumeSum
  have : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) = Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, X.dual a i, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_diagonal]

theorem valuation_logJacDet_coords_eq_one {d : ℕ} (X : DifferentialFieldPresentation d) {O : ValuationSubring X.K} (hO : X.Good O) :
    O.valuation (placeVolumeSum X.D X.τ) = 1 := by
  rw [logJacDet_coords_eq_prod_inv, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, valuation_coord_eq_one X hO i, inv_one]

theorem exists_strict_factor_for_succ_pow {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K} (hPiNe19 : π ≠ 0)
    (hPiLe2 : O.valuation π ≤ 1) (hPiLt : 0 < k → O.valuation π < 1) (hk : 1 ≤ O.valuation (π ^ k * a))
    (ha' : a' ≠ 0) (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, π' ≠ 0 ∧ O.valuation π' ≤ 1 ∧ O.valuation π' < 1 ∧
      1 ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hk
    exact absurd hk (not_le.mpr zero_lt_one)
  set ρ := a / a' with hρ
  have hScaledRhoLower : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have hRhoPos : ρ ≠ 0 := div_ne_zero ha ha'
  have hRhoIneq : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [hScaledRhoLower, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := by gcongr
  rw [hScaledRhoLower, map_mul, map_mul, map_pow] at hk
  by_cases hc : k = 0 ∨ O.valuation π ≤ O.valuation ρ
  · refine ⟨ρ, hRhoPos, hRhoIneq.le, hRhoIneq, ?_⟩
    have hPowBound8 : O.valuation π ^ k ≤ O.valuation ρ ^ k := by
      rcases hc with rfl | hc
      · simp
      · exact pow_le_pow_left' hc k
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation ρ ^ k * (O.valuation ρ * O.valuation a') := by gcongr
      _ = O.valuation ρ ^ k * O.valuation ρ * O.valuation a' := by rw [mul_assoc]
  · rw [not_or, not_le] at hc
    refine ⟨π, hPiNe19, hPiLe2, hPiLt (Nat.pos_of_ne_zero hc.1), ?_⟩
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation π ^ k * (O.valuation π * O.valuation a') := by gcongr; exact hc.2.le
      _ = O.valuation π ^ k * O.valuation π * O.valuation a' := by rw [mul_assoc]

end approx_unit_bound_of_iterated_step

open approx_unit_bound_of_iterated_step in
theorem approx_unit_bound_of_iterated_step : DeriveApproxUnitBoundOrSep := by
  intro G G' hIndexJ hR s d L m X b O hy hL hLAux2 hms hb hO
  have hG := hIndexJ.1
  have hsG : ∀ k ≤ L, G^[k] s ≤ G' s := fun k hk =>
    (hG.iterate_growth_le_tower hk le_rfl).trans ((hG.iterate_le_jump (hLAux2.trans (hG.le_growth_iterate 99 s))).trans
      (by simpa using hIndexJ.2 s))
  have key : ∀ k ≤ L, X.HasApproximateUnitBound O L m b ∨ X.HasBoundedValuationSeparation (G' s) b {f | X.IsForm2 m f} ∨
      ∃ u : Fin X.n → X.K, X.StructuralData (G^[k] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        placeVolumeSum X.D u ≠ 0 ∧ ∃ π : X.K, π ≠ 0 ∧ O.valuation π ≤ 1 ∧ (0 < k → O.valuation π < 1) ∧
          1 ≤ O.valuation (π ^ k * placeVolumeSum X.D u) := by
    intro k hk
    induction k with
    | zero =>
      have hWitness := valuation_logJacDet_coords_eq_one X hO
      refine Or.inr (Or.inr ⟨X.τ, bounded_family_coords X hy, valuation_coord_eq_one X hO, ?_, 1, one_ne_zero, by simp,
        by simp, by rw [pow_zero, one_mul, hWitness]⟩)
      intro h
      rw [h, map_zero] at hWitness
      exact zero_ne_one hWitness
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, hu0, π, hPiNe19, hPiLe2, hPiLt, hπ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k] s := hG.le_growth_iterate k s
      rcases hR (G^[k] s) d m X b O u (graded_family_mono18 X hsk hy) (hms.trans hsk) (alg_of_size_mono2 hsk hb)
          hO hu hu1 hu0 with hle | ⟨u', hu', hUnitLe, hlt⟩ | hsep
      · left
        unfold DifferentialFieldPresentation.HasApproximateUnitBound
        exact ⟨u, hu1, Or.inl hle⟩
      · have hMeanZero : placeVolumeSum X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact (not_lt.mpr zero_le) hlt
        obtain ⟨π', h0, h1, h2, h3⟩ := exists_strict_factor_for_succ_pow hPiNe19 hPiLe2 hPiLt hπ hMeanZero hlt
        refine Or.inr (Or.inr ⟨u', ?_, hUnitLe, hMeanZero, π', h0, h1, fun _ => h2, h3⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (bounded_valuation_separation_mono X ?_ hsep))
        rw [← Function.iterate_succ_apply' G k s]
        exact hsG _ hk
  rcases key L le_rfl with h | h | ⟨u, -, hu1, -, π, hPiNe19, -, hPiLt, hπ⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    unfold DifferentialFieldPresentation.HasApproximateUnitBound
    exact ⟨u, hu1, Or.inr ⟨π, hPiNe19, hPiLt hL, hπ⟩⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
