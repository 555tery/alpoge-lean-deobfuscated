/- Reading edition
Constructs unit coordinates with controlled derivatives and iterates frame improvement to
obtain either an approximate unit bound or bounded valuation separation.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace unit_alternative_of_frame_improvement

theorem bounded_mono213 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_X7 {σ : Type} (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem bounded_C_of_nat_abs_le_pow {σ : Type} {g : ℕ} (c : ℤ) (h : c.natAbs ≤ 2 ^ g) :
    Bounded2 g (MvPolynomial.C c : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 c h

theorem bounded_neg6 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 h

theorem bounded_add6 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (polynomial_bound_properties2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded_mul49 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem alg_of_size_mono2 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  unfold AlgOfSize2 Exceptional2 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono213 h hb, hz⟩

theorem graded_family_mono11 {n r : ℕ} (F : DifferentialField n) {s s' : ℕ} {e : Fin r → F.K} (h : s ≤ s') (he : F.StructuralData s e) :
    F.StructuralData s' e := by
  unfold DifferentialField.StructuralData at *
  exact ⟨he.1.trans h, fun i => alg_of_size_mono2 h (he.2 i)⟩

theorem has_point_expansion_mono4 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : CombinedExplicitBoundsForm.HasBoundedFieldGenerators g z) : CombinedExplicitBoundsForm.HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => alg_of_size_mono2 h (hw l), hg⟩

theorem valuation_size_mono {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : IsBoundedDivisorial s τ O) : IsBoundedDivisorial s' τ O := by
  unfold IsBoundedDivisorial at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => alg_of_size_mono2 h (hs i), hu⟩

theorem separates_fibers_mono {n : ℕ} (F : DifferentialField n) {s s' : ℕ} {b : F.K} {S : Set F.K} (h : s ≤ s')
    (hb : F.HasBoundedValuationSeparation s b S) : F.HasBoundedValuationSeparation s' b S := by
  unfold DifferentialField.HasBoundedValuationSeparation at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, valuation_size_mono h hO, alg_of_size_mono2 h hl, hbl, hS⟩

theorem exists_unit_with_diagonal_derivative {n : ℕ} (F : DifferentialField n) (O : ValuationSubring F.K) (i : Fin n) :
    ∃ u d : F.K, O.valuation u = 1 ∧ AlgOfSize2 4 F.τ u ∧ d ≠ 0 ∧
      (∀ a, F.D a u = if a = i then d else 0) ∧
      ∀ B, 1 ≤ B → O.valuation (F.τ i) ≤ B → (O.valuation d)⁻¹ ≤ B ^ 2 := by
  have hTauNonneg : F.τ i ≠ 0 := F.basis.1.ne_zero i
  rcases lt_trichotomy (O.valuation (F.τ i)) 1 with h | h | h
  · refine ⟨1 + F.τ i, 1, Valuation.map_one_add_of_lt _ h, ?_, one_ne_zero, ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none + -MvPolynomial.X (some i)) + MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact bounded_mono213 (by norm_num)
          (bounded_add6 (bounded_add6 (bounded_X7 _) (bounded_neg6 (bounded_X7 _))) (bounded_C_of_nat_abs_le_pow (-1) (by norm_num)))
      · simp
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, F.dual a i, zero_add]
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · refine ⟨F.τ i, 1, h, ?_, one_ne_zero, fun a => F.dual a i, ?_⟩
    · refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin n) => o.elim (1 : ℤ) 0)) h0
        simp at this
      · exact bounded_mono213 (by norm_num) (bounded_add6 (bounded_X7 _) (bounded_neg6 (bounded_X7 _)))
      · simp
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · have hWitness : O.valuation (F.τ i)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + (F.τ i)⁻¹, -((F.τ i)⁻¹ ^ 2), Valuation.map_one_add_of_lt _ hWitness, ?_,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hTauNonneg)), ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none * MvPolynomial.X (some i) + -MvPolynomial.X (some i)) +
        MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact bounded_mono213 (by norm_num)
          (bounded_add6 (bounded_add6 (bounded_mul49 (bounded_X7 _) (bounded_X7 _)) (bounded_mono213 (by norm_num) (bounded_neg6 (bounded_X7 _))))
            (bounded_C_of_nat_abs_le_pow (-1) (by norm_num)))
      · simp
        field_simp
        ring
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_inv, F.dual a i, zero_add]
      split_ifs <;> simp
    · intro B _ hB
      rw [Valuation.map_neg, map_pow, map_inv₀, inv_pow, inv_inv]
      exact pow_le_pow_left' hB 2

theorem volume_eq_prod_of_diagonal {n : ℕ} (F : DifferentialField n) (u d : Fin n → F.K)
    (hD : ∀ i a, F.D a (u i) = if a = i then d i else 0) :
    placeVolumeSum F.D u = ∏ i, d i / u i := by
  unfold placeVolumeSum
  have : (Matrix.of fun a i => F.D a (u i) / u i) = Matrix.diagonal fun i => d i / u i := by
    ext a i
    rw [Matrix.of_apply, hD i a, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, Matrix.det_diagonal]

theorem exists_graded_units_with_inv_volume_bound {n : ℕ} (F : DifferentialField n) (O : ValuationSubring F.K) {s : ℕ} (hn : n ≤ s) (h4 : 4 ≤ s) :
    ∃ u : Fin n → F.K, F.StructuralData s u ∧ (∀ i, O.valuation (u i) = 1) ∧ placeVolumeSum F.D u ≠ 0 ∧
      F.HasValuationGrowthBound O (2 * n) (placeVolumeSum F.D u)⁻¹ := by
  choose u d hu hs hd hD hB using exists_unit_with_diagonal_derivative F O
  have hlv := volume_eq_prod_of_diagonal F u d hD
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨u, ⟨by simpa using hn, fun i => alg_of_size_mono2 h4 (hs i)⟩, hu, ?_, ?_⟩
  · rw [hlv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hd i) (hu0 i)
  · intro B hB1 hτ
    rw [hlv, map_inv₀, map_prod]
    simp only [map_div₀, hu, div_one]
    rw [← Finset.prod_inv_distrib]
    calc ∏ i, (O.valuation (d i))⁻¹ ≤ ∏ _i : Fin n, B ^ 2 :=
          Finset.prod_le_prod fun i _ => hB i B hB1 (hτ i)
      _ = B ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem exists_small_factor_for_succ_pow {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K}
    (hPiLt2 : O.valuation π < 1) (hk : π ^ k * a ≠ 0) (ha' : a' ≠ 0)
    (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, O.valuation π' < 1 ∧ π' ^ (k + 1) * a' ≠ 0 ∧
      O.valuation (π ^ k * a) ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hk
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / a' := ⟨_, rfl⟩
  have hScaledRhoLower : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have hRhoPos : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero ha ha'
  have hRhoIneq : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [hScaledRhoLower, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := mul_le_mul_left hc _
  rw [hScaledRhoLower]
  rcases lt_or_ge (O.valuation ρ) (O.valuation π) with h | h
  · have hπ : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    refine ⟨π, hPiLt2, mul_ne_zero (pow_ne_zero _ hπ) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left h.le _) _
  · refine ⟨ρ, hRhoIneq, mul_ne_zero (pow_ne_zero _ hRhoPos) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_left' h k) _

theorem inverse_pole_bound_of_val_le {n : ℕ} (F : DifferentialField n) {O : ValuationSubring F.K} {e : ℕ} {x x' : F.K}
    (hx : x ≠ 0) (hle : O.valuation x ≤ O.valuation x') (hP : F.HasValuationGrowthBound O e x⁻¹) :
    F.HasValuationGrowthBound O e x'⁻¹ := by
  intro B hB hτ
  refine le_trans ?_ (hP B hB hτ)
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hle

end unit_alternative_of_frame_improvement

open unit_alternative_of_frame_improvement in
theorem unit_alternative_of_frame_improvement : UnitAlternativeFromImprovement := by
  intro G G' hIndexJ hR s n L m r X t b O homogeneous_eq_span_variable_pow ht hLAux2 hms hb hO
  have hG := hIndexJ.1
  have hsG : ∀ k ≤ L + 1, G^[k + 1] s ≤ G' s := fun k hk =>
    (hG.iterate_le_jump (by have := hG.add_le_iterate 99 s; omega)).trans (by simpa using hIndexJ.2 s)
  have h4 : 4 ≤ G s := by
    refine le_trans ?_ (hG.2 s)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n ≤ G s := homogeneous_eq_span_variable_pow.2.1.trans (hG.le_growth_iterate 1 s)
  have key : ∀ k ≤ L, X.HasApproximateUnitBound O L m b ∨ X.HasBoundedValuationSeparation (G' s) b {f | X.HasUnitDivisorialBound t m f} ∨
      ∃ u : Fin n → X.K, X.StructuralData (G^[k + 1] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        ∃ π : X.K, O.valuation π < 1 ∧ π ^ k * placeVolumeSum X.D u ≠ 0 ∧
          X.HasValuationGrowthBound O (2 * n) (π ^ k * placeVolumeSum X.D u)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨u, hu, hu1, hu0, hP⟩ := exists_graded_units_with_inv_volume_bound X O hn h4
      refine Or.inr (Or.inr ⟨u, by simpa using hu, hu1, 0, by rw [map_zero]; exact zero_lt_one,
        by simpa using hu0, by simpa using hP⟩)
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, π, hPiLt2, hPiNe20, hP⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k + 1] s := hG.le_growth_iterate (k + 1) s
      have hu0 : placeVolumeSum X.D u ≠ 0 := right_ne_zero_of_mul hPiNe20
      rcases hR (G^[k + 1] s) n m r X t b O u (has_point_expansion_mono4 hsk homogeneous_eq_span_variable_pow) (graded_family_mono11 X hsk ht)
          (hms.trans hsk) (alg_of_size_mono2 hsk hb) hO hu hu1 hu0 with
        hle | ⟨u', hu', hUnitAlg, hlt⟩ | hsep
      · exact Or.inl ⟨u, hu1, Or.inl hle⟩
      · have hMeanZero : placeVolumeSum X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact not_lt_zero hlt
        obtain ⟨π', h1, h2, h3⟩ := exists_small_factor_for_succ_pow hPiLt2 hPiNe20 hMeanZero hlt
        refine Or.inr (Or.inr ⟨u', ?_, hUnitAlg, π', h1, h2, inverse_pole_bound_of_val_le X hPiNe20 h3 hP⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (separates_fibers_mono X ?_ hsep))
        rw [← Function.iterate_succ_apply' G (k + 1) s]
        exact hsG (k + 1) (by omega)
  rcases key L le_rfl with h | h | ⟨u, -, hu1, π, hPiLt2, hPiNe20, hP⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨u, hu1, Or.inr ⟨π, hPiLt2, hPiNe20, hP⟩⟩

end ArithmeticCore.MilnorWood2.Cone
