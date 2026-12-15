/- Reading edition
Combines rank reduction, first integral estimates, and volume comparisons to extend the
volume excess bound from ranks below n to ranks below n + 1.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.D.DerivationsDeterminedByTranscendenceBases
public import P.Vojta.D.DerivationExpansionFromUniqueness
public import P.Arithmetic.S.SpecializationBoundMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7
open ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly

private theorem iterate_le_two_stage_bounds {G G₁ H G' : ℕ → ℕ} (hA : TwoStageLift G G₁ H G') {i b x : ℕ} (hx : x ≤ G^[i] b)
    (hi : i ≤ 99) : x ≤ H b ∧ x ≤ H^[99] b ∧ x ≤ G' b := by
  have h₁ : x ≤ H b := (hA.1.le hx hi).trans (hA.2.1 b)
  have h₂ : x ≤ H^[99] b :=
    h₁.trans (by simpa using hA.2.2.1.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) (le_refl b))
  exact ⟨h₁, h₂, h₂.trans (hA.2.2.2 b)⟩

private theorem iterate_le_admissible_height {G G₁ H G' : ℕ → ℕ} (hA : TwoStageLift G G₁ H G') {X : GaussianRayAgreement} {g : ℕ} {J : ℝ}
    (hd : X.StronglyAdmissible G' g J) {i x : ℕ} (hx : x ≤ G^[i] g) (hi : i ≤ 99) : (x : ℝ) ≤ J := by
  obtain ⟨-, -, g', hg', hPolyBound, -⟩ := hd
  have h₁ : x ≤ H^[99] g := (iterate_le_two_stage_bounds hA hx hi).2.1
  have h₂ : H^[99] g ≤ H^[99] g' := hA.2.2.1.iterate_growth_le_tower le_rfl hg'
  exact (Nat.cast_le.mpr (h₁.trans (h₂.trans (hA.2.2.2 g')))).trans hPolyBound.1

private theorem derivation_rank_le_dimension (X : GaussianRayAgreement) {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hWitness : X.IndependentVerticalDerivations g v) :
    r ≤ X.s := by
  classical
  have hExp := (ArithmeticCore.V.AbcCriteria.Assumptions2.derivation_consequences_of_uniqueness ArithmeticCore.V.LogJacobianBounds.derivation_eq_zero_of_basis).1
  have hDual : ArithmeticCore.V.LogJacobianBounds.IsDualDerivationFamily X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hSpan : ∀ a, v a ∈ Submodule.span X.K ((Finset.univ.image X.D : Finset _) : Set _) := by
    intro a
    rw [hExp X.K X.κ X.s X.T X.D X.basis hDual (v a) (hWitness.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span_aux' v hWitness.2.1 _ (by rintro _ ⟨a, rfl⟩; exact hSpan a)
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

private theorem growth_iterate_quadratic_bounds {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    8 * (g + 1) ^ 2 ≤ G^[3] g ∧ 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g ∧ G (8 * (g + 1) ^ 2) ≤ G^[4] g ∧
      (8 * (g + 1) ^ 2 + 1) * G (G (8 * (g + 1) ^ 2)) ≤ G^[6] g := by
  have a₁ : g + 1 ≤ G^[1] g := by simpa using hG.lowerTail g
  have a₂ : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have a₃ : 8 * (g + 1) ^ 2 ≤ G^[3] g := by
    rw [sq]; exact hG.val_prod_le_add a₂ (hG.val_prod_le_add a₁ a₁)
  have a₄ : 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g :=
    hG.val_add_le a₃ (le_trans (by norm_num) (hG.up a₂ (by norm_num)))
  have a₅ : G (8 * (g + 1) ^ 2) ≤ G^[4] g := hG.growth_le_step a₃
  have a₆ : G (G (8 * (g + 1) ^ 2)) ≤ G^[5] g := hG.growth_le_step a₅
  exact ⟨a₃, a₄, a₅, hG.val_prod_le_add (hG.up a₄ (by norm_num)) a₆⟩

private theorem scaled_error_div_quadratic_le (g : ℕ) {J : ℝ} (hIndexJ : 0 ≤ J) :
    (2 * g + 5) * (J / ((8 * (g + 1) ^ 2 : ℕ) + 1)) ≤ J / (g + 1) := by
  have hp : (0 : ℝ) < (8 * (g + 1) ^ 2 : ℕ) + 1 := by positivity
  have hq : (0 : ℝ) < g + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  have h : ((2 * g + 5) * (g + 1) : ℝ) ≤ (8 * (g + 1) ^ 2 : ℕ) + 1 := by
    push_cast; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hIndexJ]

theorem volume_excess_induction_step : SymmetricTowerExcessBoundInductionStep := by
  intro mono n G G₁ H G' hA values exists_normalized_translate_dichotomy exceptional_mono3 preliminary_hypotheses space step below X E Φ r g v J hr hEvent hΦ hWitness
  have hG : Good G := hA.1.1
  have hH : Good H := hA.2.2.1
  have hGG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (iterate_le_two_stage_bounds hA le_rfl hi).2.2
  have hIndexJ : 0 ≤ J := by
    obtain ⟨-, -, g', -, hPolyBound, -⟩ := hEvent
    exact GaussianRayAgreement.nonneg_of_polynomial_bound X hPolyBound
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · exact below X E Φ r g v J hlt
      (mono G G' X g g 0 J hG le_rfl le_rfl (fun b _ => hGG' 3 (by norm_num) b) hEvent) hΦ hWitness
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨b₃, b₄, hIntermediateBound, b₆⟩ := growth_iterate_quadratic_bounds hG g
  set g₂ := 8 * (g + 1) ^ 2 with hg₂
  set g₃ := G g₂ with hg₃
  have hgLeTwo : g ≤ g₂ := by rw [hg₂]; nlinarith
  have hg23 : g₂ ≤ g₃ := (hG.lowerTail g₂).le
  have hgLeThree : g ≤ g₃ := hgLeTwo.trans hg23
  have hRealizableTwo2 : X.Admissible4 g₂ (G g₂) J :=
    GaussianRayAgreement.locally_realizable_of_iterate_bound X mono values hG (k := 3) hgLeTwo b₃ (fun b _ => hGG' _ (by norm_num) b) hEvent
  have hRealizableThree : X.Admissible4 g₃ (G g₃) J :=
    GaussianRayAgreement.locally_realizable_of_iterate_bound X mono values hG (k := 4) hgLeThree hIntermediateBound (fun b _ => hGG' _ (by norm_num) b) hEvent
  have hAdmissibleMono : X.StronglyAdmissible H g₃ J := by
    refine mono H G' X g g₃ 1 J hH hgLeThree (by simpa using (iterate_le_two_stage_bounds hA hIntermediateBound (by norm_num)).1) ?_ hEvent
    intro b _
    exact (hH.iterate_growth_le_tower (i := 1 + 3) (j := 99) (by norm_num) le_rfl).trans (hA.2.2.2 b)
  have hEventThree : X.StronglyAdmissible G g₃ J :=
    mono G G' X g g₃ 4 J hG hgLeThree hIntermediateBound (fun b _ => hGG' _ (by norm_num) b) hEvent
  have hLogEq : r ≤ g := by
    have h := hEvent.1.card_le
    have := derivation_rank_le_dimension X hWitness.1
    omega
  set u := J / ((g₂ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hp₂ : (0 : ℝ) < (g₂ : ℝ) + 1 := by positivity
  have hSwap3 : (G g₃ : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hp₂, mul_comm]
    exact_mod_cast iterate_le_admissible_height hA hEvent b₆ (by norm_num)
  have hStep8 : (2 * g + 5) * u ≤ J / (g + 1) := scaled_error_div_quadratic_le g hIndexJ
  have hDivLeU : J / ((g₃ : ℝ) + 1) ≤ u :=
    div_le_div_of_nonneg_left hIndexJ hp₂ (by exact_mod_cast Nat.succ_le_succ hg23)
  have hint : X.HasIndependentFirstIntegrals (G g₂) v := by
    refine preliminary_hypotheses X E Φ r g₂ v J hRealizableTwo2 (GaussianRayAgreement.represents_with_opposite_mono4 X hΦ hgLeTwo) (GaussianRayAgreement.bounded_involutive_derivations_mono X hWitness hgLeTwo) ?_
    intro Φ' hPhiAux hsub
    rcases exists_normalized_translate_dichotomy X E Φ' r g₃ v (-2 * u) J hRealizableThree hPhiAux (GaussianRayAgreement.bounded_independent_derivations_mono X hWitness.1 hgLeThree) with hScaledEq2 | hbasis
    · exfalso
      have hΛ : -(g₃ * J) ≤ -2 * u := by
        have h₁ : u ≤ J := div_le_self hIndexJ (by linarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)])
        have h₂ : (2 : ℝ) ≤ g₃ := by exact_mod_cast le_trans (by omega) (hG.add_two_le_growth g₂)
        nlinarith
      obtain ⟨X', rootElt, r', g₁, v', hr', hg₁, hSquareLt, hStepSpec7, hv', hex⟩ :=
        step X E Φ' r g₃ v (-2 * u) J hAdmissibleMono hPhiAux (GaussianRayAgreement.bounded_involutive_derivations_mono X hWitness hgLeThree) hΛ hScaledEq2
      have h₁ := below X' E rootElt r' g₁ v' J hr' hSquareLt hStepSpec7 hv'
      have h₂ := exceptional_mono3 X E Φ Φ' r g₃ v J hRealizableThree (GaussianRayAgreement.represents_with_opposite_mono4 X hΦ hgLeThree) hPhiAux hsub
        (GaussianRayAgreement.bounded_independent_derivations_mono X hWitness.1 hgLeThree)
      have h₃ : ((g : ℝ) + 1) * (-2 * u) ≤ min (-2 * u) (r * (-2 * u)) := by
        have hr' : (r : ℝ) ≤ g := by exact_mod_cast hLogEq
        exact le_min (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by nlinarith)
      have h₄ : J / ((g₁ : ℝ) + 1) ≤ J / ((g₃ : ℝ) + 1) :=
        div_le_div_of_nonneg_left hIndexJ (by positivity) (by exact_mod_cast Nat.succ_le_succ hg₁)
      nlinarith
    · exact GaussianRayAgreement.bounded_row_transform_mono X hbasis (by linarith)
  have h := space X E Φ r g₃ v J hEventThree (GaussianRayAgreement.represents_with_opposite_mono4 X hΦ hgLeThree) (GaussianRayAgreement.bounded_independent_derivations_mono X hWitness.1 hgLeThree) hint
  have h' : J / ((g₃ : ℝ) + 1) ≤ J / ((g : ℝ) + 1) :=
    div_le_div_of_nonneg_left hIndexJ (by positivity) (by exact_mod_cast Nat.succ_le_succ hgLeThree)
  linarith

end ArithmeticCore.V.Main7
