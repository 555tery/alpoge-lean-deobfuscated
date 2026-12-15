/- Reading edition
Combines monomial counts and individual coefficient height estimates to bound total
coefficient height and absorb its contribution into a larger arithmetic inequality.
-/

module
public import P.Consequences.H.HeightBoundTransferStatements
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation
public import P.Consequences.L.LiftIterateAndBoundaryCount
public import P.Consequences.D.DifferenceEquationsUnderFieldMaps
public import P.Consequences.H.HomogeneousCoefficientVectorBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

namespace CoefficientHeightReduction

theorem bounded_mono18 {g g' : ℕ} {τ : Type} {q : MvPolynomial τ ℤ} (h : ArithmeticCore.V.Vojta.Bounded2 g q) (hg : g ≤ g') :
    ArithmeticCore.V.Vojta.Bounded2 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem system_of_size_mono {g g' : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} (h : DataOfSize2 g θ ρ ω) (hg : g ≤ g') :
    DataOfSize2 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, hBounded32, hRelBound4⟩, h3, h4, h5, h6, h7, hAuxBound⟩ := h
  refine ⟨h1, ⟨μ, hμ, bounded_mono18 hBounded32 hg, hRelBound4⟩, h3.trans hg, h4.trans hg, h5.trans hg, h6.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i
    exact ⟨q, bounded_mono18 hq hg, e⟩
  · obtain ⟨q, hq, e⟩ := hAuxBound a b l
    exact ⟨q, bounded_mono18 hq hg, e⟩

theorem le_height_scale (g : ℕ) : g ≤ eliminationGrowthBound g := by
  unfold eliminationGrowthBound
  calc g ≤ g + 2 := by omega
    _ = (g + 2) ^ 1 := (pow_one _).symm
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem monomial_count_le_height_scale {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ eliminationGrowthBound g := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  unfold eliminationGrowthBound
  calc (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ 2 * ((g + 2) ^ 2) ^ g :=
        Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (g + 2) ^ (2 * g + 2) := by generalize g + 2 = x; ring
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem height_factors_le_scale_powers {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g) ≤ eliminationGrowthBound g ^ 4 ∧
      (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
        ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2) ≤ eliminationGrowthBound g ^ 5 := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : g ^ 2 + g ≤ (g + 2) ^ 2 := by nlinarith
  have h3 : g + 1 ≤ g + 2 := by omega
  have hN : (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hb : 1 ≤ g + 2 := by omega
  unfold eliminationGrowthBound
  constructor
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 3 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 3)) h2
      _ = (g + 2) ^ (6 * g + 4) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ ((4 * g + 16) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (4 * g + 16)) ^ 4 := pow_mul _ _ _
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
          ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 2 *
          ((g + 2) ^ (2 * g) * ((g + 2) ^ 2 * (g + 2)) + ((g + 2) ^ (2 * g)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 2))
            (Nat.add_le_add (Nat.mul_le_mul hN (Nat.mul_le_mul h2 h3)) (Nat.pow_le_pow_left hN 2))
      _ = (g + 2) ^ (6 * g + 5) + (g + 2) ^ (8 * g + 2) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ (20 * g + 79) + (g + 2) ^ (20 * g + 79) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (g + 2) ^ (20 * g + 79) * (g + 2) := by
          have := Nat.mul_le_mul_left ((g + 2) ^ (20 * g + 79)) (show 2 ≤ g + 2 by omega)
          omega
      _ = (g + 2) ^ (20 * g + 80) := (pow_succ _ _).symm
      _ = ((g + 2) ^ (4 * g + 16)) ^ 5 := by rw [← pow_mul]; congr 1; ring

variable {F : Type} [Field F] {r d : ℕ}

theorem sum_coeff_logHeight_le [NumberField F] {g : ℕ} (hr : r + 1 ≤ g) {s : Fin (g ^ 2 + 1) → ℕ}
    (w : ∀ d : Fin (g ^ 2 + 1), Fin (s d) → DegreeExponent r d → F)
    (hs : ∀ d, s d ≤ Fintype.card (DegreeExponent r d)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ d i e, logHeight₁ (w d i e) ≤
      s d * ((g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * finrank ℚ F) + (s d) ^ 2 * finrank ℚ F) :
    ∑ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), ∑ α ∈ (homogeneousOfCoeffs (w p.1 p.2)).support,
        logHeight₁ ((homogeneousOfCoeffs (w p.1 p.2)).coeff α) ≤
      (eliminationGrowthBound g : ℝ) ^ 4 * t + (eliminationGrowthBound g : ℝ) ^ 5 * finrank ℚ F := by
  classical
  obtain ⟨hK1, hK2⟩ := height_factors_le_scale_powers hr
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (DegreeExponent r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_degree_exponent_le r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hCardBound7 : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  obtain ⟨N, hNSpec⟩ : ∃ N : ℕ, N = (g ^ 2 + 1) ^ (r + 1) := ⟨_, rfl⟩
  rw [← hNSpec] at hN hCardBound7 hK1 hK2
  obtain ⟨hSplitBound, hDegDef⟩ : ∃ hSplitBound : ℝ, hSplitBound = (finrank ℚ F : ℝ) := ⟨_, rfl⟩
  rw [← hDegDef] at hw ⊢
  have hDetNe6 : 0 ≤ hSplitBound := by
    rw [hDegDef]
    exact Nat.cast_nonneg _
  obtain ⟨Y, hYDef⟩ : ∃ Y : ℝ, Y = (g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * hSplitBound := ⟨_, rfl⟩
  rw [← hYDef] at hw
  have hY : 0 ≤ Y := by
    rw [hYDef]
    have hg : (0 : ℝ) ≤ g ^ 2 + g := add_nonneg (pow_nonneg (Nat.cast_nonneg g) 2) (Nat.cast_nonneg g)
    exact add_nonneg (mul_nonneg hg ht)
      (mul_nonneg (mul_nonneg hg (add_nonneg (Nat.cast_nonneg g) zero_le_one)) hDetNe6)
  have hper : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)),
      ∑ α ∈ (homogeneousOfCoeffs (w p.1 p.2)).support, logHeight₁ ((homogeneousOfCoeffs (w p.1 p.2)).coeff α) ≤
        N * (N * Y + N ^ 2 * hSplitBound) := by
    rintro ⟨d, i⟩
    have hsN : (s d : ℝ) ≤ N := by exact_mod_cast (hs d).trans (hN d)
    have hLeading : (Fintype.card (DegreeExponent r d) : ℝ) ≤ N := by exact_mod_cast hN d
    have hX : (s d : ℝ) * Y + (s d : ℝ) ^ 2 * hSplitBound ≤ N * Y + N ^ 2 * hSplitBound :=
      add_le_add (mul_le_mul_of_nonneg_right hsN hY)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsN 2) hDetNe6)
    calc ∑ α ∈ (homogeneousOfCoeffs (w d i)).support, logHeight₁ ((homogeneousOfCoeffs (w d i)).coeff α)
        ≤ ∑ e, logHeight₁ (w d i e) := coeff_height_of_coeffs_le _
      _ ≤ ∑ _e : DegreeExponent r d, ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * hSplitBound) :=
          Finset.sum_le_sum fun e _ => hw d i e
      _ = (Fintype.card (DegreeExponent r d) : ℝ) * ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * hSplitBound) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * Y + N ^ 2 * hSplitBound) := mul_le_mul hLeading hX
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) hDetNe6)) (Nat.cast_nonneg _)
  have hcR : (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) ≤ (g ^ 2 + 1) * N := by
    exact_mod_cast hCardBound7
  calc _ ≤ ∑ _p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (N : ℝ) * (N * Y + N ^ 2 * hSplitBound) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) * (N * (N * Y + N ^ 2 * hSplitBound)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((g ^ 2 + 1) * N : ℝ) * (N * (N * Y + N ^ 2 * hSplitBound)) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) hDetNe6)))
    _ = ((g ^ 2 + 1) * N ^ 3 * (g ^ 2 + g) : ℝ) * t +
          ((g ^ 2 + 1) * N ^ 2 * (N * ((g ^ 2 + g) * (g + 1)) + N ^ 2) : ℝ) * hSplitBound := by
        rw [hYDef]
        ring
    _ ≤ (eliminationGrowthBound g : ℝ) ^ 4 * t + (eliminationGrowthBound g : ℝ) ^ 5 * hSplitBound :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) ht)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2) hDetNe6)

theorem absorb_coeff_height_bound {a c S t δ hSplitBound q hBox4 Control : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hDetNe6 : 0 ≤ hSplitBound) (hq : 1 ≤ q)
    (hδ : 1 ≤ δ)
    (hS : S ≤ q ^ 4 * t + q ^ 5 * hSplitBound) (h : hBox4 ≤ a * (c + S) + Control * δ) :
    hBox4 ≤ a * q ^ 4 * (c + t) + (Control + a * q ^ 5 * hSplitBound) * δ := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have e1 : c ≤ q ^ 4 * c := le_mul_of_one_le_left hc hq4
  have e2 : q ^ 5 * hSplitBound ≤ q ^ 5 * hSplitBound * δ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) 5) hDetNe6) hδ
  have key : c + S ≤ q ^ 4 * (c + t) + q ^ 5 * hSplitBound * δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key ha]

end CoefficientHeightReduction

open CoefficientHeightReduction importedLogForms in
theorem coefficient_height_reduction_holds : CoefficientHeightReduction := by
  intro A B hMain17 g k _ _ θ r ι ι' _ _ ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 hD hDistEq σ hSigmaHalf hσ F F' E _ _ _ _ _ _ _ _ _ _ _ _ _
    z y P Q hP hQ hPQ
  classical
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ.ne_zero_of_ne_zero (funext fun l => by simp [h l])
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (r + 1) → F', y' = (y b)⁻¹ • y := ⟨_, rfl⟩
  have hyOne : y' b = 1 := by simp [hy', hb]
  have hQ' : Q.Has2 fun l => algebraMap F' E (y' l) := by
    have := hQ.smul (u := algebraMap F' E (y b)⁻¹) ((map_ne_zero _).2 (inv_ne_zero hb))
    convert this using 1
    funext l
    simp [hy', Pi.smul_apply]
  have hhy : logHeight y' = logHeight y := by rw [hy']; exact logHeight_smul_eq_logHeight y (inv_ne_zero hb)
  have hy0 : 0 ≤ logHeight y := logHeight_nonneg y
  obtain ⟨μ, hμ, hBounded32, hRelBound4⟩ := hD.2.1
  have hr : r + 1 ≤ g := hD.2.2.2.1
  choose s w hs hZeroTerm hHeight using fun d : Fin (g ^ 2 + 1) =>
    exists_relations_with_coeff_height_bound hμ hBounded32 hRelBound4 hσ hDistEq F F' E y' b hyOne (d : ℕ)
  have hFamily18 : Homogeneous2 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => homogeneousOfCoeffs (w p.1 p.2) :=
    fun p => ⟨_, is_homogeneous_of_coeffs _⟩
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (DegreeExponent r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_degree_exponent_le r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hcard : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ eliminationGrowthBound g := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (monomial_count_le_height_scale hr)
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  have hdeg : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (homogeneousOfCoeffs (w p.1 p.2)).totalDegree ≤ eliminationGrowthBound g :=
    fun p => (is_homogeneous_of_coeffs _).totalDegree_le.trans (by
      have := p.1.2
      have h2 : g ^ 2 ≤ eliminationGrowthBound g := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)))).trans (monomial_count_le_height_scale hr))
      omega)
  have supportFiberLimit : Infinite E := by
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    exact Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have hOn : P.On2 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => homogeneousOfCoeffs (w p.1 p.2) := by
    rw [RationalPoint2.Has2.isOn_iff_of_chart_coordinates hFamily18 hP]
    rintro ⟨d, i⟩
    rw [aeval_homogeneous_of_coeffs]
    refine (hZeroTerm d _).2 (fun f i' j => ?_) i
    obtain ⟨Q', hQMem11, hPQ'⟩ := exists_sub_on_of_map_fixing_left hρ G hSigmaHalf ((f.liftNormal E).restrictScalars k) hP
      (fun l => by simp) hQ' hPQ
    have h := aeval_homogeneous_component_eq_zero_of_sub_on hρ G hSigmaHalf hP hQMem11 hPQ' i' j d
    have hf : (fun l => ((f.liftNormal E).restrictScalars k) (algebraMap F' E (y' l))) = fun l => f (y' l) := by
      funext l
      simp [AlgHom.liftNormal_commutes]
    rwa [hf] at h
  rcases hMain17 (eliminationGrowthBound g) k θ r ι _ ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 (system_of_size_mono hD (le_height_scale g)) F E _ hFamily18 hcard
    hdeg z P hP hOn with ⟨H, hH, hOn5⟩ | hbound
  ·
    refine Or.inl ⟨H, hH, fun c hc => ?_⟩
    have hon := hOn5 c hc
    rw [show P - Q + c = P + c - Q by abel]
    have hx := RationalPoint2.has_rep (P + c)
    rw [RationalPoint2.Has2.isOn_iff_of_chart_coordinates hFamily18 hx] at hon
    refine sub_on_of_aeval_substitution_zero hρ G hSigmaHalf hx hQ' fun i j => ?_
    have hcomp : ∀ d ≤ g ^ 2, aeval (P + c).1.rep
        (homogeneousComponent d (translatePoly (σ i) (G.law j) fun l => algebraMap F' E (y' l))) = 0 := by
      intro d hd
      have := (hZeroTerm ⟨d, by omega⟩ (P + c).1.rep).1 (fun i' => by
        rw [← aeval_homogeneous_of_coeffs]; exact hon ⟨⟨d, by omega⟩, i'⟩) (IsScalarTower.toAlgHom F F' E) i j
      simpa using this
    rw [← sum_homogeneousComponent (translatePoly (σ i) (G.law j) fun l => algebraMap F' E (y' l)), map_sum]
    refine Finset.sum_eq_zero fun d hd => hcomp d ?_
    have := totalDegree_translatePoly_le_sq (hσ i) (hDistEq j) (fun l => algebraMap F' E (y' l))
    simp only [Finset.mem_range] at hd
    omega
  ·
    right
    have hsum := sum_coeff_logHeight_le hr w hs (t := logHeight y / finrank F F')
      (div_nonneg hy0 (Nat.cast_nonneg _)) fun d i e => by
        have := hHeight d i e
        rw [hhy, mul_div_assoc] at this
        exact this
    have hδ : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have hqLower : (1 : ℝ) ≤ eliminationGrowthBound g := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold eliminationGrowthBound; positivity)
    have := absorb_coeff_height_bound (Nat.cast_nonneg _) (ω.boundaryCount_nonneg z) (Nat.cast_nonneg _) hqLower hδ hsum hbound
    beta_reduce
    push_cast
    exact this

end ArithmeticResults.LogCotangent2
