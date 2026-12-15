/- Reading edition
Deduces a controlled lattice pair for a single bounded datum by specializing a family
statement over one index, after showing iterated jump bounds combine and singleton tuples
lie in the controlled ring.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.W.WeightedSetupAndLatticeReduction
public import P.Arithmetic.W.WeightedBasisSetupGrowthBounds
public import P.Arithmetic.I.IteratedCriticalResultantBounds
import P.Arithmetic.F.FourCanonicalPlaneEquationSize

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem le_jump_six_of_le_jump_two {G : ℕ → ℕ} (hG : Good G) {b x : ℕ} (hx : x ≤ jump2^[2] G (G^[35] b)) :
    x ≤ jump2^[6] G b := by
  have h₁ : G^[35] b ≤ (jump2^[2] G)^[1] b :=
    hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates (n := 35) (by norm_num) le_rfl) (by norm_num)
  have h₂ : x ≤ (jump2^[2] G)^[2] b := hG.le_succ_iterate_of_le_jump_level (k := 2) le_rfl (hx.trans ((hG.jump_iterate_step_bounded 2).1 h₁))
  exact hG.le_jump_iterate_of_le_count (hG.le_next_jump_of_billion_iterates (n := 2) (by norm_num) h₂) (by norm_num)

private theorem mem_height_controlled_ring_unit {F : Type} [Field F] [NumberField F] (J : ℝ) (x : Unit → F) :
    x ∈ heightControlledRing (fun _ : Unit => F) (fun _ => J) :=
  heightControlledRing.mem_subsystem_iff.2 ⟨|ht (x ())|, fun ⟨⟩ =>
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))⟩

theorem Datum3.lattice_pair_of_family_statement {G : ℕ → ℕ} (hG : Good G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b)
    (hd : d ≤ b) {X : Datum3 g d} {J B : ℝ} {e : Fin (gridDimension g d) → X.K} (hX : X.hasNoSmallResidueChars (gridCoefficientBound g))
    (hIndexJ : X.size ≤ J) (he : X.IsIntegralSpanningBasis J e)
    (h : ∀ s : WeightedBasisSetup, s.Admissible5 → s.PolynomialSizeBound (jump2^[6] G b) → ∀ V : BoundedDatumFamily s d Unit,
      V.PolynomialSizeBound (jump2^[6] G b) → V.J () = J → (V.X ()).size = X.size → (V.X ()).hasControlledLatticePair B) :
    X.hasControlledLatticePair B := by
  classical
  have hcov : ∃ (la la' : ExtendedGridPoint g d) (E₀ E₁ : X.F[X][Y]), X.IsFourCanonicalChart e la E₀ ∧ X.IsFourCanonicalChart e la' E₁ ∧
      X.IsChartPairCover e la la' E₀ E₁ ∧
      ∀ P : Place2 X.closure2 X.L, P.ord2 (algebraMap X.K X.L (evalLinearTriple e la 0)) + X.fourCanonicalDivisor P ≤ 1 :=
    Datum3.exists_covering_chart_pair hg le_rfl he.span_eq
  obtain ⟨la, la', E₀, E₁, hEZero, hWithin, hC, hS⟩ := hcov
  let γ : Fin 2 ⊕ ExtendedGridPoint g d → ExtendedGridPoint g d := Sum.elim ![la, la']
    fun ga => if ∃ E, X.IsFourCanonicalChart e ga E then ga else la
  have hγ : ∀ c, ∃ E, X.IsFourCanonicalChart e (γ c) E := by
    intro c
    rcases c with k | ga
    · fin_cases k
      · exact ⟨_, hEZero⟩
      · exact ⟨_, hWithin⟩
    · by_cases hga : ∃ E, X.IsFourCanonicalChart e ga E
      · simp [γ, hga]
      · simpa [γ, hga] using (⟨_, hEZero⟩ : ∃ E, X.IsFourCanonicalChart e la E)
  let extensionCandidates : Fin (2 * (8 * g - 8) ^ 2 + 2) → X.F :=
    Fin.append (iteratedCriticalValues (2 * (8 * g - 8) ^ 2)
      (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) E₀))) ![0, 1]
  obtain ⟨r, first, hAbsBound⟩ := exists_equality_pattern_representatives fun i j => extensionCandidates i = extensionCandidates j
  obtain ⟨hinj, imported_bound_spec⟩ := hAbsBound X.F extensionCandidates fun _ _ => Iff.rfl
  have hR5 : 2 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := imported_bound_spec (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := imported_bound_spec (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun hKLe => by
      rw [hKLe, hk₁] at hk₀
      simp [extensionCandidates] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  have hrN : r ≤ 2 * (8 * g - 8) ^ 2 + 2 := by
    simpa using Fintype.card_le_of_injective first hinj.of_comp
  have hg₀ : g ≤ G^[0] b := hgb
  have hd₀ : d ≤ G^[0] b := hd
  have hn : 8 * g - 8 ≤ G^[3] b := eight_genus_sub_eight_le_iterate hG hg₀
  have hsq : 2 * (8 * g - 8) ^ 2 ≤ G^[5] b :=
    hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (x := 2) (i := 2) (by norm_num))
      (hG.twice_pow_le hn (hG.le_iterate_add_two_of_le_thousand2 (x := 2) (i := 1) (by norm_num)))
  have hN : 2 * (8 * g - 8) ^ 2 + 2 ≤ G^[6] b := hG.val_add_le hsq (hG.le_iterate_add_two_of_le_thousand2 (x := 2) (i := 3) (by norm_num))
  have hΓ : Nat.card (Fin 2 ⊕ ExtendedGridPoint g d) ≤ G^[9] b :=
    hG.natCard_sum_le_iterate (hG.natCard_fin_le_iterate (hG.le_iterate_add_two_of_le_thousand2 (x := 2) (i := 6) (by norm_num))) (card_extended_grid_point_le_iterate hG hg₀ hd₀)
  obtain ⟨coefficientSpace, _, wt, weight_pos3, sec, sectionWeight, inf, infWeight, β, basis, basisWeight, hComparison35, hBeta2, hVanish, hsize⟩ :=
    exists_bounded_weighted_basis_setup hG (i := 9) hg (Fin 2 ⊕ ExtendedGridPoint g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial
      (Nat.factorial_pos _) (hG.up hg₀ (by omega)) hΓ (hG.up (hrN.trans hN) (by omega))
      (hG.up (hG.factorial_le_growth hsq) (by omega))
  let s : WeightedBasisSetup := ⟨⟨g, hg, Fin 2 ⊕ ExtendedGridPoint g d, Sum.inl, coefficientSpace, wt, weight_pos3, sec, sectionWeight, inf, infWeight⟩, β, basis,
    basisWeight⟩
  have hsize' : s.PolynomialSizeBound (jump2^[6] G b) :=
    hsize.mono (hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates (n := 39) (by norm_num) le_rfl) (by norm_num))
  obtain ⟨C, hCompatA, hCSpec⟩ : ∃ C : ChartFrameData (s := s) γ X e,
      C.π = iteratedCriticalPolynomial (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) E₀)) ∧
        C.a = fun k => extensionCandidates (first (Fin.cast hComparison35 k)) := by
    refine Datum3.exists_chart_frame_of_critical_values (s := s) γ hγ hEZero hWithin hC hS hBeta2 (hComparison35 ▸ hR5)
      (hinj.comp (Fin.cast_injective hComparison35)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := imported_bound_spec (Fin.castAdd 2 i)
      refine ⟨Fin.cast hComparison35.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := Datum3.exists_reduced_four_canonical_pair hg hX he hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  have hSizeBound29 : (scaledHeightSize X.F J).importedPlaneHeightTheorem.size E₀ ≤ G^[5 + 30] b :=
    Datum3.IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq hG hg (hG.up hg₀ (by omega)) (hG.up hd₀ (by omega)) (eight_mul_degree_fourth_le_iterate hG hg₀)
      he.toIsHeightBoundedBasis hEZero
  obtain ⟨hπ, hVal2⟩ := iterated_critical_resultant_size_le (F := X.F) (J := J) hG (hG.up hn (by omega))
    (hG.up hsq (by omega)) hSizeBound29
  let V : BoundedDatumFamily s d Unit :=
    { exists_bounded_coeffs_det_ne_zero := γ
      X := fun _ => X
      J := fun _ => J
      e := fun _ => e
      C := fun _ => C
      size_le := fun _ => hIndexJ
      admissible := fun _ => he
      coeffInt := fun _ => mem_height_controlled_ring_unit J _
      value_mem_filtration := fun _ => mem_height_controlled_ring_unit J _ }
  have hV : V.PolynomialSizeBound (jump2^[6] G b) := by
    refine ⟨fun _ => ?_, fun _ k => ?_⟩
    · show (scaledHeightSize X.F J).doubleCoverPoly.size C.π ≤ _
      rw [hCompatA]
      exact le_jump_six_of_le_jump_two hG hπ
    · show (scaledHeightSize X.F J).size (C.a k) ≤ _
      rw [hCSpec]
      show (scaledHeightSize X.F J).size (extensionCandidates (first (Fin.cast hComparison35 k))) ≤ _
      generalize first (Fin.cast hComparison35 k) = j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [extensionCandidates, Fin.append_left]
        exact le_jump_six_of_le_jump_two hG (hVal2 i)
      · have h0 : (scaledHeightSize X.F J).size (extensionCandidates (Fin.natAdd _ i)) ≤ G^[0] b := by
          fin_cases i
          · simp [extensionCandidates]
          · simp [extensionCandidates]
        exact hG.le_iterated_jump_of_le 6 h0
  exact h s hVanish hsize' V hV rfl rfl

end ArithmeticCore.FrobeniusProjectiveFiltration
