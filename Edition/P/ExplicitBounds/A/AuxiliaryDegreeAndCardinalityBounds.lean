/- Reading edition
Bounds total degrees of minor and relation polynomials, shows a recursive constant is
monotone and an eighth power dominates all constants, and bounds variable counts, degrees
and discriminant logarithms.
-/

import P.ExplicitBounds.A.ArithmeticRelationAndNullSpaceData
import P.ExplicitBounds.P.PolynomialRelationSystemDegreeBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem row_combination_poly_eq (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (matrixRowLinearForm2 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact totalDegree_X_le _)

theorem totalDegree_minor_poly_le (j : Fin N) :
    (signedMaximalMinor3 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (MultiIndexPresentationVariable N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_intCast, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le _
    _ = N - 1 := by simp

theorem totalDegree_prod_unit_pow_le {G : MatrixMultiIndex N q r₁ → ℕ} {degreeMax : ℕ} (hG : ∀ g, G g ≤ degreeMax)
    (s : Finset (MatrixMultiIndex N q r₁)) :
    (∏ g ∈ s, (X (MultiIndexPresentationVariable.u g) : MvPolynomial (MultiIndexPresentationVariable N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (MatrixMultiIndex N q r₁) * degreeMax := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (totalDegree_X_le _)).trans (by
            rw [mul_one]))
    _ ≤ ∑ g : MatrixMultiIndex N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : MatrixMultiIndex N q r₁, degreeMax := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (MatrixMultiIndex N q r₁) * degreeMax := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem totalDegree_relation_poly_le (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : MatrixMultiIndex N q r₁ → ℕ) (shift11 degreeMax : ℕ) (hG : ∀ g, G g ≤ degreeMax)
    (x : MultiIndexRelationIndex N q d r₁) :
    (multiIndexRelations R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ e G shift11 x).totalDegree ≤
      Fintype.card (MatrixMultiIndex N q r₁) * degreeMax + e + r₁ + N + 3 := by
  have hX : ∀ l : MultiIndexPresentationVariable N q d r₁, (X l : MvPolynomial (MultiIndexPresentationVariable
      N q d r₁) R).totalDegree ≤ 1 :=
    totalDegree_X_le
  have hVarMulDegree : ∀ l l' : MultiIndexPresentationVariable N q d r₁, (X l * X l' :
      MvPolynomial (MultiIndexPresentationVariable N q d r₁)
      R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (MultiIndexPresentationVariable N q d r₁) R).totalDegree = 0 := fun a =>
      totalDegree_C a
  have hConstPowDegreeZero : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (MultiIndexPresentationVariable N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (signedMaximalMinor3 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    totalDegree_minor_poly_le
  have hP := totalDegree_prod_unit_pow_le (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (MultiIndexPresentationVariable.f670928 ρ); have := row_combination_poly_eq (d := d) (r₁ :=
        r₁) B (matrixIndex ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((hVarMulDegree _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (MultiIndexPresentationVariable.f670928 ρ) :
          MvPolynomial (MultiIndexPresentationVariable N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (MultiIndexPresentationVariable.f670928 ρ) :
          MvPolynomial (MultiIndexPresentationVariable N q d r₁) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX MultiIndexPresentationVariable.firstSingleton
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX MultiIndexPresentationVariable.energy
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hConstPowDegreeZero (M : R) r₁
      have := row_combination_poly_eq (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (MultiIndexPresentationVariable.u g) :
          MvPolynomial (MultiIndexPresentationVariable N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (MultiIndexPresentationVariable.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hConstPowDegreeZero]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (MultiIndexPresentationVariable.A g)
      have hw : (productExceptIndex (d := d) R G g).totalDegree ≤ Fintype.card (MatrixMultiIndex N q r₁) * degreeMax := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hVarMulDegree _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hVarMulDegree _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((hVarMulDegree _ _).trans (by omega)) ((hVarMulDegree _ _).trans (by
          omega)))

end

theorem importedKappa15_le (N q t : ℕ) (g : MatrixMultiIndex N q (importedKappa5 N t)) :
    multiIndexProductExponent N q t g ≤ importedKappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * importedKappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, importedKappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * importedKappa5 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold multiIndexProductExponent importedKappa15
  calc importedKappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) - importedKappa8 N q ≤ importedKappa9 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ importedKappa9 N q t * (N * importedKappa5 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = importedKappa9 N q t * N * importedKappa5 N t := by rw [mul_assoc]

theorem kappa18_monotone (N q d t u : ℕ) : Monotone (importedKappa18 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [importedKappa18]
  · show importedKappa18 N q d t u (j + 1) ≤ importedKappa18 N q d t u (j + 1) + importedKappa16 N q d t +
      (d - 1) * (4 * (importedKappa18 N q d t u (j + 1) + importedKappa16 N q d t) + 2 + importedKappa17 N q d t u)
    omega

theorem exists_eighth_root_dominating (N q d t u : ℕ) : ∃ S : ℕ, importedKappa22 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤
    S ∧
    importedKappa10 N q t ≤ S ∧ importedKappa5 N t ≤ S ∧ importedKappa12 N q d t ≤ S ∧ importedKappa13 N q d t ≤ S ∧
        importedKappa15 N q t ≤ S ∧
    importedKappa20 N q t ≤ S ∧ importedKappa19 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega,
    by omega⟩

theorem card_and_degree_le_kappa : RelationSystemSizeBounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := exists_eighth_root_dominating N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hdMulPairsLeCube : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hKappaMulPairsLeCube : importedKappa20 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by
      rw [pow_three])
  have hcard : Fintype.card (MatrixMultiIndex N q (importedKappa5 N t)) = importedKappa20 N q t := by
    simp [MatrixMultiIndex, importedKappa20]
  have hL : Fintype.card (MultiIndexPresentationVariable N q d (importedKappa5 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      importedKappa20 N q t + importedKappa20 N q t * (N * (N - 1)) + importedKappa20 N q t + 8 := by
    simp only [MultiIndexPresentationVariable, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (MultiIndexRelationIndex N q d (importedKappa5 N t)) = d * (N * (N - 1)) + d + 2 +
      importedKappa20 N q t * (N * (N - 1)) + 4 := by
    simp only [MultiIndexRelationIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨le_eighth_power_of_le_nine_cubes hS ?_, le_eighth_power_of_le_nine_cubes hS ?_, le_eighth_power_of_le_nine_cubes hS (by omega),
    le_eighth_power_of_le_nine_cubes hS (by omega), fun j hj => le_eighth_power_of_le_nine_cubes hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [multiIndexExponentSequence]; omega
    · have hj' : importedKappa18 N q d t u (j + 1) ≤ importedKappa18 N q d t u d := kappa18_monotone N q d t u (by omega)
      have : multiIndexExponentSequence N q d t u (j + 1) ≤ importedKappa19 N q d t u (d + 1) := by
        simp only [multiIndexExponentSequence, importedKappa19, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x
    refine (totalDegree_relation_poly_le B matrixIndex M M₀ shiftCoeff2 j₁ j₂ _ _ _ _ (importedKappa15_le N q t) x).trans
      (le_eighth_power_of_le_nine_cubes hS ?_)
    have hKappaMulGLeCube : importedKappa20 N q t * importedKappa15 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem log_discr_bounds : DiscriminantHeightBounds := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold matrixDiscriminantHeight
  linarith

end ArithBounds.SubspaceTheorem2
