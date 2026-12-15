/- Reading edition
Combines total degree estimates and monotonicity of a recursive bound to control variable
counts, relation counts, and polynomial degrees by a common eighth power.
-/

module
public import P.Roth.A.ArithmeticPresentationEliminationSpecs

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open MvPolynomial

theorem total_degree_X_le_one2 {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem total_degree_int_cast2 {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem total_degree_row_presentation_le (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (homLinearForm (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact total_degree_X_le_one2 _)

theorem total_degree_signed_maximal_minor_le (j : Fin N) : (homSignedMinor (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (HomVariableIndex N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [total_degree_int_cast2, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => total_degree_X_le_one2 _
    _ = N - 1 := by simp

theorem total_degree_other_block_product_le (f : Fin q) :
    (complementUProduct (d := d) R f : MvPolynomial (HomVariableIndex N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ => (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => total_degree_X_le_one2 _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

theorem total_degree_presentation_polynomial_le (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : HomRelationIndex N q d) :
    (homogeneousRelations R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : HomVariableIndex N q d, (X l : MvPolynomial (HomVariableIndex N q d) R).totalDegree ≤ 1 := total_degree_X_le_one2
  have hSqLe : ∀ l l' : HomVariableIndex N q d, (X l * X l' : MvPolynomial (HomVariableIndex N q d) R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (HomVariableIndex N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (homSignedMinor (q := q) (d := d) R j).totalDegree ≤ N - 1 := total_degree_signed_maximal_minor_le
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (HomVariableIndex.f670928 ρ); have := total_degree_row_presentation_le (d := d) B (matrixIndex ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((hSqLe _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (HomVariableIndex.f670928 ρ) : MvPolynomial (HomVariableIndex N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (HomVariableIndex.f670928 ρ) : MvPolynomial (HomVariableIndex N q d) R)) e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX HomVariableIndex.oneZero
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (HomVariableIndex.u f i) : MvPolynomial (HomVariableIndex N q d) R) ^ G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ => (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX HomVariableIndex.energy
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (HomVariableIndex N q d) R) r
      rw [hC, mul_zero] at hp
      have := total_degree_row_presentation_le (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (HomVariableIndex.u f i) : MvPolynomial (HomVariableIndex N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (HomVariableIndex.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (HomVariableIndex.A f); have := total_degree_other_block_product_le (R := R) (N := N) (d := d) f; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hSqLe _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hSqLe _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((hSqLe _ _).trans (by omega)) ((hSqLe _ _).trans (by omega)))

end

theorem presentation_accumulated_degree_monotone (N q d t u : ℕ) : Monotone (presentationAccumulatedDegree N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [presentationAccumulatedDegree]
  · show presentationAccumulatedDegree N q d t u (j + 1) ≤ presentationAccumulatedDegree N q d t u (j + 1) +
      presentationDegreeGrowthBound N q d t +
      (d - 1) * (4 * (presentationAccumulatedDegree N q d t u (j + 1) + presentationDegreeGrowthBound N q d t) +
          2 + presentationExponentOffset N q d t u)
    omega

theorem exists_card_bound_base (N q d t u : ℕ) : ∃ S : ℕ, presentationParameterBound N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    presentationQuadraticDegree N q t ≤ S ∧ presentationUpperDegree N q t ≤ S ∧
        presentationDegreeWeightFactor N q d t ≤ S ∧ presentationWeightDenominator N q d t ≤ S ∧
        presentationDegreeGapProduct N q t ≤ S ∧
    presentationNextExponent N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem le_pow_eight_of_le_nine_mul_cube {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem presentation_size_bounds : PresentationCardinalityBounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := exists_card_bound_base N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hqNLeCube : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hdMulPairsLeCube : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hqNPredLeCube : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨le_pow_eight_of_le_nine_mul_cube hS ?_, le_pow_eight_of_le_nine_mul_cube hS ?_, le_pow_eight_of_le_nine_mul_cube hS (by omega),
    le_pow_eight_of_le_nine_mul_cube hS (by omega), fun j hj => le_pow_eight_of_le_nine_mul_cube hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [presentationStageExponent]; omega
    · have hj' : presentationAccumulatedDegree N q d t u (j + 1) ≤ presentationAccumulatedDegree N q d t u d :=
        presentation_accumulated_degree_monotone N q d t u (by omega)
      have : presentationStageExponent N q d t u (j + 1) ≤ presentationNextExponent N q d t u (d + 1) := by
        simp only [presentationStageExponent, presentationNextExponent, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x
    refine (total_degree_presentation_polynomial_le B matrixIndex M M₀ shiftCoeff2 j₁ j₂ _ _ _ x).trans
        (le_pow_eight_of_le_nine_mul_cube hS ?_)
    have hqNGLeCube : q * N * presentationDegreeGapProduct N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

end ArithmeticCore.Roth2.Subspace2
