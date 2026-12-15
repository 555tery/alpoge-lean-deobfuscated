/- Reading edition
Bounds total degrees of minor and relation multivariate polynomials, establishes an
eighth-root dominating parameter to prove relation system size bounds, and proves
logarithmic discriminant bounds for number fields.
-/

module
public import P.Roth.S.SpecializedArithmeticRelationSystem
public import P.Roth.U.UniformPolynomialSystemSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open MvPolynomial NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem totalDegree_linearForm_le (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (linearForm5 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact total_degree_X_le_one2 _)

theorem totalDegree_signedMinor_le (j : Fin N) :
    (signedMinor2 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (VariableIndex2 N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [total_degree_int_cast2, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => total_degree_X_le_one2 _
    _ = N - 1 := by simp

theorem totalDegree_prod_X_pow_le {G : ControlIndex N q r₁ → ℕ} {degreeMax : ℕ} (hG : ∀ g, G g ≤ degreeMax)
    (s : Finset (ControlIndex N q r₁)) :
    (∏ g ∈ s, (X (VariableIndex2.u g) : MvPolynomial (VariableIndex2 N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (ControlIndex N q r₁) * degreeMax := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (total_degree_X_le_one2 _)).trans (by rw [mul_one]))
    _ ≤ ∑ g : ControlIndex N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : ControlIndex N q r₁, degreeMax := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (ControlIndex N q r₁) * degreeMax := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem totalDegree_relationFamily_le (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : ControlIndex N q r₁ → ℕ) (shift11 degreeMax : ℕ) (hG : ∀ g, G g ≤ degreeMax)
    (x : RelationIndex2 N q d r₁) :
    (relationFamily2 R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ e G shift11 x).totalDegree ≤
      Fintype.card (ControlIndex N q r₁) * degreeMax + e + r₁ + N + 3 := by
  have hX : ∀ l : VariableIndex2 N q d r₁, (X l : MvPolynomial (VariableIndex2 N q d r₁) R).totalDegree ≤ 1 :=
    total_degree_X_le_one2
  have hSqLe : ∀ l l' : VariableIndex2 N q d r₁, (X l * X l' : MvPolynomial (VariableIndex2 N q d r₁) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (VariableIndex2 N q d r₁) R).totalDegree = 0 := fun a => totalDegree_C a
  have hConstPowDegreeZero : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (VariableIndex2 N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (signedMinor2 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    totalDegree_signedMinor_le
  have hP := totalDegree_prod_X_pow_le (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (VariableIndex2.f670928 ρ); have := totalDegree_linearForm_le (d := d) (r₁ := r₁) B (matrixIndex ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((hSqLe _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (VariableIndex2.f670928 ρ) : MvPolynomial (VariableIndex2 N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (VariableIndex2.f670928 ρ) : MvPolynomial (VariableIndex2 N q d r₁) R)) e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX VariableIndex2.oneZero
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX VariableIndex2.energy
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hConstPowDegreeZero (M : R) r₁
      have := totalDegree_linearForm_le (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (VariableIndex2.u g) : MvPolynomial (VariableIndex2 N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (VariableIndex2.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hConstPowDegreeZero]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (VariableIndex2.A g)
      have hw : (complementControlMonomial (d := d) R G g).totalDegree ≤ Fintype.card (ControlIndex N q r₁) * degreeMax := hP _
      omega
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

theorem controlExponent_le_maxExponent2 (N q t : ℕ) (g : ControlIndex N q (rankBound2 N t)) :
    controlExponent N q t g ≤ maxExponent2 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * rankBound2 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, rankBound2 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * rankBound2 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold controlExponent maxExponent2
  calc exponentScale N q t * (∑ i, (g.2 i : ℕ) - 1) - logOffset2 N q ≤ exponentScale N q t * (∑ i, (g.2 i : ℕ) - 1) := Nat.sub_le _ _
    _ ≤ exponentScale N q t * (N * rankBound2 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = exponentScale N q t * N * rankBound2 N t := by rw [mul_assoc]

theorem degreeSeq_monotone (N q d t u : ℕ) : Monotone (degreeSeq N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [degreeSeq]
  · show degreeSeq N q d t u (j + 1) ≤ degreeSeq N q d t u (j + 1) + importedOrder N q d t +
      (d - 1) * (4 * (degreeSeq N q d t u (j + 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u)
    omega

theorem exists_totalSize_eq_pow_eight (N q d t u : ℕ) : ∃ S : ℕ, totalSize N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    wittLength N q t ≤ S ∧ rankBound2 N t ≤ S ∧ relationDegree N q d t ≤ S ∧ approxDenominator N q d t ≤ S ∧ maxExponent2 N q t ≤ S ∧
    controlCount N q t ≤ S ∧ slotDegreeBound N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem relation_system_size_bounds2 : MultiIndexPresentationBounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := exists_totalSize_eq_pow_eight N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hdMulPairsLeCube : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hProdLeCube : controlCount N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by rw [pow_three])
  have hcard : Fintype.card (ControlIndex N q (rankBound2 N t)) = controlCount N q t := by
    simp [ControlIndex, controlCount]
  have hL : Fintype.card (VariableIndex2 N q d (rankBound2 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      controlCount N q t + controlCount N q t * (N * (N - 1)) + controlCount N q t + 8 := by
    simp only [VariableIndex2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (RelationIndex2 N q d (rankBound2 N t)) = d * (N * (N - 1)) + d + 2 +
      controlCount N q t * (N * (N - 1)) + 4 := by
    simp only [RelationIndex2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨le_pow_eight_of_le_nine_mul_cube hS ?_, le_pow_eight_of_le_nine_mul_cube hS ?_, le_pow_eight_of_le_nine_mul_cube hS (by omega),
    le_pow_eight_of_le_nine_mul_cube hS (by omega), fun j hj => le_pow_eight_of_le_nine_mul_cube hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [shiftedSlotDegree]; omega
    · have hj' : degreeSeq N q d t u (j + 1) ≤ degreeSeq N q d t u d := degreeSeq_monotone N q d t u (by omega)
      have : shiftedSlotDegree N q d t u (j + 1) ≤ slotDegreeBound N q d t u (d + 1) := by
        simp only [shiftedSlotDegree, slotDegreeBound, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x
    refine (totalDegree_relationFamily_le B matrixIndex M M₀ shiftCoeff2 j₁ j₂ _ _ _ _ (controlExponent_le_maxExponent2 N q t) x).trans
      (le_pow_eight_of_le_nine_mul_cube hS ?_)
    have hKappaMulGLeCube : controlCount N q t * maxExponent2 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem discriminant_height_bounds : MatrixDiscriminantHeightLowerBound := by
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

end ArithmeticCore.Roth2.Subspace2
