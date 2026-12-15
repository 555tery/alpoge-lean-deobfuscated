/- Reading edition
Lifts coefficient vectors in one fewer variable to polynomials, linearizes matrix
multiplication through coefficient matrices with degree bounds, and derives the syzygy
degree bound inductively from a diagonal reduction.
-/

module
public import P.AdditionalResults.P.PolynomialMatrixCoefficientEncoding
public import P.Arithmetic.D.DivisionReductionForDiagonalizedSystems

@[expose] public section

noncomputable section

namespace ArithmeticCore.Specialization12

open MvPolynomial Matrix Polynomial Fintype

variable {k : Type} [Field k] {n : ℕ} {ι : Type}

def ofFirstVariableCoeffVector (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) : ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => (finSuccEquiv k n).symm (ofCoeffVector2 D z i)

theorem fin_succ_lift_level (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) (i : ι) :
    finSuccEquiv k n (ofFirstVariableCoeffVector D z i) = ofCoeffVector2 D z i := by
  simp [ofFirstVariableCoeffVector]

theorem lift_level_zero (D : ℕ) : ofFirstVariableCoeffVector D (0 : ι × Fin D → MvPolynomial (Fin n) k) = 0 := by
  funext i
  simp [ofFirstVariableCoeffVector, ofCoeffVector_zero]

theorem lift_level_add (D : ℕ) (z w : ι × Fin D → MvPolynomial (Fin n) k) :
    ofFirstVariableCoeffVector D (z + w) = ofFirstVariableCoeffVector D z + ofFirstVariableCoeffVector D w := by
  funext i
  simp [ofFirstVariableCoeffVector, ofCoeffVector_add]

theorem lift_level_smul (D : ℕ) (ρ : MvPolynomial (Fin n) k) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    ofFirstVariableCoeffVector D (ρ • z) = (finSuccEquiv k n).symm (Polynomial.C ρ) • ofFirstVariableCoeffVector D z := by
  funext i
  simp [ofFirstVariableCoeffVector, ofCoeffVector_smul]

theorem lift_level_total_degree_le {D B : ℕ} {z : ι × Fin D → MvPolynomial (Fin n) k}
    (hz : ∀ p, (z p).totalDegree ≤ B) (i : ι) : (ofFirstVariableCoeffVector D z i).totalDegree ≤ D + B := by
  refine (totalDegree_finSuccEquiv_symm_le _ B fun s => ?_).trans
    (Nat.add_le_add_right (Polynomial.natDegree_le_of_degree_le (degree_ofCoeffVector_lt D z i).le) B)
  rw [coeff_ofCoeffVector]
  split_ifs
  · exact hz _
  · simp

theorem lift_level_coefficient_vector {D : ℕ} {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    ofFirstVariableCoeffVector D (truncatedCoeffs D fun i => finSuccEquiv k n (y i)) = y := by
  funext i
  simp only [ofFirstVariableCoeffVector]
  rw [ofCoeffVector_coeffVector hy]
  simp

variable [Fintype ι]

theorem fin_succ_mulVec {μ : Type} (c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (u : ι → MvPolynomial (Fin (n + 1)) k) (m : μ) :
    finSuccEquiv k n ((c *ᵥ u) m) = (c.map (finSuccEquiv k n) *ᵥ fun i => finSuccEquiv k n (u i)) m := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype ι] in
theorem fin_succ_entry_natDegree_le {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (m : μ) (i : ι) : (c.map (finSuccEquiv k n) m i).natDegree ≤ E := by
  rw [Matrix.map_apply, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (hc m i)

theorem mulVec_lift_level {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    c *ᵥ ofFirstVariableCoeffVector D z = ofFirstVariableCoeffVector (D + E) (coeffMatrix8 D E (c.map (finSuccEquiv k n)) *ᵥ z) := by
  funext m
  apply (finSuccEquiv k n).injective
  rw [fin_succ_mulVec, fin_succ_lift_level]
  simp only [fin_succ_lift_level]
  rw [mulVec_ofCoeffVector (fin_succ_entry_natDegree_le hc)]

theorem coeff_matrix_mulVec_coeff_vector {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)}
    {D E : ℕ} (hc : ∀ m i, (c m i).totalDegree ≤ E) {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    coeffMatrix8 D E (c.map (finSuccEquiv k n)) *ᵥ truncatedCoeffs D (fun i => finSuccEquiv k n (y i)) =
      truncatedCoeffs (D + E) (fun m => finSuccEquiv k n ((c *ᵥ y) m)) := by
  rw [coeffMatrix_mulVec_coeffVector (fin_succ_entry_natDegree_le hc) hy]
  congr 1
  funext m
  rw [fin_succ_mulVec]

omit [Fintype ι] in
theorem coeff_matrix_total_degree_le {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (p : μ × Fin (D + E)) (q : ι × Fin D) :
    (coeffMatrix8 D E (c.map (finSuccEquiv k n)) p q).totalDegree ≤ E := by
  unfold coeffMatrix8
  split_ifs
  · exact (totalDegree_finSuccEquiv_coeff_le _ _).trans (hc _ _)
  · simp

theorem step_degree_arith_le {t s g : ℕ} (ht : t ≤ g) (hs : s ≤ g) :
    t * (g ^ 2 + g ^ 2) + s * g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : t * (g ^ 2 + g ^ 2) ≤ g * (g ^ 2 + g ^ 2) := Nat.mul_le_mul_right _ ht
  have h2 : s * g ^ 2 ≤ g * g ^ 2 := Nat.mul_le_mul_right _ hs
  have h3 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ g) 3
  have h4 : g * (g ^ 2 + g ^ 2) + g * g ^ 2 = 3 * g ^ 3 := by ring
  omega

theorem two_sq_le_ten_cube (g : ℕ) : g ^ 2 + g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : g ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ g) 2
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
  omega

theorem syzygy_bound_of_diagonal (baseInput13 : BoundedFirstVariableDivision) {β : ℕ → ℕ} (hβ : SyzygyBoundInDim n β) [Infinite k] {μ : Type}
    [Fintype μ] [DecidableEq ι] {g : ℕ} (A : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (hι : card ι ≤ g) (T : Finset ι) (Δ : MvPolynomial (Fin (n + 1)) k)
    (a : Matrix T μ (MvPolynomial (Fin (n + 1)) k))
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) (hTotalDeg : Δ.totalDegree ≤ g ^ 2)
    (ha : ∀ i m, (a i m).totalDegree ≤ g ^ 2) (hc : ∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2)
    (hdiag : ∀ i j : T, (a * A) i j = if i = j then Δ else 0)
    (hKerImp : ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0) :
    SyzygyDegreeBound2 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3) := by
  classical
  have hG := two_sq_le_ten_cube g
  have hcard : card (T × Fin (g ^ 2 + g ^ 2)) + card (ι × Fin (g ^ 2)) ≤ 10 * (g + 1) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact step_degree_arith_le ((Finset.card_le_univ T).trans hι) hι
  have hSolution := hβ (10 * (g + 1) ^ 3) k (T × Fin (g ^ 2 + g ^ 2)) (ι × Fin (g ^ 2))
    (coeffMatrix8 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n))) hcard
    (fun p q => (coeff_matrix_total_degree_le hc p q).trans (by omega))
  constructor
  · intro x hx
    have hcx : (a * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    obtain ⟨y, hy, hYBound13, hSpan⟩ := exists_reduced_solution_mod_bounded_kernel baseInput13 hΔ hdiag hTotalDeg hc x 0 (fun i => by simp) hcx
    have hy0 : coeffMatrix8 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        truncatedCoeffs (g ^ 2) (fun i => finSuccEquiv k n (y i)) = 0 := by
      rw [coeff_matrix_mulVec_coeff_vector hc hYBound13, hy]
      funext p
      simp [truncatedCoeffs]
    have hmem := hSolution.1 _ hy0
    have hsub : {v | (a * A) *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ g ^ 2} ⊆
        {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3} :=
      fun v hWitness => ⟨hKerImp v hWitness.1, fun i => (hWitness.2 i).trans (by omega)⟩
    rw [← sub_add_cancel x y]
    refine add_mem (Submodule.span_mono hsub hSpan) ?_
    rw [← lift_level_coefficient_vector hYBound13]
    generalize truncatedCoeffs (g ^ 2) (fun i => finSuccEquiv k n (y i)) = w at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      refine Submodule.subset_span ⟨hKerImp _ ?_, fun i => (lift_level_total_degree_le hw.2 i).trans (by omega)⟩
      rw [mulVec_lift_level hc, hw.1, lift_level_zero]
    | zero => rw [lift_level_zero]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [lift_level_add]; exact add_mem h h'
    | smul ρ w _ h => rw [lift_level_smul]; exact Submodule.smul_mem _ _ h
  · intro x e hxe
    have hab : ∀ i, ((a *ᵥ (A *ᵥ x)) i).totalDegree ≤ e + g ^ 2 := by
      intro i
      show (∑ m, a i m * (A *ᵥ x) m).totalDegree ≤ e + g ^ 2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_mul _ _).trans ?_)
      have := ha i m
      have := hxe m
      omega
    have hUnitRelation : ∀ i : T, ∃ q r, (a *ᵥ (A *ᵥ x)) i = Δ * q + r ∧
        q.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧ r.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧
        (r = 0 ∨ r.degreeOf 0 < Δ.totalDegree) := fun i => baseInput13 k n Δ _ hΔ
    choose q r hqr hq hr hr0 using hUnitRelation
    set Q : ι → MvPolynomial (Fin (n + 1)) k := fun j => if h : j ∈ T then q ⟨j, h⟩ else 0 with hQ
    have hLe : (a * A) *ᵥ Q = fun i => Δ * q i := by
      funext i
      rw [mulVec_apply_of_diagonal_block hdiag,
        Finset.sum_eq_zero fun j hj => by simp [hQ, (Finset.mem_filter.mp hj).2], add_zero]
      simp [hQ]
    have hcx : (a * A) *ᵥ x = a *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x a A).symm
    have hScaledIntegral2 : (a * A) *ᵥ (x - Q) = r := by
      rw [Matrix.mulVec_sub, hcx, hLe]
      funext i
      simp only [Pi.sub_apply]
      rw [hqr i]
      ring
    obtain ⟨y, hy, hYBound13, -⟩ := exists_reduced_solution_mod_bounded_kernel baseInput13 hΔ hdiag hTotalDeg hc (x - Q) r
      (fun i => degree_finSuccEquiv_lt (hr0 i)) hScaledIntegral2
    have hrhs : ∀ p, ((coeffMatrix8 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        truncatedCoeffs (g ^ 2) (fun i => finSuccEquiv k n (y i))) p).totalDegree ≤ e + g ^ 2 := by
      intro p
      rw [coeff_matrix_mulVec_coeff_vector hc hYBound13, hy]
      simp only [truncatedCoeffs]
      exact (totalDegree_finSuccEquiv_coeff_le _ _).trans ((hr p.1).trans (hab p.1))
    obtain ⟨z, hz, hDegAux2⟩ := hSolution.2 _ (e + g ^ 2) hrhs
    have hcLarge : (a * A) *ᵥ ofFirstVariableCoeffVector (g ^ 2) z = r := by
      rw [mulVec_lift_level hc, hz, coeff_matrix_mulVec_coeff_vector hc hYBound13, hy]
      refine lift_level_coefficient_vector fun i => (degree_finSuccEquiv_lt (hr0 i)).trans_le ?_
      exact_mod_cast hTotalDeg.trans (Nat.le_add_right _ _)
    refine ⟨Q + ofFirstVariableCoeffVector (g ^ 2) z, ?_, fun i => ?_⟩
    · have h0 : (a * A) *ᵥ (Q + ofFirstVariableCoeffVector (g ^ 2) z - x) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, hcLarge, hLe, hcx]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        rw [hqr i]
        ring
      have h1 := hKerImp _ h0
      rw [Matrix.mulVec_sub, sub_eq_zero] at h1
      exact h1
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp only [hQ]
        split_ifs with h
        · exact (hq _).trans ((hab _).trans (by omega))
        · simp
      · exact (lift_level_total_degree_le hDegAux2 i).trans (by omega)

end ArithmeticCore.Specialization12
