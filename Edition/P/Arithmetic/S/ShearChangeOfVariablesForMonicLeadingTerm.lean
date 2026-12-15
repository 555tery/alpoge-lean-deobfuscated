/- Reading edition
Defines the linear shear substitution Xᵢ ↦ Xᵢ + bᵢX0 on polynomials, shows it composes to
the identity under compatible coefficients, preserves homogeneity and total degree, and
reads leading coefficients by evaluation.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

def shearMatrix (b : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  aeval fun i => X i + C (b i) * X 0

theorem shear_matrix_X (b : Fin (n + 1) → k) (i : Fin (n + 1)) : shearMatrix b (X i) = X i + C (b i) * X 0 :=
  aeval_X _ _

theorem shear_comp_eq_id {b c : Fin (n + 1) → k} (h : ∀ i, b i + c i * (1 + b 0) = 0) :
    (shearMatrix b).comp (shearMatrix c) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  have hb : b i = -(c i * (1 + b 0)) := eq_neg_of_add_eq_zero_left (h i)
  simp only [AlgHom.comp_apply, shear_matrix_X, map_add, map_mul, AlgHom.id_apply, algHom_C, hb, map_neg, map_one,
    MvPolynomial.algebraMap_eq]
  ring

def shearEquiv (b c : Fin (n + 1) → k) (hbc : ∀ i, b i + c i * (1 + b 0) = 0)
    (hcb : ∀ i, c i + b i * (1 + c 0) = 0) :
    MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  AlgEquiv.ofAlgHom (shearMatrix b) (shearMatrix c) (shear_comp_eq_id hbc) (shear_comp_eq_id hcb)

theorem is_homogeneous_shear_matrix {φ : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hφ : φ.IsHomogeneous m)
    (b : Fin (n + 1) → k) : (shearMatrix b φ).IsHomogeneous m := by
  have h := hφ.aeval _ fun i => (isHomogeneous_X k i).add (isHomogeneous_C_mul_X (b i) 0)
  rw [one_mul] at h
  exact h

theorem total_degree_shear_le (b : Fin (n + 1) → k) (Q : MvPolynomial (Fin (n + 1)) k) :
    (shearMatrix b Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent Q]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (is_homogeneous_shear_matrix (homogeneousComponent_isHomogeneous i Q) b).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem eval_shear_matrix (b x : Fin (n + 1) → k) (Q : MvPolynomial (Fin (n + 1)) k) :
    eval x (shearMatrix b Q) = eval (fun i => x i + b i * x 0) Q := by
  have h : (eval x).comp (shearMatrix b).toRingHom = eval fun i => x i + b i * x 0 := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [shearMatrix]
    · intro i; simp [shearMatrix, mul_comm]
  exact RingHom.congr_fun h Q

theorem homogeneous_coeff_single_eq_eval {G : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hG : G.IsHomogeneous d) :
    G.coeff (Finsupp.single 0 d) = eval (Pi.single (0 : Fin (n + 1)) (1 : k)) G := by
  classical
  conv_rhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single 0 d)]
  · rw [eval_monomial, Finsupp.prod_single_index (by simp)]
    simp
  · intro s hs hNonzero
    rw [eval_monomial]
    obtain ⟨i, hiBound3, hsi⟩ : ∃ i, i ≠ 0 ∧ s i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hs0 : s = Finsupp.single 0 (s 0) := by
        ext j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Ne.symm hj, hcon j hj]
      have hdeg : s.degree = d := by
        by_contra hne'
        exact mem_support_iff.mp hs (hG.coeff_eq_zero hne')
      rw [hs0, Finsupp.degree_single] at hdeg
      exact hNonzero (hs0.trans (by rw [hdeg]))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsi) ?_)
    simp [hiBound3, hsi]
  · intro h
    rw [notMem_support_iff.mp h, monomial_zero, map_zero]

theorem degree_preserving_coordinate_change : DegreePreservingCoordinateChange := by
  intro k _ _ n P hP
  classical
  set d := P.totalDegree with hd
  have hH : homogeneousComponent d P ≠ 0 := by
    obtain ⟨s, hs, hs2⟩ := Finset.exists_mem_eq_sup P.support
      (Finset.nonempty_iff_ne_empty.mpr ((support_eq_empty).not.mpr hP)) fun s => s.sum fun _ e => e
    intro h0
    have hc := congrArg (fun p => p.coeff s) h0
    have hDegreeEq8 : s.degree = d := by
      rw [hd, totalDegree, hs2]
      rfl
    simp only [coeff_homogeneousComponent, hDegreeEq8, ite_true] at hc
    rw [AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → k, eval a (X 0 * homogeneousComponent d P) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero (X_ne_zero 0) hH (MvPolynomial.funext fun x => by simpa using hcon x)
  rw [map_mul, eval_X] at ha
  have ha0 : a 0 ≠ 0 := left_ne_zero_of_mul ha
  have hHomogeneous3 : eval a (homogeneousComponent d P) ≠ 0 := right_ne_zero_of_mul ha
  set b : Fin (n + 1) → k := fun i => a i - (Pi.single 0 1 : Fin (n + 1) → k) i with hb
  set c : Fin (n + 1) → k := fun i => -b i / a 0 with hc
  have hNonneg6 : 1 + b 0 = a 0 := by simp [hb]
  have hbc : ∀ i, b i + c i * (1 + b 0) = 0 := by
    intro i; rw [hNonneg6, hc]; field_simp; ring
  have hcb : ∀ i, c i + b i * (1 + c 0) = 0 := by
    intro i
    have hEvalBNe2 : b 0 = a 0 - 1 := by linear_combination hNonneg6
    simp only [hc]
    rw [hEvalBNe2]
    field_simp
    ring
  refine ⟨shearEquiv b c hbc hcb, fun Q => ?_, ?_⟩
  · change (shearMatrix b Q).totalDegree = Q.totalDegree
    apply le_antisymm (total_degree_shear_le b Q)
    calc Q.totalDegree = (shearMatrix c (shearMatrix b Q)).totalDegree := by
          rw [← AlgHom.comp_apply, shear_comp_eq_id hcb, AlgHom.id_apply]
      _ ≤ (shearMatrix b Q).totalDegree := total_degree_shear_le c _
  · change (shearMatrix b P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0
    rw [← hd]
    have hsum : (shearMatrix b P).coeff (Finsupp.single 0 d) =
        (shearMatrix b (homogeneousComponent d P)).coeff (Finsupp.single 0 d) := by
      conv_lhs => rw [← sum_homogeneousComponent P]
      rw [map_sum, coeff_sum, Finset.sum_eq_single d]
      · intro i _ auxiliaryBlockCompatibility
        exact (is_homogeneous_shear_matrix (homogeneousComponent_isHomogeneous i P) b).coeff_eq_zero
          (by rw [Finsupp.degree_single]; exact fun h => auxiliaryBlockCompatibility h.symm)
      · intro hdm
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hdm
    rw [hsum, homogeneous_coeff_single_eq_eval (is_homogeneous_shear_matrix (homogeneousComponent_isHomogeneous d P) b), eval_shear_matrix]
    convert hHomogeneous3 using 2
    congr 1
    funext i
    simp [hb]

end ArithmeticCore.Specialization12
