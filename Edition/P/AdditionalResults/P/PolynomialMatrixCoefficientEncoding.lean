/- Reading edition
Encodes bounded-degree polynomial vectors and matrix multiplication over the coefficient
ring and establishes total-degree bounds when separating one multivariate polynomial
variable.
-/

module
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] {μ ι : Type*}

def truncatedCoeffs (D : ℕ) (y : ι → R[X]) : ι × Fin D → R := fun p => (y p.1).coeff p.2

def ofCoeffVector2 (D : ℕ) (z : ι × Fin D → R) : ι → R[X] := fun i => ∑ d : Fin D, monomial d (z (i, d))

def coeffMatrix8 (D E : ℕ) (c : Matrix μ ι R[X]) : Matrix (μ × Fin (D + E)) (ι × Fin D) R :=
  fun p q => if (q.2 : ℕ) ≤ p.2 then (c p.1 q.1).coeff (p.2 - q.2) else 0

theorem coeff_ofCoeffVector (D : ℕ) (z : ι × Fin D → R) (i : ι) (s : ℕ) :
    (ofCoeffVector2 D z i).coeff s = if h : s < D then z (i, ⟨s, h⟩) else 0 := by
  simp only [ofCoeffVector2, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨s, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro hbs
      exact hb (Fin.ext hbs)
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    intro hbs
    exact h (hbs ▸ b.2)

theorem coeffVector_ofCoeffVector (D : ℕ) (z : ι × Fin D → R) : truncatedCoeffs D (ofCoeffVector2 D z) = z := by
  funext p
  rw [truncatedCoeffs, coeff_ofCoeffVector, dite_eq_left p.2.2]

theorem degree_ofCoeffVector_lt (D : ℕ) (z : ι × Fin D → R) (i : ι) : (ofCoeffVector2 D z i).degree < D := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_ofCoeffVector, dite_eq_right (by omega)]

theorem ofCoeffVector_coeffVector {D : ℕ} {y : ι → R[X]} (hy : ∀ i, (y i).degree < D) :
    ofCoeffVector2 D (truncatedCoeffs D y) = y := by
  funext i
  ext s
  rw [coeff_ofCoeffVector]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((hy i).trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem ofCoeffVector_add (D : ℕ) (z w : ι × Fin D → R) :
    ofCoeffVector2 D (z + w) = ofCoeffVector2 D z + ofCoeffVector2 D w := by
  funext i
  ext s
  simp only [Pi.add_apply, coeff_add, coeff_ofCoeffVector]
  split_ifs <;> simp

theorem ofCoeffVector_smul (D : ℕ) (r : R) (z : ι × Fin D → R) :
    ofCoeffVector2 D (r • z) = C r • ofCoeffVector2 D z := by
  funext i
  ext s
  simp only [Pi.smul_apply, smul_eq_mul, coeff_C_mul, coeff_ofCoeffVector]
  split_ifs <;> simp

theorem ofCoeffVector_zero (D : ℕ) : ofCoeffVector2 D (0 : ι × Fin D → R) = 0 := by
  funext i
  ext s
  simp [coeff_ofCoeffVector]

private theorem coeff_mul_monomial_ite (p : R[X]) (d s : ℕ) (a : R) :
    (p * monomial d a).coeff s = if d ≤ s then p.coeff (s - d) * a else 0 := by
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mul_C]

variable [Fintype ι]

open Matrix

theorem mulVec_ofCoeffVector {D E : ℕ} {c : Matrix μ ι R[X]} (hc : ∀ m i, (c m i).natDegree ≤ E)
    (z : ι × Fin D → R) : c *ᵥ ofCoeffVector2 D z = ofCoeffVector2 (D + E) (coeffMatrix8 D E c *ᵥ z) := by
  funext m
  ext s
  have hL : ((c *ᵥ ofCoeffVector2 D z) m).coeff s =
      ∑ i, ∑ d : Fin D, if (d : ℕ) ≤ s then (c m i).coeff (s - d) * z (i, d) else 0 := by
    simp only [mulVec, dotProduct, finsetSum_coeff, ofCoeffVector2, Finset.mul_sum,
      coeff_mul_monomial_ite]
  rw [hL, coeff_ofCoeffVector]
  split_ifs with h
  · simp only [mulVec, dotProduct, coeffMatrix8, Fintype.sum_prod_type, ite_mul, zero_mul]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hd
    · rw [coeff_eq_zero_of_natDegree_lt, zero_mul]
      have := hc m i
      have := d.2
      omega
    · rfl

theorem coeffMatrix_mulVec_coeffVector {D E : ℕ} {c : Matrix μ ι R[X]} (hc : ∀ m i, (c m i).natDegree ≤ E)
    {y : ι → R[X]} (hy : ∀ i, (y i).degree < D) :
    coeffMatrix8 D E c *ᵥ truncatedCoeffs D y = truncatedCoeffs (D + E) (c *ᵥ y) := by
  have h := mulVec_ofCoeffVector hc (truncatedCoeffs D y)
  rw [ofCoeffVector_coeffVector hy] at h
  rw [h, coeffVector_ofCoeffVector]

end Polynomial

namespace MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

theorem totalDegree_finSuccEquiv_coeff_le (f : MvPolynomial (Fin (n + 1)) k) (i : ℕ) :
    ((finSuccEquiv k n f).coeff i).totalDegree ≤ f.totalDegree := by
  by_cases hi : (finSuccEquiv k n f).coeff i = 0
  · rw [hi, totalDegree_zero]
    exact Nat.zero_le _
  · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f i hi)

theorem natDegree_finSuccEquiv_le3 (f : MvPolynomial (Fin (n + 1)) k) :
    (finSuccEquiv k n f).natDegree ≤ f.totalDegree := by
  rw [natDegree_finSuccEquiv]
  exact degreeOf_le_totalDegree f 0

theorem totalDegree_finSuccEquiv_symm_le (p : Polynomial (MvPolynomial (Fin n) k)) (B : ℕ)
    (h : ∀ i, (p.coeff i).totalDegree ≤ B) : ((finSuccEquiv k n).symm p).totalDegree ≤ p.natDegree + B := by
  set f := (finSuccEquiv k n).symm p with hf
  have hp : finSuccEquiv k n f = p := by simp [hf]
  refine Finset.sup_le fun m hm => ?_
  have hm' : m.tail ∈ ((finSuccEquiv k n f).coeff (m 0)).support := by
    rw [mem_support_coeff_finSuccEquiv, Finsupp.cons_tail]
    exact hm
  rw [hp] at hm'
  have h0 : m 0 ≤ p.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero fun h0 => ?_
    rw [h0] at hm'
    simp at hm'
  have h1 : (m.tail.sum fun _ e => e) ≤ B := (le_totalDegree hm').trans (h _)
  have h2 : (m.sum fun _ e => e) = m 0 + m.tail.sum fun _ e => e := by
    conv_lhs => rw [← Finsupp.cons_tail m]
    rw [Finsupp.sum_cons]
  omega

end MvPolynomial
