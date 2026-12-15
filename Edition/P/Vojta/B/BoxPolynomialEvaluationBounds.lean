/- Reading edition
Expands bivariate polynomial evaluation over a square exponent range, realizes injectively
indexed monomial sums, and bounds the pole degree of the evaluation.
-/

import P.Vojta.D.DivisorWeightAndGenusBound

noncomputable section
namespace ArithmeticCore.Vojta.BoundedRationalRepresentation
open ValuedFunctionFields DivisorSpaces DivisorWeightGenus
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem aeval_eq_sum_box (z : Fin 2 → K) (D : ℕ) (y : ℕ × ℕ → ℂ) :
    MvPolynomial.aeval z (coordinateForm D y) =
      ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
  unfold coordinateForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem exists_coefficients_of_injective_box (z : Fin 2 → K) (D N : ℕ) (c : Fin (D + 1) × Fin N → ℂ)
    (φ : Fin (D + 1) × Fin N → ℕ × ℕ) (hφ : Function.Injective φ)
    (hMemR : ∀ p, φ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (v : Fin (D + 1) × Fin N → K) (hWitness : ∀ p, z 0 ^ (φ p).1 * z 1 ^ (φ p).2 = v p) :
    ∃ y : ℕ × ℕ → ℂ, MvPolynomial.aeval z (coordinateForm D y) = ∑ p, c p • v p := by
  let y : ℕ × ℕ → ℂ := fun m => if h : ∃ p, φ p = m then c h.choose else 0
  have hy : ∀ p, y (φ p) = c p := by
    intro p
    have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
    simp only [y, dif_pos h]
    rw [hφ h.choose_spec]
  refine ⟨y, ?_⟩
  rw [aeval_eq_sum_box]
  have e1 : ∑ p, c p • v p = ∑ m ∈ Finset.univ.image φ, y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact hφ h)]
    exact Finset.sum_congr rfl fun p _ => by rw [hy, hWitness]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact hMemR p
  · intro m _ hm
    have : ¬ ∃ p, φ p = m := by
      rintro ⟨p, rfl⟩; exact hm (Finset.mem_image_of_mem φ (Finset.mem_univ p))
    have hy0 : y m = 0 := dif_neg this
    rw [hy0, zero_smul]

variable [IsCurveFunctionField ℂ K] (L : FunctionFieldInputs)
include L

theorem pole_degree_aeval_le (hP : degreeAxiomsHold) (z : Fin 2 → K) (n : ℕ) (hz : ∀ j, functionDegree ℂ (z j) ≤ n)
    (D : ℕ) (y : ℕ × ℕ → ℂ) : functionDegree ℂ (MvPolynomial.aeval z (coordinateForm D y)) ≤ 2 * D * n := by
  have hPl := hP ℂ K
  obtain ⟨hCastNonneg2, hBoundNonneg2, hZeroAux9, h0⟩ := (hPl.le (z 0) (functionDegree ℂ (z 0))).mp le_rfl
  obtain ⟨hKPow, hEBound10, hEEq4, h1⟩ := (hPl.le (z 1) (functionDegree ℂ (z 1))).mp le_rfl
  let E : Divisor2 ℂ K := (D : ℤ) • hCastNonneg2 + (D : ℤ) • hKPow
  have hESpec : ∀ P, E P = (D : ℤ) * hCastNonneg2 P + (D : ℤ) * hKPow P := by intro P; simp [E]
  refine (hPl.le _ (2 * D * n)).mpr ⟨E, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]; intro P
    have a0 : 0 ≤ hCastNonneg2 P := by simpa using Finsupp.le_def.mp hBoundNonneg2 P
    have a1 : 0 ≤ hKPow P := by simpa using Finsupp.le_def.mp hEBound10 P
    simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [hESpec]; positivity
  · rw [index_weight_add_smul]
    have prodB : hCastNonneg2.indexWeight ≤ n := by have := hz 0; omega
    have b1 : hKPow.indexWeight ≤ n := by have := hz 1; omega
    push_cast; nlinarith
  · rw [aeval_eq_sum_box]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, hHalfBound⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hm1 hHalfBound
    rw [L.spaceMono ℂ K]; intro P
    have hStepAux5 := upper_tail_pow L ((L.spaceMono ℂ K hCastNonneg2 _).mp h0 P) m.1
    have g1 := upper_tail_pow L ((L.spaceMono ℂ K hKPow _).mp h1 P) m.2
    apply upper_tail_of_le3 L (bounded_mul67 L hStepAux5 g1)
    have a0 : 0 ≤ hCastNonneg2 P := by simpa using Finsupp.le_def.mp hBoundNonneg2 P
    have a1 : 0 ≤ hKPow P := by simpa using Finsupp.le_def.mp hEBound10 P
    have c0 : (m.1 : ℤ) ≤ D := by omega
    have c1 : (m.2 : ℤ) ≤ D := by omega
    rw [hESpec]; nlinarith

end ArithmeticCore.Vojta.BoundedRationalRepresentation
