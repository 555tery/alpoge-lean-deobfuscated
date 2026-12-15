/- Reading edition
Builds a square Sylvester-type matrix from partial derivatives and division determinants
of a ternary form, then defines the discriminant as its determinant at the universal
degree δ form.
-/

import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.DiscriminantExists.PlaneCurveDiscriminant

abbrev degreeAntidiag (n : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n

def adjointExponents (δ : ℕ) : Finset (Fin 3 →₀ ℕ) := if 3 ≤ δ then degreeAntidiag (δ - 3) else ∅

abbrev DiscRowIndex (δ : ℕ) : Type := (Fin 3 × adjointExponents δ) ⊕ degreeAntidiag (δ - 2)

abbrev DiscColIndex (δ : ℕ) : Type := degreeAntidiag (2 * δ - 4)

def pivotIndex3 (α μ : Fin 3 →₀ ℕ) : Fin 3 := if α 0 < μ 0 then 0 else if α 1 < μ 1 then 1 else 2

variable {R : Type*} [CommRing R]

def divisionPart (n : ℕ) (α : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    MvPolynomial (Fin 3) R :=
  ∑ μ ∈ degreeAntidiag n,
    if pivotIndex3 α μ = j then monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0

def derivMatrix2 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : Fin 3 → MvPolynomial (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => divisionPart n α (F i) j

def discRowPoly (δ : ℕ) (G : MvPolynomial (Fin 3) R) : DiscRowIndex δ → MvPolynomial (Fin 3) R
  | .inl (i, β) => monomial β.1 1 * pderiv i G
  | .inr α => (derivMatrix2 (δ - 1) α.1 fun i => pderiv i G).det

def coeffMatrix11 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (DiscRowIndex δ) (DiscColIndex δ) R :=
  Matrix.of fun r γ => (discRowPoly δ G r).coeff γ.1

theorem card_monomials_of_degree (n : ℕ) : (degreeAntidiag n).card = (n + 2).choose 2 := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem card_adjointExponents (δ : ℕ) :
    (adjointExponents δ).card = if 3 ≤ δ then (δ - 1).choose 2 else 0 := by
  unfold adjointExponents
  split_ifs with h
  · rw [card_monomials_of_degree, show δ - 3 + 2 = δ - 1 by omega]
  · rfl

theorem card_row_eq_card_col (δ : ℕ) : Fintype.card (DiscRowIndex δ) = Fintype.card (DiscColIndex δ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, card_adjointExponents, card_monomials_of_degree, card_monomials_of_degree]
  rcases Nat.lt_or_ge δ 3 with h | h
  · simp only [show ¬ 3 ≤ δ by omega, ↓reduceIte, show δ - 2 = 0 by omega,
      show 2 * δ - 4 = 0 by omega, mul_zero, zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega,
      show 2 * (k + 3) - 4 + 2 = 2 * k + 4 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 : ℕ) : ℚ) = ((2 * k + 4).choose 2 : ℕ) := by
      push_cast; rw [key, key, key]; push_cast; ring
    exact_mod_cast this

def colRowEquiv (δ : ℕ) : DiscColIndex δ ≃ DiscRowIndex δ := (Fintype.equivOfCardEq (card_row_eq_card_col δ)).symm

def squareSylvester (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (DiscColIndex δ) (DiscColIndex δ) R :=
  (coeffMatrix11 δ G).submatrix (colRowEquiv δ) id

def genericForm (δ : ℕ) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ) :=
  ∑ μ ∈ degreeAntidiag δ, monomial μ (X μ)

def discriminantPoly (δ : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ :=
  (squareSylvester δ (genericForm δ)).det

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.DiscriminantExists.PlaneCurveDiscriminant
