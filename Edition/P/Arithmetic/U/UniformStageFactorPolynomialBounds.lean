/- Reading edition
Combines determinant bounds for stage matrices and renamed dependent Jacobians to bound
every stage factor polynomial by (g + 2)⁴.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2
open Fintype (card)

namespace StageFactorPolynomialBound

variable {σ : Type}

theorem bounded_mono160 (hL : PolynomialBoundProperties) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem bounded_zero (hL : PolynomialBoundProperties) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem bounded_X (hL : PolynomialBoundProperties) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem bounded_one (hL : PolynomialBoundProperties) : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem bounded_pderiv (hL : PolynomialBoundProperties) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename37 {τ : Type} (hL : PolynomialBoundProperties) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (f : σ → τ) : Bounded2 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_det (hL : PolynomialBoundProperties) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_wiring_matrix_entry2 (hL : PolynomialBoundProperties) {s r : ℕ} {φ γ : Type} (P : Wiring s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded2 1 (P.eventual_base_mem (genericRepresentatives (γ := γ) (φ := φ)) j l k) := by
  unfold Wiring.eventual_base_mem
  split_ifs
  · exact bounded_X hL _
  · exact bounded_one hL
  · exact bounded_zero hL 1

theorem bounded_stage_matrix_det2 (hL : PolynomialBoundProperties) {s r : ℕ} {φ γ : Type} (P : Wiring s r φ) (j : ℕ) :
    Bounded2 ((s + r) * (1 + (s + r))) (stageMinorDet (γ := γ) (φ := φ) P j) :=
  bounded_det hL _ fun _ _ => bounded_wiring_matrix_entry2 hL P j _ _

theorem bounded_renamed_jacobian_det2 (hL : PolynomialBoundProperties) {s r g : ℕ} {φ : Type} (𝓛 : RationalPolynomialData (Fin s) r)
    (h : 𝓛.Size2 g) : Bounded2 (r * (2 * g + r)) (jacobianDetPoly (φ := φ) 𝓛) := by
  unfold jacobianDetPoly jacobian5
  refine bounded_rename37 hL (bounded_det hL _ fun i j => ?_) _
  exact bounded_pderiv hL (bounded_rename37 hL (h.2.2 i) _) _

end StageFactorPolynomialBound

open StageFactorPolynomialBound in
theorem stage_factor_polynomial_bound : StageFactorPolynomialBound := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact bounded_mono160 hL h1 (bounded_X hL _)
  · exact bounded_mono160 hL h1 (bounded_X hL _)
  · exact bounded_mono160 hL h1 (by simpa [stageFactorPoly, size] using bounded_X hL _)
  · refine bounded_mono160 hL ?_ (bounded_stage_matrix_det2 hL P j)
    nlinarith
  · refine bounded_mono160 hL h1 ?_
    show Bounded2 1 (triangular _ _ _)
    simpa [triangular] using bounded_X hL _
  · refine bounded_mono160 hL ?_ (bounded_renamed_jacobian_det2 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end ArithmeticCore.FixedDegree2
