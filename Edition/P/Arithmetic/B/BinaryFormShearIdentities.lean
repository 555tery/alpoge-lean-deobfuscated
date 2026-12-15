/- Reading edition
Proves that shearing preserves homogeneity, commutes with coefficient maps, transforms
evaluations predictably and is inverted by the shear with opposite parameter.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial

namespace ShearIdentities

variable {R : Type} [CommRing R]

lemma shear_X_zero (j : R) : shearMatrix j (X 0) = X 0 - C j * X 1 := by
  simp [shearMatrix]

lemma shear_X_one2 (j : R) : shearMatrix j (X 1) = X 1 := by
  simp [shearMatrix]

lemma shear_C (j a : R) : shearMatrix j (C a) = C a := by
  simp [shearMatrix, algebraMap_eq]

lemma shear_add (j : R) (p q : MvPolynomial (Fin 2) R) : shearMatrix j (p + q) = shearMatrix j p + shearMatrix j q := by
  simp [shearMatrix]

lemma shear_mul (j : R) (p q : MvPolynomial (Fin 2) R) : shearMatrix j (p * q) = shearMatrix j p * shearMatrix j q := by
  simp [shearMatrix]

lemma eval_aeval_eq_eval_comp5 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma eval_shear_add_mul (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    evalBinaryForm (shearMatrix j G) (x + j * y) y = evalBinaryForm G x y := by
  unfold evalBinaryForm shearMatrix
  rw [eval_aeval_eq_eval_comp5]
  congr 2
  funext i
  fin_cases i <;> simp

lemma eval_shear_zero_one (j : R) (G : MvPolynomial (Fin 2) R) :
    evalBinaryForm (shearMatrix j G) 0 1 = evalBinaryForm G (-j) 1 := by
  have h := eval_shear_add_mul j G (-j) 1
  simpa using h

lemma shear_is_homogeneous (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (shearMatrix j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold shearMatrix
  exact h

lemma map_shear {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (shearMatrix j G) = shearMatrix (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_C]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [shear_mul, map_mul, hp, map_mul, shear_mul, map_X]
    fin_cases n <;> simp [shear_X_zero, shear_X_one2]

lemma shear_neg_shear_X_zero (j : R) : shearMatrix (-j) (shearMatrix j (X 0)) = X 0 := by
  rw [shear_X_zero]
  simp [shearMatrix, algebraMap_eq]

lemma shear_neg_shear (j : R) (G : MvPolynomial (Fin 2) R) : shearMatrix (-j) (shearMatrix j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_C]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [shear_mul, shear_mul, hp]
    fin_cases n
    · show p * shearMatrix (-j) (shearMatrix j (X 0)) = p * X 0
      rw [shear_neg_shear_X_zero]
    · simp [shear_X_one2]

end ShearIdentities

open ShearIdentities in
theorem shear_identities : ArithmeticCore.Gadget.ShearIdentities := by
  intro R _ j G
  exact ⟨shear_is_homogeneous j G, eval_shear_add_mul j G, eval_shear_zero_one j G,
    fun S _ f => map_shear f j G, shear_neg_shear j G⟩

end ArithmeticCore.Gadget
