/- Reading edition
Derives preservation of squarefreeness under shearing from the inverse shear identity and
preservation of divisibility and units.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial

namespace SquarefreeShearFromIdentities

theorem shear_mul {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    shearMatrix j (a * b) = shearMatrix j a * shearMatrix j b := by
  unfold shearMatrix
  exact map_mul _ a b

theorem shear_dvd_of_dvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    shearMatrix j a ∣ shearMatrix j b := by
  unfold shearMatrix
  exact map_dvd _ h

theorem is_unit_shear {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (shearMatrix j a) := by
  unfold shearMatrix
  exact h.map _

end SquarefreeShearFromIdentities

open SquarefreeShearFromIdentities in
theorem squarefree_shear_of_identities : SquarefreeShearFromIdentities := by
  intro hA K _ j G hG x hx
  have hinv : shearMatrix j (shearMatrix (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hShearInv : shearMatrix (-j) (shearMatrix j G) = G := (hA K j G).2.2.2.2
  have hd : shearMatrix (-j) x * shearMatrix (-j) x ∣ G := by
    rw [← shear_mul, ← hShearInv]
    exact shear_dvd_of_dvd (-j) hx
  rw [← hinv]
  exact is_unit_shear j (hG _ hd)

end ArithmeticCore.Gadget
