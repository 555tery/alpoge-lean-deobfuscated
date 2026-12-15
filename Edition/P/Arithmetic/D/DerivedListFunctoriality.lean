/- Reading edition
Shows that derivative scaling, companion matrices, Hasse derivative charpolys and the
recursive coefficient list commute with algebra maps, and bounds the list length by a
factorial count.
-/

module
public import P.Arithmetic.R.RecursiveRootInvariantsAndFactorization

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
open Polynomial

namespace Descent4

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem normalized_derivative_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    normalizedDerivative n (g.map (φ : R →+* S)) = (normalizedDerivative n g).map (φ : R →+* S) := by
  ext i
  simp [normalizedDerivative, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem aux_matrix_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    companionMatrix n (g.map (φ : R →+* S)) = (companionMatrix n g).map φ := by
  ext i j
  simp only [companionMatrix, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_map_matrix_map (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal, Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem aux_charpoly_map (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    hasseDerivativeCompanionCharpoly n k (g.map (φ : R →+* S)) = (hasseDerivativeCompanionCharpoly n k g).map (φ : R →+* S) := by
  rw [hasseDerivativeCompanionCharpoly, hasseDerivativeCompanionCharpoly, normalized_derivative_map, aux_matrix_map, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_map_matrix_map (φ : R →+* S) _ _

theorem recursive_coeffs_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    rootInvariants2 n (g.map (φ : R →+* S)) = (rootInvariants2 n g).map φ := by
  induction n generalizing g with
  | zero => simp [rootInvariants2]
  | succ n ih =>
    simp only [rootInvariants2, List.map_append, List.map_map, List.map_flatMap, normalized_derivative_map, ih,
      aux_charpoly_map]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem length_recursive_coeffs_add_one (n : ℕ) (g : R[X]) : (rootInvariants2 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [rootInvariants2]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (rootInvariants2 n q).length = m := fun q => by have := ih q; omega
    simp only [rootInvariants2, List.length_append, List.length_map, List.length_range, List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem monic_poly_comp_alg_hom (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    monicOfCoeffs (φ ∘ t) = (monicOfCoeffs t).map (φ : R →+* S) := by
  simp [monicOfCoeffs, Polynomial.map_add, Polynomial.map_sum]

theorem symbols_comp_alg_hom (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    reflectedAuxiliaryList (φ ∘ t) = (reflectedAuxiliaryList t).map φ := by
  have h2 : (-1) ^ d * (monicOfCoeffs (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (monicOfCoeffs t).comp (1 - X)).map (φ : R →+* S) := by
    simp [monic_poly_comp_alg_hom, Polynomial.map_mul, Polynomial.map_comp]
  rw [reflectedAuxiliaryList, reflectedAuxiliaryList, h2, monic_poly_comp_alg_hom, recursive_coeffs_map, recursive_coeffs_map, List.map_append]

theorem length_symbols_le {d : ℕ} (t : Fin d → R) : (reflectedAuxiliaryList t).length ≤ 2 * (d + 1).factorial := by
  have h1 := length_recursive_coeffs_add_one d (monicOfCoeffs t)
  have h2 := length_recursive_coeffs_add_one d ((-1) ^ d * (monicOfCoeffs t).comp (1 - X))
  rw [reflectedAuxiliaryList, List.length_append]
  omega

end Descent4
end ArithmeticCore.One
