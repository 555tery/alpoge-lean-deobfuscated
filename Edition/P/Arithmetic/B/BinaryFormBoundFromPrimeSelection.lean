/- Reading edition
Uses lower bounds on the imported block size to derive the binary form inequality from any
uniform prime selection bound.
-/

import P.Arithmetic.P.PrimeSelectionTowerPrerequisites
import P.Arithmetic.S.SquarefreeFormHeightBoundAssembly
import P.Arithmetic.C.ComputableAuxiliaryPolynomialFamilies
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget

namespace BinaryFormOfPrimeSelection

private lemma quadratic_le_imported_block_size (k : ℕ) : 32 * (k + 1) ^ 2 ≤ importedBlockSize k := by
  unfold importedBlockSize
  have h : 0 < importedPrimitiveElementConstant k := by unfold importedPrimitiveElementConstant; positivity
  calc 32 * (k + 1) ^ 2 = 32 * (k + 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ 32 * (k + 1) ^ 2 * (importedCRel k k + importedNormFormConstant k + importedPrimitiveElementConstant k) := Nat.mul_le_mul_left _ (by omega)

private lemma linear_product_le_imported_block_size {c d m k : ℕ} (hc : c ≤ k) (hd : d + 1 ≤ k) (hm : m + 1 ≤ k) :
    c * (d + 1) + m + 1 ≤ importedBlockSize k := by
  have h1 : c * (d + 1) ≤ k * k := Nat.mul_le_mul hc hd
  have h2 := quadratic_le_imported_block_size k
  nlinarith

end BinaryFormOfPrimeSelection

open BinaryFormOfPrimeSelection in
theorem binary_form_of_prime_selection : BinaryFormOfPrimeSelection := by
  intro B hB d q t hq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact squarefree_height_bound_degree_zero _ _ _
  obtain ⟨-, h2, -, h4, h5, -, -, -, -⟩ :=
    instance_size_bounds (LocalCertificateExistence.rootAuxiliaryOffset q) (specializedCertificateDepth q t) (specializedEliminationBound q t) d q t hd hq
  have hcard : Fintype.card (Gadget.Constraint (exponentR2 q t)) = exponentR2 q t ^ 2 + 10 := by simp; ring
  change Fintype.card (Gadget.Constraint (exponentR2 q t)) ≤ dimensionBound2 d q t at h2
  change d + 1 ≤ dimensionBound2 d q t at h4
  change specializedCertificateDepth q t + 1 ≤ dimensionBound2 d q t at h5
  have ha : dualDegreeBound d q t ≤ importedBlockSize (dimensionBound2 d q t) := linear_product_le_imported_block_size (hcard ▸ h2) h4 h5
  have hda : ∀ c : ℕ, c ≤ exponentR2 q t ^ 2 + 10 → c * d ≤ dualDegreeBound d q t := fun c hc => by
    unfold dualDegreeBound; nlinarith
  refine exists_pow_eval_lower_bound factorizationConstant factorization_statement2 MonicPolynomialData.null_membership_statement witt_form_splitting (LocalCertificateExistence.rootAuxiliaryOffset q) (specializedCertificateDepth q t) (specializedEliminationBound q t) d q t
    _ _ hd hq (LocalCertificateExistence.auxiliary_polynomial_family_exists q _) ?_
  change NumberFieldPrimeSelectionBound d (Gadget.Constraint (exponentR2 q t)) (Fin 5) (specializedCertificateDepth q t + 1) (d + 1) (dimensionBound2 d q t)
    (B (dualDegreeBound d q t) (importedBlockSize (dimensionBound2 d q t)))
    ((B (dualDegreeBound d q t) (importedBlockSize (dimensionBound2 d q t)) + 1) * importedBlockSize (dimensionBound2 d q t))
  exact number_field_vanishing_reduction.2 d _ _ _ _ _ _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact hda _ le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hda 5 (by omega))
      (by rw [Fintype.card_unit]; unfold dualDegreeBound; omega) (Nat.succ_pos _)
      (by unfold dualDegreeBound; omega) (by unfold dualDegreeBound; nlinarith) ha)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
