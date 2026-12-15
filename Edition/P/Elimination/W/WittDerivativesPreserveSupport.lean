/- Reading edition
Shows that Witt addition has coefficients supported on a downward-closed coordinate set
whenever the input does, so every Witt derivative preserves that support.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly
import P.CoordinateModels.W.WittAdditionCarryTerms

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback

private abbrev supportedCoeffSubalgebra (K : Type) [Field K] {r n : ℕ} (S : Set (CoordIndex (constantDepth r n))) :
    Subalgebra K (CoordPolynomial (CoordPolynomial K (constantDepth r n)) (constantDepth r n)) :=
  (MvPolynomial.mapAlgHom (σ := CoordIndex (constantDepth r n)) (supported K S).val).range

private theorem witt_addition_X_mem_supported_coeffs (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S :
    Set (CoordIndex (constantDepth r n))}
    (hS : IsLevelDownwardClosed S) {u : CoordIndex (constantDepth r n)} (hu : u ∈ S) :
    wittAdditionPullback p (constantDepth r n) K (X u) ∈ supportedCoeffSubalgebra K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ supportedCoeffSubalgebra K S := fun t ht =>
    ⟨C ⟨X t, X_mem_supported2 ht⟩, by simp⟩
  have hX : ∀ t, (X t : CoordPolynomial (CoordPolynomial K (constantDepth r n)) (constantDepth r n)) ∈
      supportedCoeffSubalgebra K S := fun t => ⟨X t, by simp⟩
  have hc : floorMismatchSet p K u ∈ supportedCoeffSubalgebra K S :=
    carryTerm_mem_subring u (supportedCoeffSubalgebra K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : wittAdditionPullback p (constantDepth r n) K (X u) = floorMismatchSet p K u + C (X u) + X u := by rw [floorMismatchSet]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem derivativePreservesClosedSupport : DerivativePreservesSupport := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (supportedCoeffSubalgebra K S).comap (wittAdditionPullback p (constantDepth r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact witt_addition_X_mem_supported_coeffs p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = wittAdditionPullback p (constantDepth r n) K F := hG
  change ((wittAdditionPullback p (constantDepth r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end ArithmeticCore.PolynomialElimination
