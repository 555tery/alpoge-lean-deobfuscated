/- Reading edition
Shows derivations over the rationals restrict and extend across algebraic base fields, and
transfers algebraic independence and valuation integrality to the algebraic closure of ℚ.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
set_option autoImplicit false

noncomputable section

open SmoothHypersurfaces2

namespace ProjectiveVarieties2.AlgebraicClosureFrames
variable (k : Type) {L : Type} [Field k] [Field L] [CharZero L] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k L]

theorem up (hDerivCrit3 : DerivationCriteria) (D : Derivation ℚ L L) : ∃ D' : Derivation k L L, ∀ x, D' x = D x := by
  have z : ∀ c : k, D (algebraMap k L c) = 0 := fun c =>
    ((hDerivCrit3 ℚ L).1 ∅ _).1 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap.tower_top _) D fun _ h => h.elim
  exact ⟨Derivation.mk' ⟨⟨D, D.map_add⟩, fun c x => by
    show D (c • x) = c • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, z, smul_zero, add_zero, smul_eq_mul]⟩ D.leibniz, fun _ => rfl⟩

theorem over_of_over_rat {O : ValuationSubring L} (h : Over ℚ O) : Over k O := fun c => by
  obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := L)).1
    (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := L)).isIntegral.map_of_comp_eq
      ((algebraMap ℚ L).codRestrict O h) (RingHom.id L) (RingHom.ext fun _ => rfl))
  exact (show (y : L) = algebraMap k L c from e) ▸ y.2

theorem algebraicIndependent_of_rat {ι : Type} {τ : ι → L} (h : AlgebraicIndependent ℚ τ) : AlgebraicIndependent k τ := h.extendScalars k

omit [Algebra.IsAlgebraic ℚ k] in
theorem exists_restrictScalars_rat (D : Derivation k L L) : ∃ D' : Derivation ℚ L L, ∀ x, D' x = D x := ⟨D.restrictScalars ℚ, fun _ => rfl⟩

theorem nonempty_algebra_algebraicClosure_rat (L : Type) [Field L] [CharZero L] [IsAlgClosed L] : Nonempty (Algebra (AlgebraicClosure ℚ) L) :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] L).toRingHom.toAlgebra⟩

example (hDerivCrit3 : DerivationCriteria) [Algebra (AlgebraicClosure ℚ) L] (D : Derivation ℚ L L) :
    ∃ D' : Derivation (AlgebraicClosure ℚ) L L, ∀ x, D' x = D x := up _ hDerivCrit3 D

end ProjectiveVarieties2.AlgebraicClosureFrames
