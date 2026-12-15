/- Reading edition
Constructs a submersive presentation after inverting a selected Jacobian minor of a
polynomial graph and proves standard smoothness with relative dimension given by the
variable count difference.
-/

import Mathlib
import R.AdditionalResults.P.PolynomialGraphPresentationAndJacobian

universe u

namespace SchemeGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

abbrev graphJacobianMinor [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) :
    PolynomialGraphAlgebra f :=
  polynomialGraphEquiv f (columnMinor2 f v).det

abbrev GraphJacobianLocalization [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) : Type u :=
  Localization.Away (graphJacobianMinor f v)

theorem graph_jacobian_minor_is_unit [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsUnit (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v) (graphJacobianMinor f v)) :=
  IsLocalization.map_units (M := Submonoid.powers (graphJacobianMinor f v)) (GraphJacobianLocalization f v)
    ⟨graphJacobianMinor f v, Submonoid.mem_powers _⟩

theorem graph_presentation_jacobian_is_unit [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    IsUnit (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v)
      (graphPreSubmersivePresentation f v hWitness).jacobian) := by
  rw [graph_jacobian_eq_signed_det, map_mul, map_pow, map_neg, map_one]
  exact ((isUnit_one.neg).pow _).mul (graph_jacobian_minor_is_unit f v)

private def graphLocalizationPresentation [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Algebra.SubmersivePresentation (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v) Unit Unit :=
  Algebra.SubmersivePresentation.localizationAway (S := GraphJacobianLocalization f v) (r := graphJacobianMinor f v)

private def localizedGraphPrePresentation [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (GraphJacobianLocalization f v) (Unit ⊕ σ) (Unit ⊕ τ) :=
  Algebra.PreSubmersivePresentation.comp (graphLocalizationPresentation f v).toPreSubmersivePresentation
    (graphPreSubmersivePresentation f v hWitness)

private theorem localized_graph_jacobian_is_unit [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    IsUnit (localizedGraphPrePresentation f v hWitness).jacobian := by
  rw [localizedGraphPrePresentation,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (graph_presentation_jacobian_is_unit f v hWitness).mul (graphLocalizationPresentation f v).jacobian_isUnit

private def localizedGraphSubmersivePresentation [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    Algebra.SubmersivePresentation (MvPolynomial τ R) (GraphJacobianLocalization f v)
      (Unit ⊕ Fin (Fintype.card σ)) (Unit ⊕ Fin (Fintype.card τ)) :=
  Algebra.SubmersivePresentation.reindex
    { toPreSubmersivePresentation := localizedGraphPrePresentation f v hWitness
      jacobian_isUnit := localized_graph_jacobian_is_unit f v hWitness }
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin σ).symm)
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin τ).symm)

theorem localized_graph_standard_smooth [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    Algebra.IsStandardSmooth (MvPolynomial τ R) (GraphJacobianLocalization f v) := by
  constructor
  exact ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    ⟨localizedGraphSubmersivePresentation f v hWitness⟩⟩

theorem localized_graph_standard_smooth_dim [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    Algebra.IsStandardSmoothOfRelativeDimension n (MvPolynomial τ R) (GraphJacobianLocalization f v) := by
  constructor
  refine ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    localizedGraphSubmersivePresentation f v hWitness, ?_⟩
  rw [Nat.card_eq_fintype_card (α := σ), Nat.card_eq_fintype_card (α := τ)] at hn
  have h1 : Nat.card (Unit ⊕ Fin (Fintype.card σ)) = 1 + Fintype.card σ := by
    rw [Nat.card_sum]
    simp
  have h2 : Nat.card (Unit ⊕ Fin (Fintype.card τ)) = 1 + Fintype.card τ := by
    rw [Nat.card_sum]
    simp
  show Nat.card (Unit ⊕ Fin (Fintype.card σ)) - Nat.card (Unit ⊕ Fin (Fintype.card τ)) = n
  rw [h1, h2]
  omega

theorem graph_map_standard_smooth [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    RingHom.IsStandardSmooth (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (GraphJacobianLocalization f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmooth _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)))
  rw [h]
  exact localized_graph_standard_smooth f v hWitness

theorem graph_map_standard_smooth_dim
    [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (GraphJacobianLocalization f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmoothOfRelativeDimension n _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)))
  rw [h]
  exact localized_graph_standard_smooth_dim f v hWitness n hn

end

end SchemeGeometry
