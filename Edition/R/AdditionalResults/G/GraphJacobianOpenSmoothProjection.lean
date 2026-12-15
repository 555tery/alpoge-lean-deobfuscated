/- Reading edition
Identifies the Jacobian localization of a polynomial graph with a basic open subscheme and
proves smoothness of its projection with the expected relative dimension.
-/

import Mathlib
import R.AdditionalResults.P.PolynomialGraphPresentationAndJacobian
import R.AdditionalResults.J.JacobianMinorGraphLocalizationSmoothness

universe u

namespace SchemeGeometry

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem graphJacobian_projection_smooth [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.IsStandardSmooth (MvPolynomial τ R) (GraphJacobianLocalization f v) :=
    localized_graph_standard_smooth f v hWitness
  show @Algebra.Smooth _ _ _ _ (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)).toAlgebra
  have h : (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)).toAlgebra =
      (inferInstance : Algebra (MvPolynomial τ R) (GraphJacobianLocalization f v)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h]
  refine ⟨?_, ?_⟩ <;> infer_instance

theorem graphJacobian_projection_smooth_dim [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (graph_map_standard_smooth_dim f v hWitness n hn)

theorem graphJacobian_isOpenImmersion
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v)))) := by
  have : IsLocalization.Away (graphJacobianMinor f v) (GraphJacobianLocalization f v) := inferInstance
  exact IsOpenImmersion.of_isLocalization (graphJacobianMinor f v) ..

instance instGraphJacobianOpenImmersion
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v)))) :=
  graphJacobian_isOpenImmersion f v

theorem graphJacobian_range_eq_basicOpen
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Set.range ⇑(Spec.map
        (CommRingCat.ofHom (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v)))).base =
      (PrimeSpectrum.basicOpen (graphJacobianMinor f v) : Set (PrimeSpectrum (PolynomialGraphAlgebra f))) := by
  have h := PrimeSpectrum.localization_away_comap_range (R := PolynomialGraphAlgebra f)
    (GraphJacobianLocalization f v) (graphJacobianMinor f v)
  exact h

theorem graphJacobian_opensRange
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (Spec.map
        (CommRingCat.ofHom (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v)))).opensRange =
      PrimeSpectrum.basicOpen (graphJacobianMinor f v) := by
  apply TopologicalSpace.Opens.ext
  exact graphJacobian_range_eq_basicOpen f v

theorem graphJacobian_algebraMap_comp
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v)) =
      (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v)).comp
        (algebraMap (MvPolynomial τ R) (PolynomialGraphAlgebra f)) :=
  IsScalarTower.algebraMap_eq (MvPolynomial τ R) (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v)

theorem graphJacobian_projection_factor
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphJacobianLocalization f v))) =
      Spec.map (CommRingCat.ofHom (algebraMap (PolynomialGraphAlgebra f) (GraphJacobianLocalization f v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (PolynomialGraphAlgebra f))) := by
  rw [graphJacobian_algebraMap_comp f v, CommRingCat.ofHom_comp, Spec.map_comp]

end SchemeGeometry
