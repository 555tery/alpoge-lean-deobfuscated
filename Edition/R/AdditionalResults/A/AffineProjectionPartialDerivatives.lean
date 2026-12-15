/- Reading edition
Identifies pullback along the projection from affine (M+n)-space to M-space with variable
renaming, and shows that partial derivatives in the new variables commute with
substituting polynomial coefficients from the base.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.A.AffineSpaceCoordinateProducts
import R.AdditionalResults.A.AffineSpacePolynomialSubstitution
import R.AdditionalResults.A.AffineSpacePolynomialSections
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def inlRenameHom (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (ULift.{u} (Fin M)) k →+* MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k :=
  (MvPolynomial.rename
      (fun a : ULift.{u} (Fin M) =>
        (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n)))).toRingHom

theorem inlRenameHom_C (k : Type u) [Field k] (M n : ℕ) (c : k) :
    inlRenameHom k M n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [inlRenameHom]

theorem inlRenameHom_X (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    inlRenameHom k M n (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [inlRenameHom]

private theorem pderiv_inr_X_inl (k : Type u) [Field k] (M n : ℕ) (i : Fin n) (a : Fin M) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) = 0 := by
  classical
  simp [MvPolynomial.pderiv_X]

theorem pderiv_inr_inlRenameHom (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (inlRenameHom k M n p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i c
    simp [inlRenameHom_C]
  · rename_i q r hq hr
    simp [hq, hr]
  · rename_i q a hq
    obtain ⟨a⟩ := a
    rw [map_mul, inlRenameHom_X, MvPolynomial.pderiv_mul, hq, pderiv_inr_X_inl]
    simp

private theorem projection_appTop_structure (k : Type u) [Field k] (M n : ℕ)
    (y : Γ(Spec (CommRingCat.of k), ⊤)) :
    (affineSumLeftProjection k M n).appTop ((affineSpaceProjection k (ULift.{u} (Fin M))).appTop y) =
      (affineSpaceProjection k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
  have h2 : ((affineSumLeftProjection k M n) ≫ affineSpaceProjection k (ULift.{u} (Fin M))).appTop y
      = (affineSpaceProjection k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
    rw [left_projection_comp_structure]
  exact h2

private theorem projection_appTop_C (k : Type u) [Field k] (M n : ℕ) (c : k) :
    (affineSumLeftProjection k M n).appTop (polynomialSectionEquiv k (ULift.{u} (Fin M)) (MvPolynomial.C c)) =
      polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n)) (MvPolynomial.C c) := by
  rw [polynomial_section_equiv_C, polynomial_section_equiv_C, projection_appTop_structure]

private theorem projection_appTop_X (k : Type u) [Field k] (M n : ℕ)
    (a : ULift.{u} (Fin M)) :
    (affineSumLeftProjection k M n).appTop (polynomialSectionEquiv k (ULift.{u} (Fin M)) (MvPolynomial.X a)) =
      polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n))) := by
  obtain ⟨a⟩ := a
  simp

theorem projection_appTop_eq_inlRename (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    (polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
        ((affineSumLeftProjection k M n).appTop (polynomialSectionEquiv k (ULift.{u} (Fin M)) p)) =
      inlRenameHom k M n p := by
  have key :
      ((polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          ((((affineSumLeftProjection k M n).appTop).hom).comp
            ((polynomialSectionEquiv k (ULift.{u} (Fin M))).toRingHom))
        = inlRenameHom k M n := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show (polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((affineSumLeftProjection k M n).appTop
            (polynomialSectionEquiv k (ULift.{u} (Fin M)) (MvPolynomial.C c)))
          = inlRenameHom k M n (MvPolynomial.C c)
      rw [projection_appTop_C, RingEquiv.symm_apply_apply, inlRenameHom_C]
    · intro a
      show (polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((affineSumLeftProjection k M n).appTop
            (polynomialSectionEquiv k (ULift.{u} (Fin M)) (MvPolynomial.X a)))
          = inlRenameHom k M n (MvPolynomial.X a)
      rw [projection_appTop_X, RingEquiv.symm_apply_apply]
      simp [inlRenameHom]
  exact RingHom.congr_fun key p

theorem polynomialSectionEquiv_symm_comp_subst (k : Type u) [Field k] (M n : ℕ) :
    ((polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp (substRingHom k M n) =
      MvPolynomial.eval₂Hom
        ((inlRenameHom k M n).comp ((polynomialSectionEquiv k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    have h := projection_appTop_eq_inlRename k M n
      ((polynomialSectionEquiv k (ULift.{u} (Fin M))).symm t)
    simp only [RingEquiv.apply_symm_apply] at h
    simpa using h
  · intro i
    simp

theorem polynomialSectionEquiv_symm_subst (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤)) :
    (polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm (substRingHom k M n p) =
      MvPolynomial.eval₂
        ((inlRenameHom k M n).comp ((polynomialSectionEquiv k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) p :=
  RingHom.congr_fun (polynomialSectionEquiv_symm_comp_subst k M n) p

private theorem pderiv_inr_eval2 (k : Type u) [Field k] (M n : ℕ)
    (f : Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
      MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) (i : Fin n)
    (hf : ∀ t, MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) (f t) = 0)
    (p : MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.eval₂ f
          (fun j : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) p) =
      MvPolynomial.eval₂ f
        (fun j : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)))
        (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i t
    rw [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
    exact hf t
  · rename_i q r hq hr
    simp [MvPolynomial.eval₂_add, hq, hr]
  · rename_i q j hq
    have hX : MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) =
        MvPolynomial.eval₂ f
          (fun l : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr l) : ULift.{u} (Fin M ⊕ Fin n)))
          (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      by_cases h : i = j
      · subst h
        simp
      · simp [MvPolynomial.pderiv_X, h]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, hq, hX]

theorem pderiv_inr_subst_comm (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        ((polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm (substRingHom k M n p)) =
      (polynomialSectionEquiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
        (substRingHom k M n (MvPolynomial.pderiv i p)) := by
  rw [polynomialSectionEquiv_symm_subst, polynomialSectionEquiv_symm_subst]
  refine pderiv_inr_eval2 k M n
    ((inlRenameHom k M n).comp ((polynomialSectionEquiv k (ULift.{u} (Fin M))).symm.toRingHom)) i ?_ p
  intro t
  rw [RingHom.comp_apply]
  exact pderiv_inr_inlRenameHom k M n i _

end SchemeGeometry

end
