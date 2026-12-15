/- Reading edition
Transfers smoothness along a scalar tower when an algebra homomorphism sends a basis to a
linearly independent spanning family over the larger ring.
-/

import Mathlib

namespace ArithmeticCore.MilnorWood2.StepBounds.Divisor2.SmoothBasisBaseChange

open Module
open scoped TensorProduct

theorem smooth_of_mapped_basis {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] {κ : Type}
    (b : Basis κ R S) (φ : S →ₐ[R] S') (hli : LinearIndependent R' (φ ∘ b))
    (hSpan45 : Submodule.span R' (Set.range (φ ∘ b)) = ⊤) [Algebra.Smooth R S] : Algebra.Smooth R' S' := by
  let ψ : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S') φ (fun _ _ => Commute.all _ _)
  let b' : Basis κ R' S' := Basis.mk hli (hSpan45 ▸ le_rfl)
  let tagInput : Basis κ R' (R' ⊗[R] S) := Algebra.TensorProduct.basis R' b
  have hψ : ∀ i, ψ (tagInput i) = b' i := by
    intro i
    simp [ψ, tagInput, b', Algebra.TensorProduct.basis_apply]
  have hLin2 : ψ.toLinearMap = (tagInput.equiv b' (Equiv.refl κ)).toLinearMap :=
    tagInput.ext fun i => by simp [hψ]
  have hbij : Function.Bijective ψ := by
    have h : (ψ : R' ⊗[R] S → S') = tagInput.equiv b' (Equiv.refl κ) := by
      funext x
      exact LinearMap.congr_fun hLin2 x
    rw [h]
    exact (tagInput.equiv b' (Equiv.refl κ)).bijective
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective ψ hbij)

end ArithmeticCore.MilnorWood2.StepBounds.Divisor2.SmoothBasisBaseChange
