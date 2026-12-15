/- Reading edition
Defines finiteness of points on a projective variety outside suitable homogeneous prime
subvarieties, and proves it from density and infinite subset component extraction inputs.
-/

import P.Hyperbolicity.F.FinitenessStatementsForProjectiveSets

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

def finiteOffSpecialSubvarieties : Prop := ∀ (F : Type) [Field F] [CharZero F] (X : ImportedProjVariety F), (⊤ : IntermediateField ℚ F).FG →
  {x : Projectivization F (Fin (X.M + 1) → F) | X.IsPoint2 x.rep ∧ ¬ ∃ (I : Ideal (MvPolynomial (Fin (X.M + 1)) F))
    (_ : I.IsPrime) (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) (hr : ∃ b, MvPolynomial.X b ∉ I) (n : ℕ),
      X.ideal ≤ I ∧ (∀ p ∈ I, aeval x.rep p = 0) ∧ 0 < n ∧ HasTrdeg2 F (ImportedProjVariety.mk X.M I hI hr).functionField2 n ∧
        ImportedLogarithmicSpecialAck.NoIndependentRegularPowers F (ImportedProjVariety.mk X.M I hI hr).functionField2}.Finite

theorem finite_off_special_of_components (dense : ImportedLogarithmicSpecialAck.FinitelyGeneratedDensityObstruction) (component : InfiniteProjectiveSubsetExtraction) : finiteOffSpecialSubvarieties := by
  intro F _ _ X hF
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, hVSpec, hQ, hg⟩ := component F X.M _ hinf
  obtain ⟨M, I, hI, hr⟩ := V
  obtain rfl : M = X.M := hM
  have hiff : ∀ (g : MvPolynomial (Fin (X.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ I) := by
    intro g e he
    simpa using (hg g e he).1
  have hQRoots : ∀ x ∈ Q, ∀ p ∈ I, aeval x.rep p = 0 := by
    intro x hx p hp
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      (hiff _ d (homogeneousComponent_isHomogeneous d p)).2 (hI p hp d) x hx
  have hle : X.ideal ≤ I := by
    intro p hp
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => (hiff _ d (homogeneousComponent_isHomogeneous d p)).1
      fun x hx => (hQ hx).1.2 _ (X.homogeneous p hp d)
  obtain ⟨x, hx⟩ := (hg 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  refine (hQ hx).2 ⟨I, inferInstance, hI, hr, n, hle, hQRoots x hx, hn, hVSpec, dense F _ F hF ?_⟩
  rintro ⟨G, e, he, hG, hz⟩
  exact hG ((hiff G e he).1 fun y hy => hz y.rep ⟨y.rep_nonzero, hQRoots y hy⟩)

end ArithmeticCore.Hyperbolic2
