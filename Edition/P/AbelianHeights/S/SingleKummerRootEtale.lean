/- Reading edition
Proves that adjoining a k-th root w of a unit u, with k invertible over an integrally
closed domain, gives an étale algebra since w is integral with separable minimal
polynomial.
-/

module
public import P.AbelianHeights.T.ThetaLevelStructureHypotheses

public section

namespace ArithmeticCore.AbelianHeights2

open Polynomial

private theorem isIntegral_separable_of_unit_root {A B : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] {w : B} {u : A} {k : ℕ}
    (hinj : Function.Injective (algebraMap A B)) (hk : IsUnit (k : A)) (hu : IsUnit u)
    (hw : algebraMap A B u = w ^ k) : IsIntegral A w ∧ (minpoly A w).Separable := by
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hAevalZero : aeval w (X ^ k - C u) = 0 := by simp [hw]
  have hint : IsIntegral A w :=
    ⟨X ^ k - C u, monic_X_pow_sub_C u hKNeZero, by rwa [aeval_def] at hAevalZero⟩
  refine ⟨hint, ?_⟩
  have hsep : (X ^ k - C (hu.unit : A)).Separable := separable_X_pow_sub_C_unit hu.unit hk
  rw [IsUnit.unit_spec] at hsep
  exact hsep.of_dvd (minpoly.isIntegrallyClosed_dvd hint hAevalZero)

theorem kummer_single_etale_holds : kummerSingleEtale := by
  intro A B _ _ _ _ _ _ w u k hinj hk hu hw hadj
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  obtain ⟨hint, a, b, hab⟩ := isIntegral_separable_of_unit_root hinj hk hu hw
  let P : StandardEtalePair A :=
    ⟨minpoly A w, minpoly.monic hint, 1, ⟨b, a, 0, by rw [pow_zero, ← hab]; ring⟩⟩
  let e₁ : AdjoinRoot (minpoly A w) ≃ₐ[A] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    (IsLocalization.atUnit _ _ (AdjoinRoot.mk P.f P.g) (by simp [P])).restrictScalars A
  let e₂ : (Algebra.adjoin A {w} : Subalgebra A B) ≃ₐ[A] B :=
    (Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv
  exact Algebra.Etale.of_equiv
    (P.equivAwayAdjoinRoot.trans (e₁.symm.trans ((minpoly.equivAdjoin hint).trans e₂)))

end ArithmeticCore.AbelianHeights2
