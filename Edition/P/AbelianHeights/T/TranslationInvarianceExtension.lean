/- Reading edition
Encodes translation along a direction as a polynomial in one parameter, then uses
polynomial identity over infinite fields to extend invariance under scalar translations to
arbitrary ring translations.
-/

module

public import P.AbelianHeights.D.DeterminantMinorAndFrameStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

private noncomputable def translationLine {σ T : Type} [CommRing T] (P : MvPolynomial σ T)
    (a : σ → T) : MvPolynomial Unit (MvPolynomial σ T) :=
  eval₂ (C.comp C) (fun i => C (X i) + X () * C (C (a i))) P

private lemma hom_translationLine {σ T S : Type} [CommRing T] [CommRing S] (P : MvPolynomial σ T)
    (a : σ → T) (φ : MvPolynomial Unit (MvPolynomial σ T) →+* S) :
    φ (translationLine P a) =
      eval₂ ((φ.comp C).comp C) (fun i => φ (C (X i)) + φ (X ()) * φ (C (C (a i)))) P := by
  rw [translationLine, eval₂_comp_left]
  congr 1
  funext i
  simp

theorem translation_expansion_from_identity : TranslationInvarianceReduction := by
  intro hFun k T σ _ _ _ _ P a hP S _ x t z
  have key : translationLine P a = C P := by
    refine hFun k (MvPolynomial σ T) Unit _ _ fun w => ?_
    have hC : (eval fun i => algebraMap k (MvPolynomial σ T) (w i)).comp C = RingHom.id _ :=
      RingHom.ext fun _ => eval_C _
    have hw := hP (w ())
    rw [aeval_def, algebraMap_eq] at hw
    rw [hom_translationLine, eval_C, hC, RingHom.id_comp]
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_apply] using hw
  have h := congrArg (eval₂Hom (eval₂Hom x t) fun _ => z) key
  rw [hom_translationLine] at h
  simpa using h

end ArithmeticCore.AbelianHeights2.SlotRelation
