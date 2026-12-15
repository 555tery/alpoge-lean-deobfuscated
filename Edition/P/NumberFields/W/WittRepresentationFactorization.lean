/- Reading edition
Uses branch evaluation and compatibility of Frobenius with ring maps to factor bounded
Witt representation values into finite products of character series.
-/

import P.NumberFields.W.WittCharacterDualityCriteria

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
  AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies MvPolynomial

namespace WittRepresentationFactorization

theorem map_frobenius {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem map_iterate_frobenius2 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (iterateWittFrobenius p i ξ) = iterateWittFrobenius p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [iterateWittFrobenius, Function.iterate_succ_apply] at ih ⊢
    rw [ih, map_frobenius]

end WittRepresentationFactorization

theorem witt_representation_factorization (h : BranchSelectorEvaluation) : WittRepresentationFactorization := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc hAuxInput hf hT hcoeff hFinalInput
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : CoordIndex dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.exists_restricted_action hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hAuxInput I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : coeffSpan p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (mem_pullbackFiltration_iff ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : gradedPiece p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hAuxInput I β hI
    rw [map_zero]
    exact hb ((mem_pullbackFiltration_iff ht).1 hx)
  · rw [← hFinalInput x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (slotLengths dep) c A (natCast_eq_zero_of_charP K) (CoordinateFamily.map (algebraMap K A) x) β i (n β i), WittRepresentationFactorization.map_iterate_frobenius2]
    rfl

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
