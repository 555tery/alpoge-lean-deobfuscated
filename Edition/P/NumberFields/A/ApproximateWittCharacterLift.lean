/- Reading edition
Combines representation factorization, bounded prefix cancellation, tail evaluation, and
refactorization estimates to construct a character lift with a correction of bounded
degree and a high-degree error.
-/

import P.NumberFields.W.WittCharacterDualityCriteria

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies MvPolynomial

namespace ApproximateCharacterLift

variable {p : ℕ} [Fact p.Prime]

theorem iterate_witt_frobenius_int_cast {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    iterateWittFrobenius p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem representation_val_integer_point {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : WittMultiIndex (slotLengths dep) →₀ E} {f : A →ₐ[K] E} {n : CoordIndex dep → ℕ → A} {M : ℕ}
    (h : ∀ x : CoordinateFamily p (CoordIndex dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A) (iterateWittFrobenius p i (x β))) (n β i)))
    (z : CoordIndex dep → ℤ) :
    val t (integerWittPoint p K z) = f (∏ β, ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [integerWittPoint, iterate_witt_frobenius_int_cast, map_intCast]

theorem aeval_witt_character_polynomial {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : CoordinateFamily p ι K) :
    aeval (fun β : CoordIndex dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (wittCharacterProduct dep c K y) =
      ∏ β : CoordIndex dep, wittCharacterSeries c (dep β.1.1)
        (WittVector.map (algebraMap K A) (iterateWittFrobenius p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [wittCharacterProduct, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, map_witt_character_series, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end ApproximateCharacterLift

open ApproximateCharacterLift in
theorem approximate_character_lift (h1 : WittRepresentationFactorization) (h2 : NegativePrefixDegreeBound) (h3 : PrefixCancellation) (h4 : TailPolynomialEvaluation) (h5 : RefactorizationErrorBound) :
    ApproximateCharacterLift := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht hSpec
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hLast⟩ := ht.exists_universal_realization
  obtain ⟨n, M, h, hM, hBound⟩ := h1 p dep c K A E D t ht f T hc hSpec hf hT hcoeff hLast
  obtain ⟨M', ν, g⟩ := h.exists_refactorization hc
  refine ⟨_, _, lift_of_digit_factorization hc h g hM (representation_val_integer_point hBound), fun x y hxy => ?_⟩
  have hR : IsAdditiveRelation fun u w : CoordIndex dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, negativePrefixProduct c D n β (x β)), (mem_pullbackFiltration_iff ht).1 ?_, ?_⟩
  · have := (weightedColumnBlocks ht f).prod_mem2 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => negativePrefixProduct c D n β (x β)) fun β _ => (weightedColumnBlocks ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (weightedColumnBlocks ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : CoordIndex dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, aeval_witt_character_polynomial, hBound, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (weightedColumnBlocks ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (weightedColumnBlocks ht f) D n h hc y x hxy, ← map_sub]
    exact (mem_pullbackFiltration_iff ht).1 (h5 p dep c K A (weightedColumnBlocks ht f) D n M' ν g h hc y)

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
