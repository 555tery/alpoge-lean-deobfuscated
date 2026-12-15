/- Reading edition
Characterizes vanishing at every point of a set on a curve by small valuation in the
associated valuation rings, and assembles a rational reduction result from many inputs.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace rational_reduction_assembly

theorem vanishes_on_set_iff_valuations (b : CurveArithmeticPrerequisites) (hWitness : LocalCharacterization) {F : Type} [Field F] (C : SmoothCurveData F)
    (Δ : Set C.X) (f : C.field) :
    (∀ y ∈ Δ, VanishesAt2 y f) ↔ ∀ Q ∈ valuationRingsAt Δ, Q.valuation f < 1 := by
  obtain ⟨-, e, he⟩ := b.hKernelInput F C
  constructor
  · rintro h Q ⟨y, hy, hQ⟩
    exact ((hWitness F C y Q hQ).1 f).1 (h y hy)
  · intro h y hy
    exact ((hWitness F C y (e y).1 (he y).1).1 f).2 (h _ ⟨y, hy, (he y).1⟩)

end rational_reduction_assembly

theorem rational_reduction_assembly : AuxiliaryDataOfModelComparisons := by
  intro b hDiscr3 hPairing2 hCardIter hGap3 hWitness hSpread hRankLe6 F _ _ P w O hO
  obtain ⟨hF3, -, hgen, -⟩ := b.words' F P.C
  refine ⟨fun j I hg hj hI => ?_, fun u f hP => ?_⟩
  · have hIdealLe3 : ∀ f (a : regularOff2 j), j f = a.1 →
        (a ∈ I ↔ ∀ Q ∈ valuationRingsAt (P.Δ : Set P.C.X), Q.valuation f < 1) := by
      intro f a hfa2
      rw [hI f a hfa2]
      exact rational_reduction_assembly.vanishes_on_set_iff_valuations b hWitness P.C _ f
    constructor
    · intro hG
      exact hDiscr3 F P.C.field P.C.genus2 w O j hO hgen hj.1 _ I hIdealLe3 (hSpread F P w O j hO hj hG)
    · intro hD
      exact hRankLe6 F P w O j hO hj (hPairing2 F P.C.field P.C.genus2 w O j hO hgen hj.1 hg _ I hIdealLe3 hD)
  · obtain ⟨hu, huSpec, hMon, hDivEq2⟩ := hP
    obtain ⟨j, hj⟩ := (b.hSectionAux3 F P.C).1 P.x
    have hValEq : (j u).order < 0 := by
      by_contra h
      exact huSpec ((hj.2 u).1 (not_lt.1 h))
    have hStepError : Transcendental F u := by
      intro halg
      obtain ⟨c, hc⟩ := hF3.2 u halg
      apply huSpec
      rw [← hc]
      refine (hj.2 _).1 ?_
      rw [AlgHom.commutes]
      have hC : (algebraMap F (LaurentSeries F)) c = HahnSeries.C c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rw [hC, HahnSeries.order_C]
    have h0 : HasRiemannRochGenus F P.C.field 0 := ((hCardIter F P.C.field).1 u hStepError hu).1
    have hg0 : P.C.genus2 = 0 := by
      have e1 := ((b.hArithmeticData2 F P.C.field).1 _).1 hgen
      have e2 := ((b.hArithmeticData2 F P.C.field).1 _).1 h0
      exact e1.2.symm.trans e2.2
    have hDiv4 : ∀ p : Polynomial F, f ∣ p ↔
        ∀ Q ∈ valuationRingsAt (P.Δ : Set P.C.X), Q.valuation (Polynomial.aeval u p) < 1 := fun p =>
      (hDivEq2 p).trans (rational_reduction_assembly.vanishes_on_set_iff_valuations b hWitness P.C _ _)
    rw [← hGap3 F P.C.field P.C.genus2 w O j hO hgen hj.1 hg0 _ u f hu hValEq hMon hDiv4]
    exact ⟨hSpread F P w O j hO hj, hRankLe6 F P w O j hO hj⟩

end ArithmeticCore.SmoothCurveData
