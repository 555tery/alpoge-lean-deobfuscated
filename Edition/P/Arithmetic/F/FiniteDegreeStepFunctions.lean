/- Reading edition
Develops functions on scaled points that are locally constant with cofinite vanishing,
showing closure under scaling and indicators, and assembles a volume excess statement from
first moment integrals.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.G.GaloisClosureOfFiniteSubextensions
import P.Arithmetic.S.ScaledPointComparability

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module

namespace FirstIntegralSteps

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem scaleParameter_eq_of_comparable3 (N : FiniteIntermediateField L t) {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    b.positiveOrderInf N = b'.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [← h w hw, he]⟩
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [h w hw, he]⟩

theorem mutuallyComparable_left_congr (N : FiniteIntermediateField L t) (c : NormalizedPlace L t) {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    NormalizedPlace.MutuallyComparable N c b ↔ NormalizedPlace.MutuallyComparable N c b' := by
  constructor
  · intro hc a ha
    rw [hc a ha, h a ha]
  · intro hc a ha
    rw [hc a ha, h a ha]

theorem hasFiniteDegreeSteps_smul {φ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (c : ℝ) : IsAdmissiblePlaceFunction (c • φ) := by
  obtain ⟨⟨N, h⟩, a, ha, hp⟩ := hφ
  exact ⟨⟨N, fun b b' hs => by simp [h b b' hs]⟩, a, ha, fun b hb => by simp [hp b hb]⟩

open Classical in
theorem hasFiniteDegreeSteps_indicator (hO : ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), AlmostEverywhereOnPlaces fun b' => ¬NormalizedPlace.MutuallyComparable N b b')
    (N : FiniteIntermediateField L t) (c : NormalizedPlace L t) :
    IsAdmissiblePlaceFunction fun b => if NormalizedPlace.MutuallyComparable N c b then c.positiveOrderInf N else 0 := by
  classical
  refine ⟨⟨N, fun b b' hs => ?_⟩, ?_⟩
  · simp only [propext (mutuallyComparable_left_congr N c hs)]
  · obtain ⟨a, ha, hp⟩ := hO N c
    exact ⟨a, ha, fun b hb => by simp [hp b hb]⟩

theorem firstMoment_steps_assembly (hA : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    (hI : IsPlaceAverage (mean2 (L := L) (t := t)))
    (hO : ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), AlmostEverywhereOnPlaces fun b' => ¬NormalizedPlace.MutuallyComparable N b b')
    (N : FiniteIntermediateField L t) (π : NormalizedPlace L t → Place5 L N.1) (hπ : IsPlaceProjection N π) (ψ : Place5 L N.1 →₀ ℝ) :
    IsAdmissiblePlaceFunction (fun b => ψ (π b) * b.positiveOrderInf N) ∧
      mean2 (fun b => ψ (π b) * b.positiveOrderInf N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1 := by
  classical
  obtain ⟨hsurj, hiff, -⟩ := hπ
  choose σ hσ using hsurj
  have hGrowthLe3 : ∀ b, NormalizedPlace.MutuallyComparable N (σ (π b)) b := fun b => (hiff _ _).mp (hσ (π b))
  let ι : Place5 L N.1 → NormalizedPlace L t → ℝ := fun P b => if NormalizedPlace.MutuallyComparable N (σ P) b then (σ P).positiveOrderInf N else 0
  have hι : ∀ P, IsAdmissiblePlaceFunction (ι P) := fun P => hasFiniteDegreeSteps_indicator hO N (σ P)
  have heq : (fun b => ψ (π b) * b.positiveOrderInf N) = ∑ P ∈ ψ.support, ψ P • ι P := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : π b ∈ ψ.support
    · rw [Finset.sum_eq_single (π b)]
      · simp [ι, hGrowthLe3 b, scaleParameter_eq_of_comparable3 N (hGrowthLe3 b)]
      · intro P _ hP
        have hn : ¬NormalizedPlace.MutuallyComparable N (σ P) b := fun hs => hP (by rw [← (hiff _ _).mpr hs, hσ P])
        simp [ι, hn]
      · exact fun h => absurd hb h
    · rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
      refine (Finset.sum_eq_zero fun P hP => ?_).symm
      have hn : ¬NormalizedPlace.MutuallyComparable N (σ P) b := fun hs => hb (by rw [← (hiff _ _).mpr hs, hσ P]; exact hP)
      simp [ι, hn]
  obtain ⟨hs, hm⟩ := hI.sum2 hA ψ.support (fun P => ψ P • ι P)
    fun P _ => hasFiniteDegreeSteps_smul (hι P) (ψ P)
  refine ⟨heq ▸ hs, ?_⟩
  rw [heq, hm, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hI.smul (ψ P) (ι P) (hι P), hI.place N (σ P), mul_one_div]

end FirstIntegralSteps

theorem place_sum_criterion : PlaceSumCriterion := by
  intro c hR hU hO hM L Ω _ _ _ t hb N π hπ ψ
  exact FirstIntegralSteps.firstMoment_steps_assembly (scaled_points_comparable c exists_finite_level hR hU L Ω t hb) (hM L Ω t hb) (hO L Ω t hb) N π hπ ψ

end ArithmeticCore.ValuedFunctionFields
