/- Reading edition
Computes the lifted log-form values at normalized points, giving the original values for
old indices and expressions of the form den·D(num) for new indices, with multiplicative
coordinate relations.
-/

module
public import P.Consequences.L.LiftedLogFormsStructure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem liftedLambda_eq_empty {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {j : Fin (dim S r + 1)}
    (h : liftedLambda (S := S) Λ j = ∅) : ((leadingCoefficientSpace S r).symm j).2 = none ∧
        Λ ((leadingCoefficientSpace S r).symm j).1 = ∅ := by
  constructor
  · by_contra hNonzero
    have : j ∈ liftedLambda (S := S) Λ j := by simp [liftedLambda, hNonzero]
    simp [h] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have : leadingCoefficientSpace S r (l, ((leadingCoefficientSpace S r).symm j).2) ∈ liftedLambda (S :=
        S) Λ j := by simp [liftedLambda, hl]
    simp [h] at this

variable {L : Type} [Field L] [Algebra k L]

theorem liftedValue_inl (ω : importedLogForms ρ) (a : Fin ω.g) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (leadingCoefficientSpace S r (o, none)) = 1) (D : L → L) :
    (liftedForms S ω).value2 (coeffIndexEquiv S ω.g (.inl a)) (leadingCoefficientSpace S r (o, none)) x D =
      ω.value2 a o (fun l => x (leadingCoefficientSpace S r (l, none))) D := by
  simp only [importedLogForms.value2, liftedForms, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (leadingCoefficientSpace S r)]
  simp only [Equiv.symm_apply_apply, liftedCoeff, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single none]
  · simp [Y, hx, aeval_rename, Function.comp_def]
  · intro κ _ hκ
    simp [hκ]
  · simp

theorem liftedValue_inr (ω : importedLogForms ρ) (s : S) (j : Fin 2) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (leadingCoefficientSpace S r (o, none)) = 1) (D : Derivation k L L) :
    (liftedForms S ω).value2 (coeffIndexEquiv S ω.g (.inr (s, j))) (leadingCoefficientSpace S r (o, none)) x D =
      x (leadingCoefficientSpace S r (o, den s j)) * D (x (leadingCoefficientSpace S r (o, valueOrComplementIndex s j))) := by
  simp only [importedLogForms.value2, liftedForms, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (leadingCoefficientSpace S r)]
  simp only [Equiv.symm_apply_apply]
  have hNonzero : ((o, none) : Fin (r + 1) × ExtendedCoeffIndex S) ≠ (o, valueOrComplementIndex s j) := by simp [valueOrComplementIndex]
  rw [Fintype.sum_eq_add (o, none) (o, valueOrComplementIndex s j) hNonzero]
  · have h1 : (valueOrComplementIndex s j : ExtendedCoeffIndex S) ≠ none := by simp [valueOrComplementIndex]
    simp [unitCoordCoeff, Y, hx, h1]
  · rintro p ⟨h1, h2⟩
    simp [unitCoordCoeff, h1, h2]

variable {x : Fin (dim S r + 1) → L} (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

theorem coord_eq_mul_base {o : Fin (r + 1)} (ho : x (leadingCoefficientSpace S r (o, none)) = 1) (l :
    Fin (r + 1)) (κ : ExtendedCoeffIndex S) :
    x (leadingCoefficientSpace S r (l, κ)) = x (leadingCoefficientSpace S r (l, none)) * x (leadingCoefficientSpace S r (o, κ)) := by
  have h := hx (.inl ((l, κ), (o, none)))
  simp only [eqns, Y, map_sub, map_mul, aeval_X, ho] at h
  linear_combination h

theorem unit_coordinate_relations (l : Fin (r + 1)) (s : S) :
    x (leadingCoefficientSpace S r (l, some (s, 0))) * x (leadingCoefficientSpace S r (l, some (s, 1))) =
        x (leadingCoefficientSpace S r (l, none)) ^ 2 ∧
    x (leadingCoefficientSpace S r (l, some (s, 2))) + x (leadingCoefficientSpace S r (l, some (s, 0))) =
        x (leadingCoefficientSpace S r (l, none)) ∧
    x (leadingCoefficientSpace S r (l, some (s, 2))) * x (leadingCoefficientSpace S r (l, some (s, 3))) =
        x (leadingCoefficientSpace S r (l, none)) ^ 2 := by
  have h0 := hx (.inr (.inr (l, s, 0)))
  have h1 := hx (.inr (.inr (l, s, 1)))
  have h2 := hx (.inr (.inr (l, s, 2)))
  simp [eqns, inverseComplementRelation, Y] at h0 h1 h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

end ArithmeticResults.LogCotangent2.heightBoundTransfer
