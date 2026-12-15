/- Reading edition
Combines bounded polynomial relations with an implicit derivative height bound to place a
tuple of roots in a number field of controlled degree and logarithmic height.
-/

module
public import P.Consequences.C.CoordinateHeightsOverNumberFields
public import P.Consequences.D.DegreeBoundForFiniteAdjunctions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

namespace AlgebraicDependenceBound2

theorem exists_annihilator_of_bounded_relation {F E : Type} [Field F] [Field E] [Algebra F E] (F₁ : IntermediateField F E) {κ : Type}
    (t : κ → F₁) {scaleMatReal : ℕ} (x : E) (R : Polynomial (MvPolynomial κ ℤ)) (hRb : UnivariateCoefficientBound scaleMatReal R)
    (hRBound2 : ∃ k, aeval t (R.coeff k) ≠ 0) (hBezout2 : R.eval₂ (aeval fun q => (t q : E)).toRingHom x = 0) :
    ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ scaleMatReal ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨k, hk⟩ := hRBound2
  refine ⟨R.map (aeval t).toRingHom, fun h0 => hk ?_, Polynomial.natDegree_map_le.trans hRb.1, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) h0
    simpa [Polynomial.coeff_map] using h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F₁ E).comp (aeval (R := ℤ) t).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show algebraMap F₁ E (aeval t p) = aeval (fun q => (t q : E)) p
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e1]
    exact hBezout2

end AlgebraicDependenceBound2

theorem exists_number_field_degree_height_le {G : ℕ → ℕ} (hBalance : Lang2.ImplicitDerivativeHeightBound G)
    {F E : Type} [Field F] [NumberField F] [Field E]
    [Algebra F E] (F₁ : IntermediateField F E) [NumberField F₁] {κ : Type} [Fintype κ] (t : κ → F₁) {r scaleMatReal : ℕ}
    (e : Fin (r + 1) → E) (R : Fin (r + 1) → Polynomial (MvPolynomial κ ℤ)) (hRb : ∀ l, UnivariateCoefficientBound scaleMatReal (R l))
    (hRBound2 : ∀ l, ∃ k, aeval t ((R l).coeff k) ≠ 0)
    (hBezout2 : ∀ l, (R l).eval₂ (aeval fun q => (t q : E)).toRingHom (e l) = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y : Fin (r + 1) → F'), (∀ l, (y l : E) = e l) ∧
      finrank F F' ≤ finrank F F₁ * scaleMatReal ^ (r + 1) ∧
      logHeight y ≤ finrank ℚ F' * ((r + 1) * (G scaleMatReal * (1 + ∑ q, StatementData.ht (t q)))) := by
  classical
  obtain ⟨F', hF', hle, hmem, hdeg⟩ := exists_extension_finrank_le_prod F₁ e (fun _ => scaleMatReal) fun l =>
    AlgebraicDependenceBound2.exists_annihilator_of_bounded_relation F₁ t (e l) (R l) (hRb l) (hRBound2 l) (hBezout2 l)
  have := hF'
  let _ : Algebra F₁ F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let y : Fin (r + 1) → F' := fun l => ⟨e l, hmem l⟩
  let w : κ → F' := fun q => algebraMap F₁ F' (t q)
  have hw : ∀ c : MvPolynomial κ ℤ, aeval w c = algebraMap F₁ F' (aeval t c) := fun c =>
    aeval_algebraMap_apply _ _ _
  have hHeight : ∀ l, StatementData.ht (y l) ≤ G scaleMatReal * (1 + ∑ q, StatementData.ht (t q)) := by
    intro l
    have h := hBalance scaleMatReal F' κ w (y l) (R l) (hRb l) ?_ ?_
    · simpa only [w, CosetListReduction.ht_algebra_map] using h
    · obtain ⟨k, hk⟩ := hRBound2 l
      exact ⟨k, by rw [hw]; exact (map_ne_zero _).2 hk⟩
    · apply (algebraMap F' E).injective
      rw [Polynomial.hom_eval₂, map_zero]
      have e1 : (algebraMap F' E).comp (aeval (R := ℤ) w).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' E (aeval w p) = aeval (fun q => (t q : E)) p
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e1]
      exact hBezout2 l
  refine ⟨F', hF', y, fun l => rfl, ?_, ?_⟩
  · simpa [Finset.prod_const] using hdeg
  · calc logHeight y ≤ finrank ℚ F' * ∑ l, StatementData.ht (y l) := CosetListReduction.log_height_le_degree_mul_sum_ht y
      _ ≤ finrank ℚ F' * ((r + 1) * (G scaleMatReal * (1 + ∑ q, StatementData.ht (t q)))) := by
        gcongr
        calc ∑ l, StatementData.ht (y l) ≤ ∑ _l : Fin (r + 1), (G scaleMatReal * (1 + ∑ q, StatementData.ht (t q)) : ℝ) :=
              Finset.sum_le_sum fun l _ => hHeight l
          _ = _ := by simp

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
