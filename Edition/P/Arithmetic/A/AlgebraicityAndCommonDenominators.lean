/- Reading edition
Uses the assumed search relations to establish algebraicity and polynomial
representability throughout the generated field, obtain common denominators, and identify
a transcendence basis under genericity.
-/

import P.Arithmetic.P.PolynomialRepresentationsWithDenominators

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateExistenceStep

open MvPolynomial V.SchemeSetting2

theorem map_aeval_int {σ B B' : Type} [CommRing B] [CommRing B'] [Algebra ℤ B] [Algebra ℤ B'] (φ : B →+* B')
    (v : σ → B) (P : MvPolynomial σ ℤ) : φ (aeval v P) = aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem coe_val_prefix_field (p : SearchProcedure2) (x : ℕ → prefixField N η) : ((p.val x : prefixField N η) : ℂ) = p.val fun k => (x k : ℂ) :=
  (val_comp_ring_hom4 (prefixField N η).val.toRingHom x p).symm

theorem coe_prepend_selected_generators (hT : ∀ i ∈ T, i < N) {i : ℕ} (hi : i < N) :
    (fun k => ((prepend (fieldGenerator N η i) (selectedGeneratorSequence N η T) k : prefixField N η) : ℂ)) = prepend (η i) (selectCoordinates T η) := by
  funext k
  cases k with
  | zero => exact coe_field_generator_of_lt N η hi
  | succ k => exact coe_selected_generator N η T hT k

theorem is_algebraic_field_generator (h : SignedPolynomialCorrectness) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure2} (hQ : HasCoordinateRelations N T Q η) {i : ℕ}
    (hi : i < N) : IsAlgebraic (selectedSubalgebra N η T) (fieldGenerator N η i) := by
  rcases hQ i hi with hiAux2 | ⟨h0, h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hiAux2
    have hm : fieldGenerator N η T[l] ∈ selectedSubalgebra N η T := Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : selectedSubalgebra N η T)
  obtain ⟨E, hE⟩ : ∃ E, E = (Q.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨_, rfl⟩
  have hVal2 : ∀ x : ℕ → prefixField N η, (Q.getD i []).val x = aeval x E := fun x => by
    rw [hE]; exact (h _ []).2.2.2.2.2.1 _ x
  have hValFormula : ∀ x : ℕ → prefixField N η, ((Q.getD i []).partialDerivative 0).val x = aeval x (pderiv 0 E) := fun x => by
    rw [derivative_val_eq_aeval_pderiv h, hE]
  let vA : ℕ → Polynomial (selectedSubalgebra N η T) := prepend Polynomial.X fun k => Polynomial.C ⟨selectedGeneratorSequence N η T k, selected_generator_mem_adjoin N η T k⟩
  let vK : ℕ → Polynomial (prefixField N η) := prepend Polynomial.X fun k => Polynomial.C (selectedGeneratorSequence N η T k)
  have hMapEq12 : Polynomial.map (algebraMap (selectedSubalgebra N η T) (prefixField N η)) (aeval vA E) = aeval vK E := by
    have : ⇑(Polynomial.mapRingHom (algebraMap (selectedSubalgebra N η T) (prefixField N η))) ∘ vA = vK := by
      funext k
      cases k with
      | zero => simp [vA, vK]
      | succ k => simp [vA, vK]
    rw [← Polynomial.coe_mapRingHom, map_aeval_int, this]
  have hRealization : ∀ z (P : MvPolynomial ℕ ℤ), Polynomial.eval z (aeval vK P) = aeval (prepend z (selectedGeneratorSequence N η T)) P := by
    intro z P
    have : ⇑(Polynomial.evalRingHom z) ∘ vK = prepend z (selectedGeneratorSequence N η T) := by
      funext k
      cases k <;> simp [vK]
    rw [← Polynomial.coe_evalRingHom, map_aeval_int, this]
  have hDerivative : Polynomial.derivative (aeval vK E) = aeval vK (pderiv 0 E) := by
    have := derivation_aeval_eq_sum_of_eq_zero_off (Polynomial.derivative' : Derivation (prefixField N η) _ _) vK {0} ?_ E
    · simpa [vK] using this
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [vK]
  have hK : aeval vK E ≠ 0 := by
    intro hAtZero
    have := congrArg (Polynomial.eval (fieldGenerator N η i)) (congrArg Polynomial.derivative hAtZero)
    rw [hDerivative, hRealization, Polynomial.derivative_zero, Polynomial.eval_zero, ← hValFormula] at this
    apply h1
    rw [← coe_prepend_selected_generators hT hi, ← coe_val_prefix_field, this, ZeroMemClass.coe_zero]
  have hp0 : aeval vA E ≠ 0 := fun hp => hK (by rw [← hMapEq12, hp, Polynomial.map_zero])
  have hRoot5 : (aeval vA E).eval₂ (algebraMap (selectedSubalgebra N η T) (prefixField N η)) (fieldGenerator N η i) = 0 := by
    rw [← Polynomial.eval_map, hMapEq12, hRealization, ← hVal2]
    have : (((Q.getD i []).val (prepend (fieldGenerator N η i) (selectedGeneratorSequence N η T)) : prefixField N η) : ℂ) = 0 := by
      rw [coe_val_prefix_field, coe_prepend_selected_generators hT hi]
      exact h0
    exact_mod_cast this
  exact ⟨aeval vA E, hp0, hRoot5⟩

theorem algebraic_and_degree_compatible (h : SignedPolynomialCorrectness) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure2} (hQ : HasCoordinateRelations N T Q η)
    (y : prefixField N η) : IsAlgebraic (selectedSubalgebra N η T) y ∧ Representable N η T y := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range fun i : Fin N => fieldGenerator N η i) := by
    rw [adjoin_field_generators_eq_top]
    exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨is_algebraic_field_generator h hT hQ i.2, ⟨1, by simp, representable_field_generator _ _⟩⟩
  | algebraMap q =>
    have hm : algebraMap ℚ (prefixField N η) q ∈ selectedSubalgebra N η T := Subalgebra.algebraMap_mem _ q
    exact ⟨isAlgebraic_algebraMap (⟨_, hm⟩ : selectedSubalgebra N η T), degree_compatible_of_mem_adjoin hm⟩
  | add y z _ _ hy hz => exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | inv y _ hy => exact ⟨IsAlgebraic.inv_iff.mpr hy.1, hy.2.inv_of_is_algebraic hy.1⟩
  | mul y z _ _ hy hz => exact ⟨hy.1.mul hz.1, hy.2.mul hz.2⟩

theorem is_transcendence_basis_of_generic (h : SignedPolynomialCorrectness) (hT : ∀ i ∈ T, i < N) (hgen : SelectedAlgebraicIndependent T η) {Q : List SearchProcedure2}
    (hQ : HasCoordinateRelations N T Q η) : IsTranscendenceBasis ℚ (selectedGenerator N η T) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨?_, ⟨fun y => (algebraic_and_degree_compatible h hT hQ y).1⟩⟩
  refine AlgebraicIndependent.of_comp (prefixField N η).val ?_
  have : ((prefixField N η).val ∘ selectedGenerator N η T) = fun l => η (T.get l) := by
    funext l
    exact coe_field_generator_of_lt N η (hT _ (List.get_mem T l))
  rw [this]
  exact hgen

theorem exists_common_denominator18 (h : SignedPolynomialCorrectness) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure2} (hQ : HasCoordinateRelations N T Q η) {k : ℕ}
    (y : Fin k → prefixField N η) : ∃ D : MvPolynomial ℕ ℤ, aeval (selectedGeneratorSequence N η T) D ≠ 0 ∧ ∀ j, RepresentableWithDenominator N η T D (y j) := by
  choose D hD hP using fun j => (algebraic_and_degree_compatible h hT hQ (y j)).2
  refine ⟨∏ j, D j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (hP j).mul_denominator (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i)

end ArithmeticCore.SearchHeights2.CertificateExistenceStep
