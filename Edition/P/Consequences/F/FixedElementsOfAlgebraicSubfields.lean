/- Reading edition
Shows that an element of an algebraic extension of complex subfields belongs to the base
field if every embedding fixing the base fixes it.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticResults



theorem mem_base_of_fixed_by_embeddings (F E : Subfield ℂ) (hFE : F ≤ E)
    (halg : ∀ z ∈ E, ∃ P : Polynomial ℂ, P ≠ 0 ∧ (∀ i, P.coeff i ∈ F) ∧ P.eval z = 0)
    (y : ℂ) (hy : y ∈ E)
    (h : ∀ s : E →+* ℂ, (∀ x (hx : x ∈ F), s ⟨x, hFE hx⟩ = x) → s ⟨y, hy⟩ = y) : y ∈ F := by
  classical
  let E' : IntermediateField F ℂ :=
    { E with algebraMap_mem' := fun x => hFE x.2 }
  have hCoeffMem18 : ∀ x : ℂ, x ∈ (algebraMap F ℂ).range ↔ x ∈ F := fun x =>
    ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hAlgebraic22 : ∀ z ∈ E, IsAlgebraic F z := by
    intro z hz
    obtain ⟨P, hP0, hPAux2, hPz⟩ := halg z hz
    obtain ⟨Q, hQ⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap F ℂ) P).2
      (fun n => (hCoeffMem18 _).2 (hPAux2 n))
    refine ⟨Q, ?_, ?_⟩
    · rintro rfl
      exact hP0 (by simpa using hQ.symm)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.coe_mapRingHom, hQ, hPz]
  have : Algebra.IsAlgebraic F E' :=
    ⟨fun z => IntermediateField.isAlgebraic_iff.2 (hAlgebraic22 z.1 z.2)⟩
  by_contra point_count_hypotheses_is_formula
  have hint : IsIntegral F y := (hAlgebraic22 y hy).isIntegral
  have h2 : 2 ≤ (minpoly F y).natDegree :=
    (minpoly.two_le_natDegree_iff hint).2 (fun h' => point_count_hypotheses_is_formula ((hCoeffMem18 y).1 h'))
  have hsep : (minpoly F y).Separable := (minpoly.irreducible hint).separable
  have hcard : Fintype.card ((minpoly F y).rootSet ℂ) = (minpoly F y).natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hyRoot : y ∈ (minpoly F y).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hint, minpoly.aeval F y⟩
  obtain ⟨y', hyPrimeNe⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly F y).rootSet ℂ)
    (by rw [hcard]; omega) ⟨y, hyRoot⟩
  have hMin2 : minpoly F (⟨y, hy⟩ : E') = minpoly F y :=
    (minpoly.algebraMap_eq (algebraMap E' ℂ).injective _).symm
  obtain ⟨ψ, hψ⟩ : (y' : ℂ) ∈ Set.range fun ψ : E' →ₐ[F] ℂ => ψ ⟨y, hy⟩ := by
    rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly, hMin2]
    exact y'.2
  let s : E →+* ℂ :=
    { toFun := fun z => ψ ⟨z.1, z.2⟩
      map_one' := ψ.map_one
      map_mul' := fun a b => ψ.map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := ψ.map_zero
      map_add' := fun a b => ψ.map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  have hfix : ∀ x (hx : x ∈ F), s ⟨x, hFE hx⟩ = x := fun x hx => ψ.commutes ⟨x, hx⟩
  have hsy : ψ ⟨y, hy⟩ = y := h s hfix
  exact hyPrimeNe (Subtype.ext (hψ.symm.trans hsy))

end ArithmeticResults
