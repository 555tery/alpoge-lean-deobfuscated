/- Reading edition
Proves that a family spanning degree N homogeneous polynomials contains a subfamily
indexed by exponent tuples whose coefficient matrix has nonzero determinant, by extracting
a linearly independent spanning subset.
-/

module
public import P.Arithmetic.T.TangentFormMinorSupportingStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module

variable {K : Type} [Field K] {q N : ℕ}

private theorem to_exponent_injective : Function.Injective (HomogeneousExponent2.toExponent3 (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa [HomogeneousExponent2.toExponent3] using DFunLike.congr_fun h i

private theorem degree_to_exponent (μ : HomogeneousExponent2 q N) : μ.toExponent3.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [HomogeneousExponent2.toExponent3] using μ.2

private def degreeCoeffMap2 : MvPolynomial (Fin q) K →ₗ[K] (HomogeneousExponent2 q N → K) :=
  LinearMap.pi fun μ => lcoeff K μ.toExponent3

private theorem apply_coeff_functional_apply (g : MvPolynomial (Fin q) K) (μ : HomogeneousExponent2 q N) :
    degreeCoeffMap2 g μ = g.coeff μ.toExponent3 := rfl

private theorem exists_homogeneous_of_coeff_map_eq (c : HomogeneousExponent2 q N → K) :
    ∃ g : MvPolynomial (Fin q) K, g.IsHomogeneous N ∧ degreeCoeffMap2 g = c := by
  classical
  refine ⟨∑ μ, monomial μ.toExponent3 (c μ), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_monomial _ (degree_to_exponent μ)
  · funext ν
    simp only [apply_coeff_functional_apply, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      rw [ite_eq_right_iff]
      exact fun h => absurd (to_exponent_injective h) hμ
    · simp

private theorem span_coeff_functional_eq_top {β : Type} (e : β → MvPolynomial (Fin q) K)
    (he : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) :
    Submodule.span K (Set.range fun b => degreeCoeffMap2 (N := N) (e b)) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, rfl⟩ := exists_homogeneous_of_coeff_map_eq c
  have := Submodule.mem_map_of_mem (f := degreeCoeffMap2 (N := N)) (he g hg)
  rwa [Submodule.map_span, ← Set.range_comp] at this

theorem exists_selection_det_ne_zero : ExistsNonsingularSelection2 := by
  intro K _ q N β e _ he
  classical
  obtain ⟨s, hs, hSpan, hli⟩ := exists_linearIndependent K (Set.range fun b => degreeCoeffMap2 (N := N) (e b))
  have : Finite s := hli.finite
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card (HomogeneousExponent2 q N) = Fintype.card s := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hSpan, span_coeff_functional_eq_top e he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let σ := Fintype.equivOfCardEq hcard
  choose selectionMatrix hRep using fun k => hs (σ k).2
  refine ⟨selectionMatrix, ?_⟩
  have hcols : LinearIndependent K (homogeneousCoeffMatrix (e ∘ selectionMatrix)).col := by
    have hcol : (homogeneousCoeffMatrix (e ∘ selectionMatrix)).col = Subtype.val ∘ σ := by
      funext k μ
      rw [Function.comp_apply, ← hRep k]
      rfl
    rw [hcol]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
