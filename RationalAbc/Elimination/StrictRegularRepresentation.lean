import RationalAbc.Elimination.WittRepresentationConvolution
import RationalAbc.LocalEstimate.TranslationWeights
import RationalAbc.Elimination.WeightedSimplexCount

/-!
# Regular operator representation on strict weight sublevels

Project 11, P.M21505:93–152 and P.M28137:73–85.
Original mathematics: Alpöge–Anonymous–Claude.

Use the original strict submodule (truncatedSpace), not the earlier
weak-weight adaptation. Retain the original bound, finite restriction,
power identity, Taylor evaluation and representation argument.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M28137 · lines 73–85
theorem finite_normalized_weight_sublevel [Finite ι] (γ : ℝ) :
    {a : WittMultiIndex dep | indexWeight p 1 a ≤ γ}.Finite := by
  classical
  let b : WittMultiIndex dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / coordWeight p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : indexWeight p 1 a =
      indexWeight p 1 (a.erase v) + indexWeight p 1 (single v (a v)) := by
    rw [← indexWeight_add, Finsupp.erase_add_single]
  have hnonneg : 0 ≤ indexWeight p 1 (a.erase v) :=
    Certificates.indexWeight_nonneg (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) _
  have hbound : (a v : ℝ) * coordWeight p v ≤ γ := by
    have ha' : indexWeight p 1 a ≤ γ := ha
    have hs : indexWeight p 1 (single v (a v)) = (a v : ℝ) * coordWeight p v := by
      rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]
    rw [hsplit, hs] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / coordWeight p v⌉₊ : ℕ) :=
    ((le_div_iff₀ (coordWeight_pos v)).2 hbound).trans (Nat.le_ceil _)
  change a v ≤ ⌈γ / coordWeight p v⌉₊
  exact_mod_cast hceil

section Regular
variable {K : Type} [Field K] [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M21505 · lines 93–102 · adapted
-- Reuse the accepted weight-of-derivative-term identity from P.M28137.
theorem derivative_weightBelow_one {γ : ℝ} {Q : WittCoordinatePolynomial K dep}
    (I : WittMultiIndex dep) (h : Q ∈ truncatedSpace p dep K γ) :
    wittDerivative p K I Q ∈ truncatedSpace p dep K (γ - indexWeight p 1 I) := by
  refine mem_weightBelow_iff.mpr fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_derivative_term ha (1 : ι → ℝ)
  linarith [mem_weightBelow_iff.1 h b hb]

-- Project 11 · P.M21505 · lines 104–108
theorem derivative_preserves_truncatedSpace {N : ℝ} (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) (h : Q ∈ truncatedSpace p dep K N) :
    wittDerivative p K I Q ∈ truncatedSpace p dep K N := by
  refine mem_weightBelow_iff.mpr fun a ha => ?_
  have h1 := mem_weightBelow_iff.mp (derivative_weightBelow_one I h) a ha
  have h2 : 0 ≤ indexWeight p 1 I :=
    Certificates.indexWeight_nonneg (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I
  linarith

-- Project 11 · P.M21505 · lines 110–116
theorem derivative_zero_above_truncatedSpace {N : ℝ} {I : WittMultiIndex dep}
    (hI : N < indexWeight p 1 I) {Q : WittCoordinatePolynomial K dep}
    (h : Q ∈ truncatedSpace p dep K N) : wittDerivative p K I Q = 0 := by
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weightBelow_iff.mp (derivative_weightBelow_one I h) a ha
  have h2 : 0 ≤ indexWeight p 1 a :=
    Certificates.indexWeight_nonneg (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) a
  linarith

-- Project 11 · P.M21505 · lines 119–123
variable (p dep K) in
def strictDerivativeOperators (N : ℝ) :
    WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (wittDerivative p K I).restrict (derivative_preserves_truncatedSpace I)) <|
    (finite_normalized_weight_sublevel (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (derivative_zero_above_truncatedSpace (not_le.mp hlt) Q.2))

-- Project 11 · P.M21505 · line 125
theorem strictDerivative_apply {N : ℝ} (I : WittMultiIndex dep)
    (Q : truncatedSpace p dep K N) :
    (strictDerivativeOperators p dep K N I Q : WittCoordinatePolynomial K dep) =
      wittDerivative p K I Q := rfl

-- Project 11 · P.M21505 · lines 127–131
theorem strictDerivative_pow_apply {N : ℝ} (I : WittMultiIndex dep) (k : ℕ)
    (Q : truncatedSpace p dep K N) :
    ((strictDerivativeOperators p dep K N I ^ k) Q : WittCoordinatePolynomial K dep) =
      (wittDerivative p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      strictDerivative_apply, ih]

-- Project 11 · P.M21505 · lines 133–141
theorem strictOperatorValue_apply {N : ℝ} (y : WittFamily p ι K)
    (Q : truncatedSpace p dep K N) :
    (operatorValue (p := p) (K := K) (E := Module.End K (truncatedSpace p dep K N))
      (strictDerivativeOperators p dep K N) y Q :
      WittCoordinatePolynomial K dep) = translateWitt dep K y Q := by
  have hs : (expandAtSum p dep K (Q : WittCoordinatePolynomial K dep)).support ⊆
      (strictDerivativeOperators p dep K N).support := fun I hI => by
    rw [MvPolynomial.mem_support_iff, ← wittDerivative_eq_coeff, ← strictDerivative_apply] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [translateWitt, add_comm, evalWitt_add _ _ _ hs, operatorValue, Finsupp.sum,
    LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [evalWitt_variables, ← algebraMap_eq, eval_monomial_map_family, LinearMap.smul_apply,
    Submodule.coe_smul, strictDerivative_apply, mul_comm, Algebra.smul_def]

-- Project 11 · P.M21505 · lines 143–145
theorem strict_operator_representation (N : ℝ) :
    WittOperatorRepresentation p K (E := Module.End K (truncatedSpace p dep K N))
      (strictDerivativeOperators p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [strictDerivative_apply, derivative_zero]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply,
    strictOperatorValue_apply, strictOperatorValue_apply, strictOperatorValue_apply, translate_add])

-- Project 11 · P.M21505 · lines 148–152
omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem exists_truncatedSpace (Q : WittCoordinatePolynomial K dep) :
    ∃ N : ℝ, Q ∈ truncatedSpace p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (indexWeight p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : indexWeight p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end Regular
end RationalAbcReading.Elimination
