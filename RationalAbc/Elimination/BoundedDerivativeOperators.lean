import RationalAbc.Certificates.Derivative
import Mathlib

/-!
# Finitely supported derivative operators on bounded weight spaces

Project 11, P.M28137:73–86 and P.M21505:93–151.
Original mathematics: Alpöge–Anonymous–Claude.
Use the already translated weak weight bound rather than the strict
bound in the original finite representation. The restricted operators
are finitely supported. The Taylor expansion identifies evaluation
with translation; the candidate representation law follows from
associativity. The coefficient algebra and adjacent prime shift
remain separate obligations.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M28137 · lines 73–86
theorem finite_bounded_derivative_indices (N : ℝ) :
    {a : WittMultiIndex dep | indexWeight p 1 a ≤ N}.Finite := by
  classical
  let b : WittMultiIndex dep := Finsupp.equivFunOnFinite.symm fun v => ⌈N / coordWeight p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : indexWeight p 1 a =
      indexWeight p 1 (a.erase v) + indexWeight p 1 (single v (a v)) := by
    rw [← indexWeight_add, Finsupp.erase_add_single]
  have hnonneg : 0 ≤ indexWeight p 1 (a.erase v) :=
    Certificates.indexWeight_nonneg (fun _ => zero_le_one) _
  have hs : indexWeight p 1 (single v (a v)) = (a v : ℝ) * coordWeight p v := by
    simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index, nsmul_eq_mul]
  have hbound : (a v : ℝ) * coordWeight p v ≤ N := by
    have ha' : indexWeight p 1 a ≤ N := ha
    rw [hsplit, hs] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈N / coordWeight p v⌉₊ : ℕ) :=
    ((le_div_iff₀ (coordWeight_pos v)).2 hbound).trans (Nat.le_ceil _)
  change a v ≤ ⌈N / coordWeight p v⌉₊
  exact_mod_cast hceil

-- Project 11 · P.M21505 · lines 104–108 · adapted
-- Use the weak weight space provided by the reading edition.
theorem derivative_preserves_bounded_weight (N : ℝ) (I : WittMultiIndex dep)
    {Q : WittCoordinatePolynomial K dep} (h : Q ∈ weightAtMost p dep K 1 N) :
    wittDerivative p K I Q ∈ weightAtMost p dep K 1 N := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightAtMost_iff.1 (derivative_weightAtMost I h) a ha
  have h2 := Certificates.indexWeight_nonneg (p := p) (fun _ : ι => zero_le_one) I
  linarith

-- Project 11 · P.M21505 · lines 110–115 · adapted
theorem derivative_zero_above_weight {N : ℝ} {I : WittMultiIndex dep}
    (hI : N < indexWeight p 1 I) {Q : WittCoordinatePolynomial K dep}
    (h : Q ∈ weightAtMost p dep K 1 N) : wittDerivative p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weightAtMost_iff.1 (derivative_weightAtMost I h) a ha
  have h2 := Certificates.indexWeight_nonneg (p := p) (fun _ : ι => zero_le_one) a
  linarith

-- Project 11 · P.M21505 · lines 119–125 · adapted
def boundedDerivativeOperators (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) (K : Type) [Field K] (N : ℝ) :
    WittMultiIndex dep →₀ Module.End K (weightAtMost p dep K 1 N) :=
  Finsupp.ofSupportFinite
    (fun I => (wittDerivative p K I).restrict (fun Q hQ => derivative_preserves_bounded_weight N I hQ))
    ((finite_bounded_derivative_indices (p := p) (dep := dep) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (derivative_zero_above_weight (not_le.mp hlt) Q.2)))

-- Project 11 · P.M21505 · line 125
theorem boundedDerivative_apply {N : ℝ} (I : WittMultiIndex dep)
    (Q : weightAtMost p dep K 1 N) :
    (boundedDerivativeOperators p dep K N I Q : WittCoordinatePolynomial K dep) =
      wittDerivative p K I Q := rfl

-- Project 11 · P.M21505 · lines 127–131
theorem boundedDerivative_pow_apply {N : ℝ} (I : WittMultiIndex dep)
    (k : ℕ) (Q : weightAtMost p dep K 1 N) :
    ((boundedDerivativeOperators p dep K N I ^ k) Q : WittCoordinatePolynomial K dep) =
      (wittDerivative p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, boundedDerivative_apply, ih]

-- Project 11 · P.M21505 · lines 148–151 · adapted
theorem exists_bounded_weight (Q : WittCoordinatePolynomial K dep) :
    ∃ N : ℝ, Q ∈ weightAtMost p dep K 1 N := by
  obtain ⟨M, hM⟩ := (Q.support.image (indexWeight p 1)).bddAbove
  exact ⟨M, mem_weightAtMost_iff.2 fun a ha => hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))⟩

section Representation

variable (p K) in
-- Project 11 · P.M62496 · line 27
def operatorValue {E : Type} [Ring E] [Algebra K E]
    (t : WittMultiIndex dep →₀ E) (y : WittFamily p ι K) : E :=
  t.sum fun I x => evalWitt K dep y (monomial I 1) • x

-- Project 11 · P.M62496 · lines 30–34
structure WittOperatorRepresentation (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {ι : Type} {dep : ι → ℕ} {E : Type} [Ring E] [Algebra K E]
    (t : WittMultiIndex dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ y z : WittFamily p ι K, operatorValue p K t (y + z) =
    operatorValue p K t y * operatorValue p K t z

-- The same translation as P.M36453:v159054, with variables written first.
private def operatorTranslation (y : WittFamily p ι K) :
    WittCoordinatePolynomial K dep →ₐ[K] WittCoordinatePolynomial K dep :=
  evalWitt K dep
    (wittVariables p dep K + mapFamily (algebraMap K (WittCoordinatePolynomial K dep)) y)

-- Project 11 · P.M44118 · translation composition · adapted
-- Compare every coordinate below dep, using associativity of Witt addition.
private theorem operatorTranslation_add (y z : WittFamily p ι K)
    (Q : WittCoordinatePolynomial K dep) :
    operatorTranslation (dep := dep) (y + z) Q =
      operatorTranslation y (operatorTranslation z Q) := by
  let B := WittCoordinatePolynomial K dep
  let F : B →ₐ[K] B := operatorTranslation y
  change evalWitt K dep (wittVariables p dep K + mapFamily (algebraMap K B) (y + z)) Q =
      F (evalWitt K dep (wittVariables p dep K + mapFamily (algebraMap K B) z) Q)
  rw [map_evalWitt]
  simp only [mapFamily_add, mapFamily_comp]
  have hconst : mapFamily ((F : B →+* B).comp (algebraMap K B)) z =
      mapFamily (algebraMap K B) z := by
    congr 1
    ext c
    exact F.commutes c
  rw [hconst]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  have hvar : WittVector.truncate (dep l) (WittVector.map (F : B →+* B)
      (wittVariables p dep K l)) =
      WittVector.truncate (dep l)
        ((wittVariables p dep K + mapFamily (algebraMap K B) y) l) := by
    refine truncate_eq_iff_lt.2 fun j hj => ?_
    rw [WittVector.map_coeff, Coord.coeff_lt_depth hj]
    exact evalWitt_X _ (Coord.index l j hj)
  simp only [Pi.add_apply, mapFamily, map_add]
  rw [hvar]
  simp only [Pi.add_apply, mapFamily, map_add, add_assoc]

-- Project 11 · P.M21505 · lines 133–141 · adapted
-- Taylor expansion over the support of the restricted derivative family.
theorem boundedOperatorValue_apply {N : ℝ} (y : WittFamily p ι K)
    (Q : weightAtMost p dep K 1 N) :
    (operatorValue p K (boundedDerivativeOperators p dep K N) y Q :
      WittCoordinatePolynomial K dep) = operatorTranslation y Q.1 := by
  let t := boundedDerivativeOperators p dep K N
  have hs : (expandAtSum p dep K Q.1).support ⊆ t.support := fun I hI => by
    rw [MvPolynomial.mem_support_iff, ← wittDerivative_eq_coeff, ← boundedDerivative_apply I Q] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by change ((t I) Q : WittCoordinatePolynomial K dep) = 0; rw [h]; rfl)
  rw [operatorTranslation, evalWitt_add _ _ Q.1 hs, operatorValue, Finsupp.sum,
    LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, boundedDerivative_apply, evalWitt_variables]
  rw [← map_evalWitt (Algebra.ofId K (WittCoordinatePolynomial K dep)) y]
  rw [Algebra.smul_def, mul_comm]
  rfl

-- Project 11 · P.M21505 · lines 143–146 · adapted
theorem bounded_operator_representation (N : ℝ) :
    WittOperatorRepresentation p K (boundedDerivativeOperators p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [boundedDerivative_apply, derivative_zero]; rfl)
  add y z := LinearMap.ext fun Q => Subtype.ext (by
    rw [Module.End.mul_apply, boundedOperatorValue_apply, boundedOperatorValue_apply,
      boundedOperatorValue_apply, operatorTranslation_add])

end Representation

end RationalAbcReading.Elimination
