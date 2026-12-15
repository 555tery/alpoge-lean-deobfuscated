import RationalAbc.Certificates.Derivative
import Mathlib

/-!
# Finitely supported derivative operators on bounded weight spaces

Project 11, P.M28137:73–86 and P.M21505:93–151.
Original mathematics: Alpöge–Anonymous–Claude.
Use the already translated weak weight bound rather than the strict
bound in the original finite representation. The restricted operators
are finitely supported, and evaluating their generating polynomial
recovers translation. This packet does not yet prove the multiplication
law of the operator polynomial or the adjacent prime shift.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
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

end RationalAbcReading.Elimination
