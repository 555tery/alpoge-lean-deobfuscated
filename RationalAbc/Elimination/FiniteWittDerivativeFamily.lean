import RationalAbc.Certificates.Ideal
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Finite families of restricted Witt derivatives

Project 11, P.M28137:73–85 and P.M21505:104–130,148–152.
Original mathematics: Alpöge–Anonymous–Claude.

The non-strict weight cutoff is used instead of the original strict
cutoff; the derivative support estimate is already available in the
certificate calculus. The resulting family is zero outside a finite
set of multi-indices, and restriction preserves all powers. This is
the finite-support input for P.M62172, not the operator shift itself.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M28137 · lines 73–85
omit [DecidableEq ι] in
theorem finite_unitWeight_le (N : ℝ) :
    {a : WittMultiIndex dep | indexWeight p 1 a ≤ N}.Finite := by
  classical
  let b : WittMultiIndex dep :=
    Finsupp.equivFunOnFinite.symm fun v => ⌈N / coordWeight p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : indexWeight p 1 a =
      indexWeight p 1 (a.erase v) + indexWeight p 1 (Finsupp.single v (a v)) := by
    rw [← indexWeight_add, Finsupp.erase_add_single]
  have hnonneg := unitWeight_nonneg (p := p) (a.erase v)
  have hle : (a v : ℝ) * coordWeight p v ≤ N := by
    have ha' : indexWeight p 1 a ≤ N := ha
    rw [hsplit, unitWeight_single] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈N / coordWeight p v⌉₊ : ℕ) :=
    ((le_div_iff₀ (coordWeight_pos (p := p) v)).2 hle).trans (Nat.le_ceil _)
  exact_mod_cast hceil

-- Project 11 · P.M21505 · lines 104–108 · adapted to non-strict cutoff
theorem derivative_preserves_weightAtMost (N : ℝ) (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) (h : Q ∈ weightAtMost p dep K 1 N) :
    wittDerivative p K I Q ∈ weightAtMost p dep K 1 N := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightAtMost_iff.1 (derivative_weightAtMost I h) a ha
  linarith [unitWeight_nonneg (p := p) I]

-- Project 11 · P.M21505 · lines 110–116 · adapted
theorem derivative_zero_above_weight (N : ℝ) (I : WittMultiIndex dep)
    (hI : N < indexWeight p 1 I) (Q : WittCoordinatePolynomial K dep)
    (h : Q ∈ weightAtMost p dep K 1 N) :
    wittDerivative p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weightAtMost_iff.1 (derivative_weightAtMost I h) a ha
  linarith [unitWeight_nonneg (p := p) a]

-- Project 11 · P.M21505 · lines 119–125 · adapted
variable (p dep K) in
def finiteWittDerivatives (N : ℝ) :
    WittMultiIndex dep →₀ Module.End K (weightAtMost p dep K 1 N) :=
  Finsupp.ofSupportFinite
    (fun I => (wittDerivative p K I).restrict (derivative_preserves_weightAtMost N I))
    ((finite_unitWeight_le (p := p) (dep := dep) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q =>
        Subtype.ext (derivative_zero_above_weight N I (not_le.mp hlt) Q Q.2)))

theorem finiteWittDerivatives_apply (N : ℝ) (I : WittMultiIndex dep)
    (Q : weightAtMost p dep K 1 N) :
    (finiteWittDerivatives p dep K N I Q : WittCoordinatePolynomial K dep) =
      wittDerivative p K I Q := rfl

-- Project 11 · P.M21505 · lines 127–130 · adapted
theorem finiteWittDerivatives_pow (N : ℝ) (I : WittMultiIndex dep) (k : ℕ)
    (Q : weightAtMost p dep K 1 N) :
    ((finiteWittDerivatives p dep K N I ^ k) Q : WittCoordinatePolynomial K dep) =
      (wittDerivative p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      finiteWittDerivatives_apply, ih]

-- Project 11 · P.M21505 · lines 148–152 · adapted
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem exists_weightAtMost (Q : WittCoordinatePolynomial K dep) :
    ∃ N : ℝ, Q ∈ weightAtMost p dep K 1 N := by
  obtain ⟨M, hM⟩ := (Q.support.image (indexWeight p 1)).bddAbove
  refine ⟨M, mem_weightAtMost_iff.2 fun a ha => ?_⟩
  exact hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))

end RationalAbcReading.Elimination
