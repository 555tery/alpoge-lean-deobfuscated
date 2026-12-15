import RationalAbc.LocalEstimate.TranslationWeights
import RationalAbc.Certificates.Ideal
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Strict weight cutoff and the regular Witt coefficient family

Project 11, P.M28137:73–85;
P.M21505:93–130,148–152.
Original mathematics: Alpöge–Anonymous–Claude.

Reuse the original strict cutoff, already translated in
LocalEstimate.Translation. Keep the original finite support and
restriction argument, and the slot-degree calculation.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates RationalAbcReading.LocalEstimate
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

variable [Fact p.Prime]

-- Project 11 · P.M28137 · lines 73–85
theorem finite_unitWeight_le [Finite ι] (N : ℝ) :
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

variable [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

-- Project 11 · P.M21505 · lines 93–102 · adapted
theorem derivative_weightBelow {γ : ℝ} {Q : WittCoordinatePolynomial K dep}
    (I : WittMultiIndex dep) (h : Q ∈ weightBelow p dep K 1 γ) :
    wittDerivative p K I Q ∈ weightBelow p dep K 1 (γ - indexWeight p 1 I) := by
  refine mem_weightBelow_iff.2 fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := support_derivative ha
  have he : indexWeight p 1 b = indexWeight p 1 a + indexWeight p 1 I := by
    simp only [indexWeight_eq_sum, hw, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun l _ => by push_cast; ring
  linarith [mem_weightBelow_iff.1 h b hb]

-- Project 11 · P.M21505 · lines 104–108
theorem derivative_preserves_regularSpace {N : ℝ} (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) (h : Q ∈ truncatedSpace p dep K N) :
    wittDerivative p K I Q ∈ truncatedSpace p dep K N := by
  refine mem_weightBelow_iff.2 fun a ha => ?_
  have h1 := mem_weightBelow_iff.1 (derivative_weightBelow I h) a ha
  have h2 := unitWeight_nonneg (p := p) I
  linarith

-- Project 11 · P.M21505 · lines 110–116
theorem derivative_zero_above_regularWeight {N : ℝ} {I : WittMultiIndex dep}
    (hI : N < indexWeight p 1 I) {Q : WittCoordinatePolynomial K dep}
    (h : Q ∈ truncatedSpace p dep K N) :
    wittDerivative p K I Q = 0 := by
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weightBelow_iff.1 (derivative_weightBelow I h) a ha
  have h2 := unitWeight_nonneg (p := p) a
  linarith

-- Project 11 · P.M21505 · lines 119–123
variable (p dep K) in
def regularWittDerivatives (N : ℝ) :
    WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N) := by
  let t : WittMultiIndex dep → Module.End K (truncatedSpace p dep K N) :=
    fun I => (wittDerivative p K I).restrict (derivative_preserves_regularSpace (N := N) I)
  have hs : (Function.support t).Finite := by
    refine (finite_unitWeight_le (p := p) (dep := dep) N).subset fun I hI => ?_
    change t I ≠ 0 at hI
    change indexWeight p 1 I ≤ N
    by_contra hlt
    have hz : t I = 0 := by
      refine LinearMap.ext fun Q => Subtype.ext ?_
      change wittDerivative p K I (Q : WittCoordinatePolynomial K dep) = 0
      exact derivative_zero_above_regularWeight (p := p) (I := I) (not_le.mp hlt) Q.2
    exact hI hz
  exact Finsupp.ofSupportFinite t hs

-- Project 11 · P.M21505 · line 125
theorem regularWittDerivatives_apply {N : ℝ} (I : WittMultiIndex dep)
    (Q : truncatedSpace p dep K N) :
    (regularWittDerivatives p dep K N I Q : WittCoordinatePolynomial K dep) =
      wittDerivative p K I Q := rfl

-- Project 11 · P.M21505 · lines 127–130
theorem regularWittDerivatives_pow {N : ℝ} (I : WittMultiIndex dep)
    (k : ℕ) (Q : truncatedSpace p dep K N) :
    ((regularWittDerivatives p dep K N I ^ k) Q : WittCoordinatePolynomial K dep) =
      (wittDerivative p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      regularWittDerivatives_apply, ih]

-- Project 11 · P.M21505 · lines 148–152
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem exists_truncatedSpace (Q : WittCoordinatePolynomial K dep) :
    ∃ N : ℝ, Q ∈ truncatedSpace p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (indexWeight p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have h : indexWeight p 1 a ≤ M :=
    hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt h (lt_add_one M)

end RationalAbcReading.Elimination
