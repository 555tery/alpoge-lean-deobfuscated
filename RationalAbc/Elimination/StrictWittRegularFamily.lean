import RationalAbc.Certificates.Ideal
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Strict weight cutoff and the regular Witt coefficient family

Project 11, P.M36453:44,49; P.M28137:73–85,90;
P.M21505:93–130,148–152.
Original mathematics: Alpöge–Anonymous–Claude.

The strict cutoff is the one in the source, not the earlier
non-strict substitute. The proof uses the same finite support
and restriction argument; the shared slot-degree weight identity
replaces the local calculation in P.M21505:97–100.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M36453 · line 44
variable (p dep) in
def weightBelow (K : Type) [CommRing K] (ω : ι → ℝ) (γ : ℝ) :
    Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | indexWeight p ω a < γ}

-- Project 11 · P.M36453 · line 49
variable (p dep) in
abbrev regularWittSpace (K : Type) [CommRing K] (N : ℝ) :=
  weightBelow p dep K 1 N

-- Project 11 · P.M28137 · line 91
theorem mem_weightBelow_iff {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ : ℝ} {Q : WittCoordinatePolynomial K dep} :
    Q ∈ weightBelow p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a < γ :=
  Iff.rfl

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
  have he := unitWeight_eq_add (p := p) hw
  linarith [mem_weightBelow_iff.1 h b hb]

-- Project 11 · P.M21505 · lines 104–108
theorem derivative_preserves_regularSpace {N : ℝ} (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) (h : Q ∈ regularWittSpace p dep K N) :
    wittDerivative p K I Q ∈ regularWittSpace p dep K N := by
  refine mem_weightBelow_iff.2 fun a ha => ?_
  have h1 := mem_weightBelow_iff.1 (derivative_weightBelow I h) a ha
  have h2 := unitWeight_nonneg (p := p) I
  linarith

-- Project 11 · P.M21505 · lines 110–116
theorem derivative_zero_above_regularWeight {N : ℝ} {I : WittMultiIndex dep}
    (hI : N < indexWeight p 1 I) {Q : WittCoordinatePolynomial K dep}
    (h : Q ∈ regularWittSpace p dep K N) :
    wittDerivative p K I Q = 0 := by
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weightBelow_iff.1 (derivative_weightBelow I h) a ha
  have h2 := unitWeight_nonneg (p := p) a
  linarith

-- Project 11 · P.M21505 · lines 119–123
variable (p dep K) in
def regularWittDerivatives (N : ℝ) :
    WittMultiIndex dep →₀ Module.End K (regularWittSpace p dep K N) := by
  let t : WittMultiIndex dep → Module.End K (regularWittSpace p dep K N) :=
    fun I => (wittDerivative p K I).restrict (derivative_preserves_regularSpace (N := N) I)
  have hs : (Function.support t).Finite := by
    refine (finite_unitWeight_le (p := p) (dep := dep) N).subset fun I hI => ?_
    change indexWeight p 1 I ≤ N
    by_contra hlt
    have hz : t I = 0 := by
      refine LinearMap.ext fun Q => Subtype.ext ?_
      change wittDerivative p K I (Q : WittCoordinatePolynomial K dep) = 0
      exact derivative_zero_above_regularWeight (not_le.mp hlt) Q.2
    exact hI hz
  exact Finsupp.ofSupportFinite t hs

-- Project 11 · P.M21505 · line 125
theorem regularWittDerivatives_apply {N : ℝ} (I : WittMultiIndex dep)
    (Q : regularWittSpace p dep K N) :
    (regularWittDerivatives p dep K N I Q : WittCoordinatePolynomial K dep) =
      wittDerivative p K I Q := rfl

-- Project 11 · P.M21505 · lines 127–130
theorem regularWittDerivatives_pow {N : ℝ} (I : WittMultiIndex dep)
    (k : ℕ) (Q : regularWittSpace p dep K N) :
    ((regularWittDerivatives p dep K N I ^ k) Q : WittCoordinatePolynomial K dep) =
      (wittDerivative p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      regularWittDerivatives_apply, ih]

-- Project 11 · P.M21505 · lines 148–152
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem exists_regularWittSpace (Q : WittCoordinatePolynomial K dep) :
    ∃ N : ℝ, Q ∈ regularWittSpace p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (indexWeight p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have h : indexWeight p 1 a ≤ M :=
    hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt h (lt_add_one M)

end RationalAbcReading.Elimination
