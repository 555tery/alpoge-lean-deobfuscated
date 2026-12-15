import RationalAbc.Certificates.Derivative

/-!
# Powers of a Witt derivative in the prescribed slot-degree span

Project 11, P.M62172:106–117 (w402816).
Original mathematics: Alpöge–Anonymous–Claude.

The statement retains the original joint slot-degree equality,
not merely a bound on the scalar weight. The induction is the
original multiplication-of-spans proof, using the already translated
finite composition formula P.M44118:213–226.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M81871 · lines 90–98
private theorem mul_mem_span_of_generators {K E : Type} [CommRing K]
    [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have hm := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hm
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M62172 · lines 106–117
theorem derivative_pow_mem_slot_span (I : WittMultiIndex dep) (k : ℕ) :
    wittDerivative p K I ^ k ∈ Submodule.span K
      {x | ∃ J : WittMultiIndex dep, slotDegree p J = k • slotDegree p I ∧
        x = wittDerivative p K J} := by
  induction k with
  | zero =>
    exact Submodule.subset_span ⟨0, by funext l; simp [slotDegree],
      by rw [pow_zero, derivative_zero]⟩
  | succ k ih =>
    rw [pow_succ]
    refine mul_mem_span_of_generators (s' := {wittDerivative p K I}) ?_ ih
      (Submodule.subset_span rfl)
    rintro _ ⟨J, hJ, rfl⟩ _ rfl
    rw [derivative_comp]
    refine Submodule.sum_mem _ fun L hL =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    have hL' := (Set.Finite.mem_toFinset _).1 hL
    change slotDegree p L = slotDegree p J + slotDegree p I at hL'
    rw [succ_nsmul, ← hJ]
    exact hL'

end RationalAbcReading.Elimination
