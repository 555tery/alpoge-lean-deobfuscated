import RationalAbc.Certificates.Ideal

/-!
# Derivatives of elements of powers of an ideal

Project 11, P.M17311, theorem w547751.
Original mathematics: Alpöge–Anonymous–Claude.

If all derivatives of weight at most δ of every element of a derivative
ideal lie in a target ideal, then every derivative of weight at most ρδ
of an element of its ρ-th power lies in the target ideal.
The convolution rule ensures that, in each split of the derivative index,
at least one of the factors satisfies its allotted weight bound.

The original proof is adapted to use the shared, standalone coordinate,
weight and derivative-ideal definitions and lemmas of the certificate
construction. No additional mathematical hypothesis is introduced.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 15–16
def DerivativesInIdeal (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
    (q : Ideal (WittCoordinatePolynomial K (constantDepth r n))) (θ : ℝ)
    (F : WittCoordinatePolynomial K (constantDepth r n)) : Prop :=
  ∀ I, indexWeight p 1 I ≤ θ → wittDerivative p K I F ∈ q

-- Project 11 · P.M00775 · lines 34–36
def IdealPowerDerivativeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ)
    (q : Ideal (WittCoordinatePolynomial K (constantDepth r n)))
    (Q R : WittCoordinatePolynomial K (constantDepth r n)) (c δ : ℝ) (ρ : ℕ),
    0 < ρ → derivativeIdeal p (c + δ) Q ≤ q →
    R ∈ derivativeIdeal p c Q ^ ρ → DerivativesInIdeal p q (ρ * δ) R

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
  {q : Ideal (WittCoordinatePolynomial K (constantDepth r n))}

-- Project 11 · P.M17311 · lines 11–14
private theorem derivativesInIdeal_add {θ : ℝ}
    {A B : WittCoordinatePolynomial K (constantDepth r n)}
    (hA : DerivativesInIdeal p q θ A) (hB : DerivativesInIdeal p q θ B) :
    DerivativesInIdeal p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

-- Project 11 · P.M17311 · lines 16–26
private theorem derivativesInIdeal_mul {s t : ℝ}
    {A B : WittCoordinatePolynomial K (constantDepth r n)}
    (hA : DerivativesInIdeal p q s A) (hB : DerivativesInIdeal p q t B) :
    DerivativesInIdeal p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [derivative_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hWeight : indexWeight p 1 x.1 + indexWeight p 1 x.2 = indexWeight p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, indexWeight_add]
  by_cases h₁ : indexWeight p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

-- Project 11 · P.M17311 · lines 28–42 · adapted
theorem ideal_power_derivative_bound : IdealPowerDerivativeBound := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ derivativeIdeal p c Q, DerivativesInIdeal p q δ A :=
    fun A hA I hI =>
      hq (derivativeIdeal_mono (by linarith) Q (derivative_mem_derivativeIdeal hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : DerivativesInIdeal p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR
        (fun a ha b hb => derivativesInIdeal_mul (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => derivativesInIdeal_add hx hy
    convert h using 2
    push_cast
    ring

end RationalAbcReading.Elimination
