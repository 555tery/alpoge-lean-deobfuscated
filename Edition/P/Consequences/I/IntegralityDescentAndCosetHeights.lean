/- Reading edition
Defines descent of integrality from nonzero multiples away from primes dividing N and a
coset height bound involving log N and the field discriminant.
-/

import P.Consequences.I.IntegralDivisionAndCosetFiniteness
import P.Consequences.E.EffectiveSubgroupAndCosetBounds

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

def importedLogForms.importedGroupLaw.IntegralityDescendsAwayFrom {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι →
    MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} (G : ω.importedGroupLaw) (N : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (N : L)⁻¹ ∈ O →
    ∀ (n : ℕ) (P : G.RationalPoint2 L) x y, n ≠ 0 → P.Has2 x → (n • P).Has2 y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def EventualIntegralityDescent : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : importedLogForms ρ)
    (G : ω.importedGroupLaw), G.integralDivision → ∃ N₀, N₀ ≠ 0 ∧ ∀ N, N ≠ 0 → N₀ ∣ N → G.IntegralityDescendsAwayFrom N

def CosetHeightBoundAwayFromPrimes (A : ℕ → ℕ) : Prop :=
  ∀ (g N : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → N ≠ 0 → N.primeFactors.card ≤ g → G.IntegralityDescendsAwayFrom N → DataOfSize2 g θ ρ ω → G.LawsOfSize2 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint2 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.RationalPoint2 E) (n : ℕ) (z : Fin (r + 1) → F), P.On2 σ → n ≠ 0 →
      (n • P).Has2 (fun l => algebraMap F E (z l)) →
      (∀ w : FinitePlace F, w N = 1 → ∃ b, ω.Λ b = ∅ ∧ ∀ l, w (z l) ≤ w (z b)) →
      ∃ (H : AddSubgroup (G.RationalPoint2 E)) (Q : G.RationalPoint2 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.SizedSubgroup2 (A (g + finrank ℚ F)) H ∧ Q.Has2 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On2 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)| + Real.log N)

end ArithmeticResults.LogCotangent2
