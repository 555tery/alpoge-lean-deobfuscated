/- Reading edition
States the abstract trace axioms for finite rank operators, commutator vanishing for Tate
traces, Laurent coordinate properties, the determinant log-derivative trace identity, and
the implication chain toward the vertical expansion.
-/

import P.Arithmetic.T.TateTraceAndLaurentCoordinates

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

set_option linter.unusedVariables false

def FiniteRankTraceAxioms : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V],
  (∀ E E' : A →ₗ[k] V, IsFiniteRank2 E → IsFiniteRank2 E' → IsFiniteRank2 (E + E') ∧ IsFiniteRank2 (E - E')) ∧
  (∀ (W : Type) [AddCommGroup W] [Module k W] (E : A →ₗ[k] V) (E' : V →ₗ[k] W),
    IsFiniteRank2 E ∨ IsFiniteRank2 E' → IsFiniteRank2 (E' ∘ₗ E)) ∧
  (∀ (E E' : End k A) (a : k), IsFiniteRank2 E → IsFiniteRank2 E' →
    finiteTrace (E + E') = finiteTrace E + finiteTrace E' ∧ finiteTrace (E - E') = finiteTrace E - finiteTrace E' ∧ finiteTrace (a • E) = a * finiteTrace E) ∧
  (∀ (u : A →ₗ[k] V) (v : V →ₗ[k] A), IsFiniteRank2 u → finiteTrace (u ∘ₗ v) = finiteTrace (v ∘ₗ u)) ∧
  (∀ (r : ℕ) (q : Fin r → A) (m : Matrix (Fin r) (Fin r) k) (E : End k A), LinearIndependent k q →
    (∀ f, E f ∈ Submodule.span k (Set.range q)) → (∀ i, E (q i) = ∑ j, m i j • q j) → IsFiniteRank2 E ∧ finiteTrace E = m.trace) ∧
  ∀ (I : Type) (s : Finset I) (E : End k (I →₀ k)), (∀ v, (E v).support ⊆ s) →
    IsFiniteRank2 E ∧ finiteTrace E = ∑ x ∈ s, E (Finsupp.single x 1) x

def TateTraceCommutatorAxioms : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T T' : End k A) (U U' : End k V), IsAlmostInverse p s →
    IsFiniteRank2 (p ∘ₗ T - U ∘ₗ p) → IsFiniteRank2 (p ∘ₗ T' - U' ∘ₗ p) →
    tateTrace p s (T * T' - T' * T) (U * U' - U' * U) = 0 ∧ IsFiniteRank2 (p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p) ∧
    tateTrace p s (T + T') (U + U') = tateTrace p s T U + tateTrace p s T' U' ∧
    ∀ uDoublePrime, IsFiniteRank2 (U - uDoublePrime) → tateTrace p s T uDoublePrime = tateTrace p s T U + finiteTrace (U - uDoublePrime)

def LaurentCoordinateAxioms : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : Scheme2 k A B),
  (∀ β f, ∃ i, Y.G β i f) ∧ (∀ T T', Y.blockDiagonalEndomorphism (T + T') = Y.blockDiagonalEndomorphism T + Y.blockDiagonalEndomorphism T') ∧
  ∀ (T : End k A) D N, Y.HasBoundedShift T D N →
    (∀ D' N', D ⊆ D' → N ≤ N' → Y.HasBoundedShift T D' N') ∧
    (∀ T', Y.HasBoundedShift T' D N → Y.HasBoundedShift (T * T' - T' * T) D (2 * N)) ∧
    (∀ β j lo hi f, Y.G β lo f → j + N < hi → Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f) ∧
    ∀ f β (i : ℕ), (∀ f', Y.G β 0 f' → Y.c β (negativeSucc i) (T f') = 0) → Y.coordinateForm (T f) (β, i) = Y.blockDiagonalEndomorphism T (Y.coordinateForm f) (β, i)

def ChartFormsDifferByUnit : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : Scheme2 k A B) s
  (T T' : End k A) D N, IsAlmostInverse Y.coordinateForm s → Y.HasBoundedShift T D N → Y.HasBoundedShift T' D N →
    Y.localContribution2 s (T + T') = Y.localContribution2 s T + Y.localContribution2 s T' ∧
    Y.localContribution2 s (T * T' - T' * T) = ∑ β ∈ D, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (Y.m T' β (negativeSucc j) l * Y.m T β l (negativeSucc j) - Y.m T β (negativeSucc j) l * Y.m T' β l (negativeSucc j))

def TauCommutatorFormula : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : Scheme2 k A B) s (n : ℤ)
  (T T' : End k A) α α', IsAlmostInverse Y.coordinateForm s → Y.LocalCompatibility n T α → Y.LocalCompatibility n T' α' →
    6 * Y.localContribution2 s (T * T' - T' * T) = (mumfordCoeff n : k) * cubicAlternatingPairing α α'

def ExistsAdaptedLinearSection : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : Scheme2 k A B) (n : ℤ) support7 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A), Y.FiniteWitnessCondition n support7 Γ π D e q → ∃ s : (B × ℕ →₀ k) →ₗ[k] A,
    (∀ f, f - s (Y.coordinateForm f) ∈ Submodule.span k (Set.range q)) ∧
    (∀ v, ∀ y ∈ (v - Y.coordinateForm (s v)).support, y.1 ∈ support7 ∧ (y.2 : ℤ) < n) ∧
    (∀ x ∈ D, ∀ j, s (Finsupp.single (π x, j) 1) = e x j) ∧
    ∀ β ∈ support7, ∀ j : ℕ, (j : ℤ) + 1 < n → s (Finsupp.single (β, j) 1) = 0

def ExistsSectionWithTauCorrection : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : Scheme2 k A B) (n : ℤ) support7 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T : End k A) (α : B → ℤ → k) (N : ℕ) (τ : k),
  Y.FiniteWitnessCondition n support7 Γ π D e q → Y.LocalCompatibility n T α →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ support7 then 1 else 0) → α β i = 0) →
  IsTraceDecomposition (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    ∃ s, IsAlmostInverse Y.coordinateForm s ∧ 2 * Y.localContribution2 s T = 2 * τ - ((n * (n - 1) : ℤ) : k) * ∑ β ∈ support7, α β 1

def LocalFormula : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : Scheme2 k A B) (n : ℤ) support7 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T T₀ T₁ T₂ : End k A) (α α₀ α₁ α₂ : B → ℤ → k) (N : ℕ) (τ : k),
  Y.FiniteWitnessCondition n support7 Γ π D e q → Y.LocalCompatibility n T α → Y.LocalCompatibility n T₀ α₀ → Y.LocalCompatibility n T₁ α₁ → Y.LocalCompatibility n T₂ α₂ →
  T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T) →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ support7 then 1 else 0) → α β i = 0) →
  IsTraceDecomposition (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    12 * τ = (mumfordCoeff n : k) * (cubicAlternatingPairing α₀ α₂ + cubicAlternatingPairing α α₁) + ((6 * n * (n - 1) : ℤ) : k) * ∑ β ∈ support7, α β 1

def DetLogDerivTrace : Prop := ∀ (k : Type) [Field k] (d : Derivation ℤ k k) (r : ℕ) (g : Matrix (Fin r) (Fin r) k),
  g.det ≠ 0 → (g.map d * g⁻¹).trace = d g.det / g.det

def FiniteRankTraceStep : Prop := FiniteRankTraceAxioms
def TateTraceStep : Prop := FiniteRankTraceAxioms → TateTraceCommutatorAxioms
def LaurentCoordinateStep : Prop := LaurentCoordinateAxioms
def ChartUnitInput : Prop := FiniteRankTraceAxioms → TateTraceCommutatorAxioms → LaurentCoordinateAxioms → ChartFormsDifferByUnit
def VirasoroCommutatorStep : Prop := LaurentCoordinateAxioms → ChartFormsDifferByUnit → TauCommutatorFormula
def AdaptedLinearSectionStatement : Prop := ExistsAdaptedLinearSection
def InterpolationStep : Prop := FiniteRankTraceAxioms → LaurentCoordinateAxioms → ExistsAdaptedLinearSection → ExistsSectionWithTauCorrection
def LocalFormulaOfInputs : Prop := LaurentCoordinateAxioms → ChartFormsDifferByUnit → TauCommutatorFormula → ExistsSectionWithTauCorrection → LocalFormula
def DetLogDerivStep : Prop := DetLogDerivTrace

end ArithmeticCore.ValuedFunctionFields.Conjugation
