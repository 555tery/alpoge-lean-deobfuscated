/- Reading edition
Defines Witt vector linear forms, approximation ideals and parameter constraints, states
each ingredient of a Roth-type auxiliary polynomial argument, and assembles them into
explicit bounds under two admissibility conditions.
-/

import P.Roth.R.RothParameterStatements
import P.Roth.P.PolynomialTowerParameters

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

abbrev constDepth (n : ℕ) : Fin 2 → ℕ := fun _ => n

def linearWittForm (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) :=
  WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))) α * wittVariables p (constDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) 0 +
    WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))) β * wittVariables p (constDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) 1

def wittEvalForm (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) :=
  aeval (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) F

def approximationIdeal {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (CoordPolynomial K dep)) (t : ℝ) : Ideal (CoordPolynomial K dep) :=
  Ideal.span
      ((weightAtLeast p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (CoordPolynomial K dep))

def embedTwoIntoThree (p : ℕ) [Fact p.Prime] (n : ℕ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (constDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : CoordIndex (fun _ : Fin 3 => n))

def graphWittFamily (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    CoordinateFamily p Unit (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  fun j => aeval (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)) (graphRelationPoly F j)

def goodReductionStatement : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → SquarefreeHomogeneousForm d F → evalBinaryPoly F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ ArithmeticCore.integerLogHeight D ≤ (2 * d) ^ 3 * (1 + Real.log (binaryPolyCoeffL1Norm F)) ∧
        ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ evalBinaryPoly F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F)

def wittFactorizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ evalBinaryPoly F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F) →
    ∃ α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p),
        (∀ j < n, (wittEvalForm p n F).coeff j = (∏ i, linearWittForm p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def existsAuxPolynomial (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n), Q ≠ 0 ∧
        Q ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 e ∧
      ∀ i, Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n (α i) (β i)) ν

def auxExistenceBinomialStatement : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        existsAuxPolynomial n d e ν

def auxExistenceCountingStatement : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        existsAuxPolynomial n d e ν

def productVanishingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    (∀ i, Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n (α i) (β i)) t) →
    wittFrobeniusSubstitution p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (∏ i, linearWittForm p n (α i) (β i)) t

def derivativeLossStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p))
      (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))
    (ν c : ℝ) (I : WittMultiIndex (constDepth n)), Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p)
        (constDepth n) n (linearWittForm p n α β) ν →
        indexWeight p 1 I ≤ c →
    D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p)
        (constDepth n) n (linearWittForm p n α β) (ν - c)

def derivativeHomogeneousStatement : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → polynomialCertificateDegreeBound (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : CoordPolynomial K (constDepth n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ exactWeight p (constDepth n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ polynomialCertificateDegreeBound (2 * (n - 1)) N₁ ∧ wittFrobeniusSubstitution p (constDepth n) K h ∈
            derivativeIdeal p (4 * n - 1) Q

def monomialCombinationStatement : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def graphReductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ exactWeight p (constDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    E ≤ k → A ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (wittEvalForm p n F) t →
        0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ⊓
        weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      embedTwoIntoThree p n A - P ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (graphWittFamily p n F) * weightAtMost p
          (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 E

def frobeniusEvalNonzeroStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 =>
        n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (graphPoint F x y))
      (wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def binomialTailScalingStatement : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → binomialUpperTail n (c * s) ≤ c
      * binomialUpperTail n s

def parameterConstraints (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    polynomialCertificateDegreeBound (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def parameterChoiceStatement : Prop :=
  binomialTailScalingStatement → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, RothParameterConditions n d (polynomialRothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        parameterConstraints n d (polynomialRothIndexBound n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def simpleParameterChoiceStatement : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissibleChernoff n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), RothParameterConditions n d (polynomialRothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      parameterConstraints n d (polynomialRothIndexBound n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def assemblyStatement : Prop :=
  goodReductionStatement → wittFactorizationStatement → productVanishingStatement → derivativeLossStatement →
      derivativeHomogeneousStatement → monomialCombinationStatement → graphReductionStatement → frobeniusEvalNonzeroStatement →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → parameterConstraints n d k K h e t₀ ν →
        existsAuxPolynomial n d e ν →
      RothNonvanishingHypothesis n d k K h e t₀ κ

theorem roth_bound_of_components (hC : binomialTailScalingStatement) (hP : parameterChoiceStatement) (h5 :
    auxExistenceBinomialStatement)
    (hA : assemblyStatement) (h1 : goodReductionStatement)
    (h2 : wittFactorizationStatement) (h4 : productVanishingStatement) (hIsolation : derivativeLossStatement)
        (h7 : derivativeHomogeneousStatement) (hSecond9 : monomialCombinationStatement) (hFourth7 : graphReductionStatement)
    (hPowerLowerBound : frobeniusEvalNonzeroStatement) : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissible := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 hIsolation h7 hSecond9 hFourth7 hPowerLowerBound n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem simple_roth_bound_of_components (hP : simpleParameterChoiceStatement) (h5 :
    auxExistenceCountingStatement)
    (hA : assemblyStatement) (h1 : goodReductionStatement) (h2 : wittFactorizationStatement)
    (h4 : productVanishingStatement) (hIsolation : derivativeLossStatement) (h7 : derivativeHomogeneousStatement)
        (hSecond9 : monomialCombinationStatement) (hFourth7 : graphReductionStatement) (hPowerLowerBound :
            frobeniusEvalNonzeroStatement) :
    RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissibleChernoff := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 hIsolation h7 hSecond9 hFourth7 hPowerLowerBound n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end ArithBounds.RothTheorem2
