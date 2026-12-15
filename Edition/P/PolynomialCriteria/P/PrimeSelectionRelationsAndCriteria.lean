/- Reading edition
Defines polynomial relations, weighted stages and certificate conditions, then formulates
criteria connecting prime selection and coprime factorizations to a logarithmic radical
inequality.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChain
import P.AdditionalResults.A.AbcAndUniformHeightStatements
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.AbcCriteria
open AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

abbrev PointIndex (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev StageFactorIndex (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def tripleForm (r : ℕ) : Fin 3 → MvPolynomial (PointIndex r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def relationPoly (r : ℕ) (v : Fin 3) : MvPolynomial (PointIndex r) ℤ :=
  tripleForm r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def stageFactor (r : ℕ) : ℕ → StageFactorIndex r → MvPolynomial (PointIndex r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => tripleForm r i.succ
  | _, _ => 1
def stageExponent (r m D κ : ℕ) : ℕ → StageFactorIndex r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def stageWeight {r : ℕ} (D N κ : ℕ) (τ : PointIndex r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def minimumSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def certificateSpace (D N : ℕ) : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1))) :=
  weightAtMost p _ K 1 N ⊓ (⨅ i : Fin 2, weightAtMost p _ K (indicatorWeight2 {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), vanishingConditions p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def embedTwoVariables : CoordPolynomial K (constantDepth 2 (m + 1)) →ₐ[K] CoordPolynomial K fun _ : PointIndex r => m + 1 :=
  ev K _ fun i => wittVariables p (fun _ : PointIndex r => m + 1) K (.inl i)
def evaluatedWittTriple : CoordinateFamily p (Fin 3) (CoordPolynomial K fun _ : PointIndex r => m + 1) :=
  fun v => aeval (wittVariables p (fun _ : PointIndex r => m + 1) K) (relationPoly r v)
def stageSpace (D N κ k : ℕ) (τ : PointIndex r → ℝ) : ℕ → Submodule K (CoordPolynomial K fun _ : PointIndex r => m + 1) :=
  null p K (m + 1) k (evaluatedWittTriple p K r m) τ (stageWeight D N κ τ)
    fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom K) (stageFactor r j f)) ^ stageExponent r m D κ j f
end Prime

def HasCertificate (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ wittFrobeniusSubstitution p _ (PrimeFieldClosure p) h ∈ certificateSpace p (PrimeFieldClosure p) r m D N *
        weightAtMost p _ (PrimeFieldClosure p) 1 δ

def CertificateFromBalance : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  AuxiliaryPolynomials.HarmonicDegreeBound 3 m D i N T → HasCertificate r m D N (PolynomialElimination.certificateDegreeBound 2 m N)

def WeightTransferSpec : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : PointIndex r → ℝ) (γ : ℝ) (P : CoordPolynomial K (constantDepth 2 (m + 1))), P ∈ weightAtMost p _ K (fun i => τ (.inl i)) γ →
    embedTwoVariables p K r m P ∈ weightAtMost p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, embedTwoVariables p K r m (wittFrobeniusSubstitution p _ K f) =
      wittFrobeniusSubstitution p _ K (rename Sum.inl f)

def CoordinateSubstitutionSpec : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] CoordPolynomial K fun _ : PointIndex r => m + 1,
    ψ (X (parameterCoord m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : CoordPolynomial K (constantDepth 3 (m + 1))), 0 ≤ γ → Q ∈ weightAtMost p _ K 1 γ →
        ψ Q ∈ weightAtMost p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : CoordPolynomial K (constantDepth 2 (m + 1)), embedTwoVariables p K r m P =
      ev K _ (CoordinateFamily.map (ψ : _ →+* _) (localJetTuple p K m v (e + 1)) + Pi.single (![0, 1,
          0] v) (evaluatedWittTriple p K r m v)) P

def SubstitutionWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : CoordPolynomial K (constantDepth 2 (m + 1))), 0 ≤ γ → P ∈ weightAtMost p _ K 1 γ →
    ev K _ (localJetTuple p K m v e) P ∈ weightAtMost p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : CoordPolynomial K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ weightAtMost p _ K 1 γ →
    ev K _ (evaluatedWittTriple p K r m) Q ∈ weightAtMost p _ K 1 ((r ^ 2 + 1) * γ)

def FactorMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : CoordPolynomial K (constantDepth 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ weightAtMost p _ K 1 N →
      P ∈ vanishingConditions p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → embedTwoVariables p K r m P ∈
    (Submodule.span K {wittFrobeniusSubstitution p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ relationSpace p K (m +
        1) k (evaluatedWittTriple p K r m)) *
      weightAtMost p _ K 1 k

def FirstStageMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : PointIndex r → ℝ), 1 ≤ m →
  2 * D ≤ N → minimumSize r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ certificateSpace p K r m D N,
    embedTwoVariables p K r m P ∈ stageSpace p K r m D N κ k τ 1

def SecondStageMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : PointIndex r → ℝ), HasCertificate r m D N κ →
  1 ≤ m → 2 * D ≤ N → minimumSize r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  wittFrobeniusSubstitution p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ +
      1)) ∈ stageSpace p (PrimeFieldClosure p) r m D N κ k τ 2

def CoprimePowerDecomposition : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (StatementData.abcRadical x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def RelationAndFactorBounds : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, PolynomialBound k Q J (relationPoly r v)) ∧ ∀ j f, PolynomialBound k Q J (stageFactor r j f)

def DegreeBalance (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def PointAndWeights : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → DegreeBalance j r m D N → minimumSize r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (StatementData.abcRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : PointIndex r → ℤ) (τ : PointIndex r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ ArithmeticCore.integerLogHeight (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (relationPoly r v) = 0) ∧
    ∀ s < 2, (∀ f, stageExponent r m D κ s f ≤ k ∧ 0 < eval z (stageFactor r s f) ∧
        ArithmeticCore.integerLogHeight (eval z (stageFactor r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (stageFactor r s f)) (eval z (stageFactor r s f'))) ∧ 0 ≤ stageWeight D N κ τ s ∧
      stageWeight D N κ τ s + 1 / k ≤ ∑ f, stageExponent r m D κ s f * (ArithmeticCore.integerLogHeight (eval z
          (stageFactor r s f)) / (4 * Real.log c))

def LogRadicalLowerBoundAboveCutoff (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (StatementData.abcRadical (a * b * c))

def LogRadicalBoundOfCertificateAndPrimeSelection : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m →
    2 * D ≤ N → DegreeBalance j r m D N → minimumSize r N κ ≤ k →
  2 ≤ B → HasCertificate r m D N κ → PrimeSelectionBound (PointIndex r) (Fin 3) (StageFactorIndex r) (m + 1) 2 k B B →
      LogRadicalLowerBoundAboveCutoff j B

def CertificateOfAuxiliaryAndElimination : Prop := AuxiliaryPolynomials.AuxiliaryPolynomialExistence →
    PolynomialElimination.Elimination → CertificateFromBalance
def FactorMembershipStep : Prop := CoordinateSubstitutionSpec → SubstitutionWeightBounds → FactorMembership
def FirstStageImplication : Prop := WeightTransferSpec → FactorMembership → FirstStageMembership
def SecondStageReduction : Prop := WeightTransferSpec → FirstStageMembership → SecondStageMembership
def PointAndWeightsOfCoprimePowers : Prop := CoprimePowerDecomposition → PointAndWeights
def ContradictionReduction : Prop := RelationAndFactorBounds → PointAndWeights → SecondStageMembership →
    LogRadicalBoundOfCertificateAndPrimeSelection

end ArithmeticCore.AbcCriteria
