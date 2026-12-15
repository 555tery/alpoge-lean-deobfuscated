/- Reading edition
Defines factorization, weighted ideal, and certificate conditions for binary Witt
polynomials and combines them into auxiliary construction criteria using two parameter
selection methods.
-/

module
public import P.Roth.B.BinaryFormGrowthBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

abbrev binaryDepth (n : ℕ) : Fin 2 → ℕ := fun _ => n

def wittLinearForm (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) :=
  WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))) α * wittVariables p (binaryDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) 0 +
    WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))) β * wittVariables p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) 1

def binaryFormWittEval (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) :=
  aeval (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) F

def weightIdeal2 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (CoordPolynomial K dep)) (t : ℝ) : Ideal (CoordPolynomial K dep) :=
  Ideal.span ((weightAtLeast p (fun _ : Unit => n) K 1 t).map (ev K (fun _ : Unit => n) (fun _ =>
      f)).toLinearMap : Set (CoordPolynomial K dep))

def binaryToTernaryCoords (p : ℕ) [Fact p.Prime] (n : ℕ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (binaryDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : CoordIndex (fun _ : Fin 3 => n))

def binaryFormRelationFamily (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    CoordinateFamily p Unit (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  fun j => aeval (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)) (graphRelationPoly F j)

def SquarefreeReductionBound : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → SquarefreeHomogeneousForm d F → evalBinary F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ (2 * d) ^ 3 * (1 + Real.log (binaryCoeffNorm F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ evalBinary F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F)

def TruncatedWittLinearFactorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ evalBinary F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F) →
    ∃ α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p), (∀ j < n, (binaryFormWittEval p n F).coeff j =
        (∏ i, wittLinearForm p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0

def CommonWeightedAuxiliaryExists (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n), Q ≠ 0 ∧
        Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 e ∧
      ∀ i, Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n (α i) (β i)) ν

def BinomialTailAuxiliaryCriterion : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        CommonWeightedAuxiliaryExists n d e ν

def LambdaAuxiliaryCriterion : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) → CommonWeightedAuxiliaryExists n d e ν

def LinearIdealProductTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) → (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    (∀ i, Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n (α i) (β i)) t) →
    wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (∏ i, wittLinearForm p n (α i) (β i)) t

def LinearIdealDerivativeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (Q :
      CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))
    (ν c : ℝ) (I : WittMultiIndex (binaryDepth n)), Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p)
        (binaryDepth n) n (wittLinearForm p n α β) ν → indexWeight p 1 I ≤ c →
    D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p)
        (binaryDepth n) n (wittLinearForm p n α β) (ν - c)

def HomogeneousFrobeniusCertificate : Prop :=
  ∀ (S N₁ : ℕ) (p : ℕ) [Fact p.Prime], certificateDegreeBound S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoordPolynomial K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ exactWeight p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ certificateDegreeBound S N₁ ∧
        wittFrobeniusSubstitution p dep K h ∈ derivativeIdeal p (2 * S) Q

def BinaryHomogeneousBezout : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def BinaryWeightedRelationReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ exactWeight p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    E ≤ k → A ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (binaryFormWittEval p n F) t →
        0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    ∃ P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ⊓
        weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      binaryToTernaryCoords p n A - P ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k
          (binaryFormRelationFamily p n F) * weightAtMost p (fun _ : Fin 3 =>
          n) (PrimeCoordinates.PrimeFieldClosure p) 1 E

def FrobeniusProductEvalNonzero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 =>
        n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (binaryEvalTriple F x y))
      (wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def BinomialUpperTailScaling : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → binomialUpperTail n (c * s) ≤ c * binomialUpperTail n s

def BinaryCertificateParameters (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * (n - 1) ≤ ν ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧ certificateDegreeBound (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def BinomialTailParameterSelection : Prop :=
  BinomialUpperTailScaling → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, RothParameterConditions n d (rothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        BinaryCertificateParameters n d (rothIndexBound n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def LambdaParameterSelection : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissibleChernoff n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), RothParameterConditions n d (rothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      BinaryCertificateParameters n d (rothIndexBound n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def BinaryAuxiliaryAssembly : Prop :=
  SquarefreeReductionBound → TruncatedWittLinearFactorization → LinearIdealProductTransfer → LinearIdealDerivativeBound →
      HomogeneousFrobeniusCertificate → BinaryHomogeneousBezout → BinaryWeightedRelationReduction →
      FrobeniusProductEvalNonzero →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → BinaryCertificateParameters n d k K h e t₀ ν →
        CommonWeightedAuxiliaryExists n d e ν →
      RothNonvanishingHypothesis n d k K h e t₀ κ

theorem assemble_binary_auxiliary_from_tail (hC : BinomialUpperTailScaling) (hP : BinomialTailParameterSelection)
    (h5 : BinomialTailAuxiliaryCriterion) (hA : BinaryAuxiliaryAssembly) (h1 : SquarefreeReductionBound)
    (h2 : TruncatedWittLinearFactorization) (h4 : LinearIdealProductTransfer) (h6 : LinearIdealDerivativeBound)
        (h7 : HomogeneousFrobeniusCertificate) (hAuxBound : BinaryHomogeneousBezout) (hGrowth :
        BinaryWeightedRelationReduction)
    (hPowerLowerBound : FrobeniusProductEvalNonzero) : ThueSiegelRothParametersExist := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6 h7 hAuxBound hGrowth hPowerLowerBound n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem assemble_binary_auxiliary_from_lambda (hP : LambdaParameterSelection) (h5 : LambdaAuxiliaryCriterion)
    (hA : BinaryAuxiliaryAssembly) (h1 : SquarefreeReductionBound) (h2 : TruncatedWittLinearFactorization)
    (h4 : LinearIdealProductTransfer) (h6 : LinearIdealDerivativeBound) (h7 : HomogeneousFrobeniusCertificate)
        (hAuxBound : BinaryHomogeneousBezout) (hGrowth : BinaryWeightedRelationReduction) (hPowerLowerBound :
        FrobeniusProductEvalNonzero) :
    RothParametersExist ThueSiegelAdmissibleChernoff := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6 h7 hAuxBound hGrowth hPowerLowerBound n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end ArithmeticCore.Roth2
