/- Reading edition
Defines explicit degree and size constants, an elimination matrix built from monomial
products, and a chain of propositions whose combination yields a height bound for
normalized sum-product states over number fields.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open NumberField Height MvPolynomial Module

def degreeBound13 (r n : ℕ) : ℕ := ((r + 1) * n) ^ r

def rowDegreeBound (r n : ℕ) : ℕ := (r + 1) * n * degreeBound13 r n

def minorSizeBound (r n : ℕ) : ℕ := (rowDegreeBound r n + 1) ^ r

def coeffBound4 (n : ℕ) : ℕ := n * (n + 1) ^ n

def minorConstant (r n : ℕ) : ℕ :=
  minorSizeBound r n ^ minorSizeBound r n * ((n + 1) ^ r * coeffBound4 n) ^ (r * degreeBound13 r n * minorSizeBound r n)

def minorExponent (r n : ℕ) : ℕ := n * r * degreeBound13 r n * minorSizeBound r n

def eliminationMatrix3 {F : Type} [Field F] {r : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (D M : ℕ) :
    Matrix (Fin r → Fin (M + 1)) ((Fin r → Fin (D + 1)) × Fin (D + 1)) F :=
  Matrix.of fun γ col => ((∏ i, f i ^ (col.1 i : ℕ)) * X j ^ (col.2 : ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))

def dehomogenizedPoly {κ τ F : Type} [Field F] [DecidableEq τ] {r : ℕ} (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s})
    (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) : MvPolynomial (Fin r) F :=
  aeval (Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)) (R (.inr (e i).1))

def NormalizedHeightBound : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) (s : τ),
  Fintype.card (κ ⊕ τ) ≤ n → z s = 1 → (c = 0 ∨ ∃ k, c k = 1) → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    logHeight z ≤ isolatedPointHeightFactor n * (logHeight c + finrank ℚ F)

def NormalizedCaseReduction : Prop := NormalizedHeightBound → IsolatedPointHeightBound

def DehomogenizedRootsNondegenerate : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  z s = 1 → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    (∀ i, eval (fun i => z (e i).1) (dehomogenizedPoly c s e S.R i) = 0) ∧
      (Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (dehomogenizedPoly c s e S.R i))).det ≠ 0

def DehomogenizedDegreeBound : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i, (dehomogenizedPoly c s e S.R i).totalDegree ≤ n

def DehomogenizedCoeffBound : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s})
  (v : AbsoluteValue F ℝ), Fintype.card (κ ⊕ τ) ≤ n → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i γ,
    v ((dehomogenizedPoly c s e S.R i).coeff γ) ≤ coeffBound4 n * max 1 (⨆ k, v (c k)) ^ n ∧
      (IsNonarchimedean v → v ((dehomogenizedPoly c s e S.R i).coeff γ) ≤ max 1 (⨆ k, v (c k)) ^ n)

def MonomialCountInequality : Prop := ∀ r n : ℕ, 1 ≤ n →
  Fintype.card (Fin r → Fin (rowDegreeBound r n + 1)) < Fintype.card ((Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1))

def EliminationPolynomialExists : Prop := ∀ (F : Type) [Field F] (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F) (a : Fin r → F)
  (j : Fin r), 1 ≤ n → (∀ i, (f i).totalDegree ≤ n) → (∀ i, eval a (f i) = 0) →
  (Matrix.of fun i k => eval a (pderiv k (f i))).det ≠ 0 →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.eval (a j) = 0 ∧ ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (importedIteratedJumpAckermannBound : Fin m → Fin r → Fin (rowDegreeBound r n + 1))
        (sigmaMatrices : Fin m → (Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1)), m ≤ minorSizeBound r n ∧
        (p.coeff k = ((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices).det ∨
          p.coeff k = -((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices).det)

def EliminationPolynomialReduction : Prop := MonomialCountInequality → ExistsKernelVectorOfSignedMinors → vanishingCoefficientAtSimpleZero → EliminationPolynomialExists

def EliminationEntryNormBound : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (A : ℝ), 1 ≤ A → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ A) → ∀ γ col,
    v (eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n) γ col) ≤ ((n + 1) ^ r * A) ^ (r * degreeBound13 r n)

def NonarchimedeanEliminationEntryBound : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ)
  (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (A : ℝ), IsNonarchimedean v → 1 ≤ A → (∀ i γ, v ((f i).coeff γ) ≤ A) →
    ∀ γ col, v (eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n) γ col) ≤ A ^ (r * degreeBound13 r n)

def NonarchDetBound : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (m : ℕ) (M : Matrix (Fin m) (Fin m) F)
  (x : ℝ), IsNonarchimedean v → 1 ≤ x → (∀ i j, v (M i j) ≤ x) → v M.det ≤ x ^ m

def MinorAbsBound : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (B : ℝ), 1 ≤ n → 1 ≤ B → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ coeffBound4 n * B ^ n) →
  ∀ (m : ℕ) (importedIteratedJumpAckermannBound : Fin m → Fin r → Fin (rowDegreeBound r n + 1))
    (sigmaMatrices : Fin m → (Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1)), m ≤ minorSizeBound r n →
    v ((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices).det ≤ minorConstant r n * B ^ minorExponent r n ∧
      (IsNonarchimedean v → (∀ i γ, v ((f i).coeff γ) ≤ B ^ n) →
        v ((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices).det ≤ B ^ minorExponent r n)

def MinorAbsBoundReduction : Prop := EliminationEntryNormBound → NonarchimedeanEliminationEntryBound → NonarchDetBound → MinorAbsBound

def PolynomialRootHeightBound4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (a : F), p ≠ 0 → p.eval a = 0 →
  logHeight ![a, 1] ≤ logHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) + finrank ℚ F * Real.log 2

def HeightFromPlaceBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (u : ι → F)
  (b : κ → F) (A : ℝ) (E : ℕ), 1 ≤ A →
  (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), ∀ k, v (u k) ≤ A * max 1 (⨆ i, v (b i)) ^ E) →
  (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), ∀ k, v (u k) ≤ max 1 (⨆ i, v (b i)) ^ E) →
    logHeight u ≤ finrank ℚ F * Real.log A + E * logHeight (Sum.elim (fun _ : Unit => (1 : F)) b)

def HeightPrependOneEq : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (b : κ → F),
  (b = 0 ∨ ∃ k, b k = 1) → logHeight (Sum.elim (fun _ : Unit => (1 : F)) b) = logHeight b

def CoordinateHeightByPairHeights : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Type) [Fintype τ] (z : τ → F) (s : τ), z s = 1 →
  logHeight z ≤ ∑ t, logHeight ![z t, 1]

def LogMinorConstantBound : Prop := ∀ r n : ℕ, 1 ≤ n → r + 1 ≤ n →
  Real.log (minorConstant r n) ≤ (minorSizeBound r n * (r * (rowDegreeBound r n + 1)) + r * degreeBound13 r n * minorSizeBound r n * (2 * n * (n + 1)) : ℕ)

def ExponentFitsHeightConstant : Prop := ∀ n r : ℕ, 1 ≤ n → r + 1 ≤ n →
  r * minorExponent r n ≤ isolatedPointHeightFactor n ∧
    r * (minorSizeBound r n * (r * (rowDegreeBound r n + 1)) + r * degreeBound13 r n * minorSizeBound r n * (2 * n * (n + 1)) + 1) ≤ isolatedPointHeightFactor n

def HeightBoundFromEliminationEstimates : Prop := DehomogenizedRootsNondegenerate → DehomogenizedDegreeBound → DehomogenizedCoeffBound → EliminationPolynomialExists → MinorAbsBound → PolynomialRootHeightBound4 →
  HeightFromPlaceBounds → HeightPrependOneEq → CoordinateHeightByPairHeights → LogMinorConstantBound → ExponentFitsHeightConstant → NormalizedHeightBound

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
