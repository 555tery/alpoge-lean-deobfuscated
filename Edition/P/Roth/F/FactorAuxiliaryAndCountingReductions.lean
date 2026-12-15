/- Reading edition
Defines arithmetic and Witt polynomial hypotheses and combines them with parameter choices
and dimension estimates to derive auxiliary existence and truncated counting reductions.
-/

module
public import P.Roth.T.TruncatedCountingAuxiliaryFramework
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def wittFactorRelations (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    CoordinateFamily p (FactorRelationIdx R) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n) :=
  fun j => aeval (wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)) (factorRelations F R j)

def renameBinaryToFactorSystem (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure
        p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorSystemVar R => n) :=
  rename fun v => (⟨(binaryVarEmbedding R v.1.1, v.1.2), v.2⟩ : CoordIndex (fun _ : FactorSystemVar R => n))

def valueSlotWeight (R : ℕ) : FactorSystemVar R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0

def commonPrimePowerDividesLeading : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ evalBinary F x y → (l : ℤ) ^ k ∣ evalBinary F 1 0

def factorSplittingProperties : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    leadingCofactorOfY a₀ y m * leadingDivisorOfY a₀ y m = y.natAbs ∧ leadingDivisorOfY a₀ y m ∣ a₀.natAbs ∧
        coprimePartOfValue a₀ y m ∣ m.natAbs ∧
      m.natAbs / coprimePartOfValue a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (coprimePartOfValue a₀ y m) (leadingCofactorOfY a₀ y m)

def groupedExponentBounds : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    groupedExponent r v ≤ r ^ 2 ∧ groupedExponent2 r v * groupedExponent r v ≤ v ∧
      (v : ℝ) - ((groupedExponent2 r v * (groupedExponent r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r

def primePowerGroupProperties : Prop :=
  groupedExponentBounds → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, primePowerGroup r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (primePowerGroup r e a₀ y m)
        (primePowerGroup r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (primePowerGroup r e a₀ y m) (leadingCofactorOfY a₀ y m)

def primePowerGroupLogBound : Prop :=
  groupedExponentBounds → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (coprimePartOfValue a₀ y m) - truncatedLogCounting (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r e a₀ y m)

def factorThresholdInequality : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M hLabelCoord G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ hLabelCoord →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * hLabelCoord + ((t₀ : ℝ) - 2) * G

def wittProductCoeffDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) i) ^ e * wittVariables p dep
        (PrimeCoordinates.PrimeFieldClosure p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : CoordIndex dep) : CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) dep) ^
        ((e - j) * p ^ j)}

def boundedGraphApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))
    (E lam s M : ℝ) (τ : FactorSystemVar R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    E ≤ k → A ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (binaryFormWittEval p n F) t →
        0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ⊓
        weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        weightAtLeast p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (valueSlotWeight R) ((t : ℝ) - 1),
      renameBinaryToFactorSystem p n R A - P ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) *
        weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k

def frobeniusYFactorReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n), 1 ≤ n → K ≤ k →
    B ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((k - K : ℕ) : ℝ) →
    wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (FactorSystemVar R) ℤ)) ^ K * B ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) :
              MvPolynomial (FactorSystemVar R) ℤ)) ^ K} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F)) *
            weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k

def frobeniusGroupPowerReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n), 1 ≤ n →
        ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 E ⊓
      weightAtLeast p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (valueSlotWeight R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e,
              0)) : MvPolynomial (FactorSystemVar R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F)) *
            weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k

def frobeniusXYNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorSystemVar (r ^ 2 + 1) =>
        n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (factorSystemPoint r F x y))
      (wittFrobeniusSubstitution p (fun _ : FactorSystemVar (r ^ 2 + 1) => n) (PrimeCoordinates.PrimeFieldClosure p)
          (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0

def factorAuxAssembly : Prop :=
  SquarefreeReductionBound → TruncatedWittLinearFactorization → LinearIdealProductTransfer → LinearIdealDerivativeBound →
      HomogeneousFrobeniusCertificate → BinaryHomogeneousBezout → wittProductCoeffDivisibility →
      boundedGraphApproximation → frobeniusYFactorReduction →
    frobeniusGroupPowerReduction → frobeniusXYNonvanishing → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ →
        1 ≤ r → BinaryCertificateParameters n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → CommonWeightedAuxiliaryExists n d e ν → uniformFactorAuxBound n d k r K h e t₀

def binomialDepthTwoSqrtBound : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → ThueSiegelAdmissible 2 d κ → Real.sqrt (2 * d) ≤ κ

def binomialFactorParameterSelection : Prop :=
  BinomialUpperTailScaling → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissible n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      factorParameterConditions n d (truncatedAuxDegreeBound n d t) (factorGroupingRadius n d t) K h e t₀ (κ +
          1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      BinaryCertificateParameters n d (truncatedAuxDegreeBound n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def depthTwoFactorAuxExistence : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      factorParameterConditions 2 d (truncatedAuxDegreeBound 2 d t) (factorGroupingRadius 2 d t) K h e t₀ (κ +
          1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      uniformFactorAuxBound 2 d (truncatedAuxDegreeBound 2 d t) (factorGroupingRadius 2 d t) K h e t₀

def tiltedDepthTwoSqrtBound : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → ThueSiegelAdmissibleChernoff 2 d κ → Real.sqrt (2 * d) ≤ κ

def tiltedFactorParameterSelection : Prop :=
  ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissibleChernoff n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      factorParameterConditions n d (truncatedAuxDegreeBound n d t) (factorGroupingRadius n d t) K h e t₀ (κ +
          1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      BinaryCertificateParameters n d (truncatedAuxDegreeBound n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def truncatedCountAssembly : Prop := commonPrimePowerDividesLeading → factorSplittingProperties →
    groupedExponentBounds → primePowerGroupProperties → primePowerGroupLogBound → factorThresholdInequality →
    primeSelectionToTruncatedCount

theorem binomial_factor_aux_of_estimates (hC : BinomialUpperTailScaling) (hP : binomialFactorParameterSelection)
    (hP2 : depthTwoFactorAuxExistence) (hK : binomialDepthTwoSqrtBound)
    (h5 : BinomialTailAuxiliaryCriterion) (hA : factorAuxAssembly) (h1 : SquarefreeReductionBound) (h2 :
        TruncatedWittLinearFactorization) (h4 : LinearIdealProductTransfer) (h6 : LinearIdealDerivativeBound)
    (h7 : HomogeneousFrobeniusCertificate) (hAuxBound : BinaryHomogeneousBezout) (hW : wittProductCoeffDivisibility)
        (hGrowth : boundedGraphApproximation) (hY : frobeniusYFactorReduction) (hE : frobeniusGroupPowerReduction)
    (hPowerLowerBound : frobeniusXYNonvanishing) : binomialFactorAuxExistence := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have hRBound2 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ factorGroupingRadius n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6 h7 hAuxBound hW hGrowth hY hE hPowerLowerBound n d _ _ K h e t₀ ν hd ht hr hA' hRBound2
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem tilted_factor_aux_of_estimates (hP : tiltedFactorParameterSelection) (hP2 : depthTwoFactorAuxExistence)
    (hK : tiltedDepthTwoSqrtBound) (h5 : LambdaAuxiliaryCriterion)
    (hA : factorAuxAssembly) (h1 : SquarefreeReductionBound) (h2 : TruncatedWittLinearFactorization) (h4 :
        LinearIdealProductTransfer) (h6 : LinearIdealDerivativeBound) (h7 : HomogeneousFrobeniusCertificate)
    (hAuxBound : BinaryHomogeneousBezout) (hW : wittProductCoeffDivisibility) (hGrowth : boundedGraphApproximation)
        (hY : frobeniusYFactorReduction) (hE : frobeniusGroupPowerReduction) (hPowerLowerBound :
        frobeniusXYNonvanishing) :
    factorAuxExistenceFor SimpleOrSqrtKappa := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have hRBound2 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ factorGroupingRadius n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6 h7 hAuxBound hW hGrowth hY hE hPowerLowerBound n d _ _ K h e t₀ ν hd ht hr hA' hRBound2
        (h5 n d e ν lam hA'.1 he hl hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem truncated_count_of_factor_estimates (hL : truncatedCountAssembly) (h1 : commonPrimePowerDividesLeading)
    (h2 : factorSplittingProperties) (h3 : groupedExponentBounds) (h4 : primePowerGroupProperties) (h5 :
    primePowerGroupLogBound)
    (h6 : factorThresholdInequality) : primeSelectionToTruncatedCount := hL h1 h2 h3 h4 h5 h6

end ArithmeticCore.Roth2
