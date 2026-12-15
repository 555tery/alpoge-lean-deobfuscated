/- Reading edition
Defines local good reduction conditions and explicit constants for conditional height
bounds on root cross ratios, rescaled polynomials, Weierstrass models and elliptic
j-invariants.
-/

import P.AdditionalResults.M.MathlibSingleModuleBridge

namespace ArithmeticCore.GoodReduction2

open NumberField IsDedekindDomain Module Polynomial Real StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

noncomputable def normalizedLogNormSum4 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def HeightConductorBoundsUpTo (D : ℕ) (ε : ℝ) (A : ℕ) : Prop := 0 ≤ ε ∧ ε ≤ A ∧ ∀ d ≤ D, FieldInequalityAt d ε A

def descentDiscriminantFactor (N : ℕ) : ℕ := 2 * (N ^ N) ^ 2 * (N ^ N + 1)

noncomputable def discriminantHeightBound2 (F : Type) [Field F] [NumberField F] (D : ℕ) (ε : ℝ) (A : ℕ) (N : ℝ) : ℝ :=
  (1 + ε) * N + A * (1 + descentDiscriminantFactor D * (log |(discr F : ℝ)| + finrank ℚ F * N))

def rescaledRootHeightFactor (m n D A : ℕ) : ℕ :=
  (2 * n + 2 * m * D) * (2 + A + A * descentDiscriminantFactor D * D) + m * D ^ 2 * (D + 2 + 2 * D * descentDiscriminantFactor D)

def rescaledCoeffHeightFactor (m n d A : ℕ) : ℕ := 2 ^ n * (n * rescaledRootHeightFactor m n (m * n.factorial * d) A + 1)

def HasProjectiveGoodReductionAt (n : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (a b c d u : F) (g : (v.valuation F).valuationSubring[X]), a * d - b * c ≠ 0 ∧
    g.map (ValuationSubring.subtype _) =
      C u * ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i) ∧
    (g.map (IsLocalRing.residue _)).Separable ∧ n ≤ (g.map (IsLocalRing.residue _)).natDegree + 1

noncomputable def normalizedAffineTransform (m : ℕ) (f : F[X]) (t c : F) : F[X] :=
  C (t ^ (m * f.natDegree))⁻¹ * f.comp (C (t ^ m) * X + C c)

def HasRescaledGoodReductionAt (m : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ t c, t ≠ 0 ∧ (∀ i, v.valuation F ((normalizedAffineTransform m f t c).coeff i) ≤ 1) ∧
    v.valuation F (normalizedAffineTransform m f t c).discr = 1

def HasWeierstrassGoodReductionAt (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, (∀ a ∈ [(C • W).a₁, (C • W).a₂, (C • W).a₃, (C • W).a₄, (C • W).a₆],
    v.valuation F a ≤ 1) ∧ v.valuation F (C • W).Δ = 1

def RootCrossRatioHeightBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (f : F[X]) (ε : ℝ) (A : ℕ) (x : Fin 4 → K),
  HeightConductorBoundsUpTo (n ^ 4 * finrank ℚ F) ε A → f.natDegree ≤ n → (∀ v ∉ S, HasProjectiveGoodReductionAt n f v) →
      Function.Injective x →
  (∀ i, aeval (x i) f = 0) → ht ((x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))) ≤
    discriminantHeightBound2 F (n ^ 4 * finrank ℚ F) ε A (normalizedLogNormSum4 S)

def RescaledPolynomialHeightBound (B : ℕ → ℕ → ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (f : F[X]), P (f.natDegree.factorial * finrank ℚ F) → m ≠ 0 →
  f.Monic → (∀ v ∉ S, HasRescaledGoodReductionAt m f v) → ∃ t c, t ≠ 0 ∧ ∀ i, ht ((normalizedAffineTransform m f t c).coeff i) ≤
    B m f.natDegree (finrank ℚ F) * (1 + normalizedLogNormSum4 S + log |(discr F : ℝ)|)

def WeierstrassModelHeightBound (B : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), P (6 * finrank ℚ F) →
  (∀ v ∉ S, HasWeierstrassGoodReductionAt W v) → ∃ C : WeierstrassCurve.VariableChange F, (C • W).a₁ = 0 ∧ (C • W).a₃ = 0 ∧
    ∀ a ∈ [(C • W).a₂, (C • W).a₄, (C • W).a₆],
      ht a ≤ B (finrank ℚ F) * (1 + normalizedLogNormSum4 S + log |(discr F : ℝ)|)

def EllipticJHeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (W : WeierstrassCurve F) [W.IsElliptic] (ε : ℝ) (A : ℕ),
  (HeightConductorBoundsUpTo (6 * finrank ℚ F) ε A → (∀ v ∉ S, HasWeierstrassGoodReductionAt W v) →
    ht W.j ≤ 6 * discriminantHeightBound2 F (6 * finrank ℚ F) ε A (normalizedLogNormSum4 S + log 2) + 10) ∧
  (HeightConductorBoundsUpTo (finrank ℚ F) ε A → W.twoTorsionPolynomial.toPoly.Splits → (∀ v ∉ S, v.valuation F W.j ≤ 1) →
    ht W.j ≤ 6 * ((1 + ε) * (normalizedLogNormSum4 S + log 2) + A * (1 + log |(discr F : ℝ)|)) + 10)

def IntegralAndThueCorollaries : Prop := RootCrossRatioHeightBound ∧ EllipticJHeightBounds ∧
  (∀ ε A, RescaledPolynomialHeightBound (rescaledCoeffHeightFactor · · · A) (HeightConductorBoundsUpTo · ε A) ∧
    WeierstrassModelHeightBound (2 * rescaledCoeffHeightFactor 2 3 · A) (HeightConductorBoundsUpTo · ε A)) ∧
  (WeakEffectiveUniformAbc → ∃ B : ℕ → ℕ, Computable B ∧ RescaledPolynomialHeightBound (fun m n d => B (m + n + d)) (fun _ => True) ∧
    WeierstrassModelHeightBound B fun _ => True)

end ArithmeticCore.GoodReduction2
