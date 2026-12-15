/- Reading edition
Combines conditional reductions from uniform abc estimates to height bounds for S-unit,
superelliptic, Thue–Mahler and generalized Fermat equations and exponent bounds for
polynomial perfect powers.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain Module Polynomial StatementData

def homogeneousEval2 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def projectiveRootCount {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def IntegralEllipticPointBound : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def ThueHeightBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ projectiveRootCount ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → homogeneousEval2 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def ThueMahlerHeightBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ projectiveRootCount ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      homogeneousEval2 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def PolynomialPowerExponentBound : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def UniformAbcImpliesEllipticPointBound : Prop := Uniform3 → IntegralEllipticPointBound

def UniformAbcImpliesThueBound : Prop := Uniform3 → ThueHeightBound

def UniformAbcImpliesThueMahlerBound : Prop := Uniform3 → ThueMahlerHeightBound

def UniformAbcImpliesExponentBound : Prop := Uniform3 → PolynomialPowerExponentBound

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def normalizedLogNormSum (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def IsSIntegral (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def IsSUnit (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def HasPowerValuationsOutside (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def IsPrimitiveOutside (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def coefficientHeightSum (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def SUnitEquationBoundAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      IsSUnit S u → IsSUnit S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)

def SUnitEquationBound : Prop := ∀ d, ∃ c, SUnitEquationBoundAt d c

def AbcAtOneImpliesSUnitBound : Prop := UniformAbcAt 1 → SUnitEquationBound

def SuperellipticHeightBoundAt (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      IsSIntegral S x → IsSIntegral S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)

def SuperellipticHeightBounds : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, SuperellipticHeightBoundAt d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, SuperellipticHeightBoundAt d k {2} c)

def UniformAbcImpliesSuperelliptic : Prop := Uniform3 → SuperellipticHeightBounds

def BinaryFormHeightBoundAt (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ projectiveRootCount (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → IsSUnit S w → z ≠ 0 →
      IsSIntegral S x → IsSIntegral S z → homogeneousEval2 n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (normalizedLogNormSum S + ht μ) +
        c * (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)|)

def BinaryFormHeightBound : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, BinaryFormHeightBoundAt d n ε c

def UniformAbcImpliesBinaryFormBound : Prop := Uniform3 → BinaryFormHeightBound

def GeneralizedFermatBoundAt (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      IsSIntegral S x → IsSIntegral S y → IsSIntegral S z → IsPrimitiveOutside S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)

def GeneralizedFermatBound2 : Prop := ∀ d, ∃ K, GeneralizedFermatBoundAt d K

def AbcImpliesGeneralizedFermatBound : Prop := UniformAbcAt (1 / 50) → GeneralizedFermatBound2

def BoundedPowerClassRepresentative : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → HasPowerValuationsOutside S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * normalizedLogNormSum S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def SimpleExtensionDiscriminantBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def SUnitBoundOfHeightConductor : Prop := ∀ (d : ℕ) (A : ℝ), FieldInequalityAt d 1 A → SUnitEquationBoundAt d (|A| + 5)

def SplitCubicHeightBoundAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      IsSIntegral S x → IsSIntegral S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)

def ThreeSquareDifferencesBoundAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      IsSIntegral S α₁ → IsSIntegral S α₂ → IsSIntegral S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)

def ThreeSquaresOfSUnitBound : Prop := SUnitEquationBound → ∀ d, ∃ c, ThreeSquareDifferencesBoundAt d c

def SplitCubicOfThreeSquares : Prop :=
  BoundedPowerClassRepresentative → SimpleExtensionDiscriminantBound → (∀ d, ∃ c, ThreeSquareDifferencesBoundAt d c) →
      ∀ d, ∃ c, SplitCubicHeightBoundAt d c

def HyperellipticOfSplitCubic : Prop :=
  BoundedPowerClassRepresentative → SimpleExtensionDiscriminantBound → (∀ d, ∃ c, SplitCubicHeightBoundAt d c) →
    ∀ d k, 3 ≤ k → ∃ c, SuperellipticHeightBoundAt d k {2} c

def TwoPowerDifferencesBoundAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → IsSIntegral S x → x ≠ e₁ → x ≠ e₂ →
      HasPowerValuationsOutside S m (x - e₁) → HasPowerValuationsOutside S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)

def TwoPowerBoundOfHeightConductor : Prop := ∀ (d : ℕ) (A : ℝ), FieldInequalityAt d (1 / 4) A →
    TwoPowerDifferencesBoundAt d (20 * |A| + 100)

def SuperellipticOfTwoPowerDifferences : Prop :=
  SimpleExtensionDiscriminantBound → (∀ d, ∃ c, TwoPowerDifferencesBoundAt d c) →
    ∀ d k, 2 ≤ k → ∃ c, SuperellipticHeightBoundAt d k {m | 3 ≤ m} c

def BinaryFormReductionOfDiscriminant : Prop := SimpleExtensionDiscriminantBound → UniformAbcImpliesBinaryFormBound

def FermatBoundOfHeightConductor : Prop := ∀ (d : ℕ) (A : ℝ), FieldInequalityAt d (1 / 50) A →
    GeneralizedFermatBoundAt d (1000 * |A| + 5000)

def EllipticPointsOfCubicBound : Prop := (∃ c, SuperellipticHeightBoundAt 1 3 {2} c) → IntegralEllipticPointBound

def ThueOfRationalBinaryFormBound : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, BinaryFormHeightBoundAt 1 n 1 c) → ThueHeightBound

def ThueMahlerOfRationalBinaryFormBound : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, BinaryFormHeightBoundAt 1 n 1 c) → ThueMahlerHeightBound

def ExponentBoundOfTwoPowerDifferences : Prop := SimpleExtensionDiscriminantBound → (∀ d, ∃ c,
    TwoPowerDifferencesBoundAt d c) → PolynomialPowerExponentBound

theorem s_unit_bound_of_abc_at_one (h : SUnitBoundOfHeightConductor) : AbcAtOneImpliesSUnitBound := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem superelliptic_of_uniform_abc (h1 : BoundedPowerClassRepresentative) (h2 : SimpleExtensionDiscriminantBound)
    (h3 : SUnitBoundOfHeightConductor)
    (h3a : ThreeSquaresOfSUnitBound) (h4 : SplitCubicOfThreeSquares) (h5 : HyperellipticOfSplitCubic)
    (h6 : TwoPowerBoundOfHeightConductor) (h7 : SuperellipticOfTwoPowerDifferences) : UniformAbcImpliesSuperelliptic := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, h6 d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (s_unit_bound_of_abc_at_one h3 (hU 1 one_pos))))⟩

theorem elliptic_point_bound_of_uniform_abc (h1 : BoundedPowerClassRepresentative) (h2 : SimpleExtensionDiscriminantBound)
    (h3 : SUnitBoundOfHeightConductor)
    (h3a : ThreeSquaresOfSUnitBound) (h4 : SplitCubicOfThreeSquares) (h5 : HyperellipticOfSplitCubic)
    (h6 : TwoPowerBoundOfHeightConductor) (h7 : SuperellipticOfTwoPowerDifferences) (hMulLe33 : EllipticPointsOfCubicBound) :
    UniformAbcImpliesEllipticPointBound := fun hU =>
  hMulLe33 ((superelliptic_of_uniform_abc h1 h2 h3 h3a h4 h5 h6 h7 hU).2 1 3 le_rfl)

theorem binary_form_bound_of_uniform_abc (h2 : SimpleExtensionDiscriminantBound) (h : BinaryFormReductionOfDiscriminant) :
    UniformAbcImpliesBinaryFormBound := h h2

theorem thue_bound_of_uniform_abc (h2 : SimpleExtensionDiscriminantBound) (h : BinaryFormReductionOfDiscriminant)
    (hd : ThueOfRationalBinaryFormBound) :
    UniformAbcImpliesThueBound := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem thue_mahler_bound_of_uniform_abc (h2 : SimpleExtensionDiscriminantBound) (h : BinaryFormReductionOfDiscriminant)
    (hd : ThueMahlerOfRationalBinaryFormBound) : UniformAbcImpliesThueMahlerBound := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem exponent_bound_of_uniform_abc (h2 : SimpleExtensionDiscriminantBound) (h6 : TwoPowerBoundOfHeightConductor)
    (hd : ExponentBoundOfTwoPowerDifferences) : UniformAbcImpliesExponentBound := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, h6 d A hA⟩)

theorem generalized_fermat_bound_of_abc (h : FermatBoundOfHeightConductor) : AbcImpliesGeneralizedFermatBound := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end ArithmeticResults
