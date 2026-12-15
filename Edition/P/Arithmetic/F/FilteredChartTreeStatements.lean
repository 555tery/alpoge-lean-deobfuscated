/- Reading edition
Specifies the Witt identities, filtration bounds, residue formulas, chart tree
constructions, and arithmetic estimates together with implications connecting them.
-/

module
public import P.Arithmetic.F.FilteredChartTreeDefinitions

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial NumberField

def wittCarryScaleIdentity : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] (a b : R),
    (p : R) * signedWittAddCorrection p a b = a ^ p + b ^ p - (a + b) ^ p

def wittCarryProperties : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R],
    (∀ (S : Type) [CommRing S] (f : R →+* S) (a b : R), f (signedWittAddCorrection p a b) = signedWittAddCorrection p (f a) (f b)) ∧
    (∀ a b : R, signedWittAddCorrection p a b = signedWittAddCorrection p b a) ∧
    (∀ c a b : R, signedWittAddCorrection p (c * a) (c * b) = c ^ p * signedWittAddCorrection p a b) ∧
    (∀ r b s : R, signedWittAddCorrection p r b + signedWittAddCorrection p s (r + b) = signedWittAddCorrection p s r + signedWittAddCorrection p (s + r) b) ∧
    ∀ b d : R, (signedWittAddCorrection p (X - C b) (C d)).natDegree ≤ p

def carryScaleImpliesProperties : Prop := wittCarryScaleIdentity → wittCarryProperties

def wittSecondCoeffFormulas : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (x y : WittVector p R),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + signedWittAddCorrection p (x.coeff 0) (y.coeff 0) ∧
      (x * y).coeff 1 =
        x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1

def carryScaleImpliesCoeffFormulas : Prop := wittCarryScaleIdentity → wittSecondCoeffFormulas

def wittChartDifferenceFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (b ρ : WittVector p k), ρ.coeff 0 ≠ 0 →
    wittChartPolynomial p (b + ρ) - wittChartPolynomial p b = C (ρ.coeff 0 ^ p) *
      (C (normalizedSecondCoeff p ρ) + (signedWittAddCorrection p (X - 1 : k[X]) 1).comp (C (ρ.coeff 0)⁻¹ * (X - C (b.coeff 0))))

def wittLawsImplyChartDifference : Prop := wittCarryProperties → wittSecondCoeffFormulas → wittChartDifferenceFormula

def wittLogDerivFactorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u y y' ρ : WittVector p k)
    (m n : ℕ), u.coeff 0 ≠ 0 → ρ * u ^ m = u ^ n * y → y * y' = u →
      u.coeff 0 ^ p * normalizedSecondCoeff p ρ = ((n : k) - m) * u.coeff 1 + y'.coeff 0 ^ p * y.coeff 1

def coeffFormulasImplyLogDerivIdentity : Prop := wittSecondCoeffFormulas → wittLogDerivFactorization

def weightedFiltrationClosure : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A),
    (∀ (n : ℕ) (z : ℤ), (z : A) ∈ F.level n) ∧
    (∀ (m j : ℕ) (a : A), a ∈ F.level m → a ^ j ∈ F.level (j * m)) ∧
    ∀ (α : Type) (s : Finset α) (f : α → A) (e : α → ℕ), (∀ i ∈ s, f i ∈ F.level (e i)) →
      ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i)

def polynomialLevelAxioms : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A),
    Monotone (polynomialLevel F) ∧ (1 : A[X]) ∈ polynomialLevel F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ polynomialLevel F m → H ∈ polynomialLevel F n →
        G * H ∈ polynomialLevel F (m + n)

def polynomialLevelOperations : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A),
    (X : A[X]) ∈ polynomialLevel F 1 ∧
    (∀ (n : ℕ) (a : A), a ∈ F.level n → C a ∈ polynomialLevel F n) ∧
    (∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G.map (Int.castRingHom A) ∈ polynomialLevel F n) ∧
    (∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ polynomialLevel F n → G.eval b ∈ F.level n) ∧
    ∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ polynomialLevel F n →
      G /ₘ (X - C b) ∈ polynomialLevel F n

def closureImpliesPolynomialOperations : Prop := weightedFiltrationClosure → polynomialLevelOperations

def filteredInverseModLinearProduct : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A) (α : Type)
    (s : Finset α) (b ν : α → A) (Q : A[X]) (r e e' : ℕ), s.card ≤ r → Q ∈ polynomialLevel F e →
    (∀ i ∈ s, ν i ∈ F.level e') → (∀ i ∈ s, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ polynomialLevel F (r * (e + e')), (∏ i ∈ s, (X - C (b i))) ∣ 1 - V * Q

def polyLawsImplyFilteredInverse : Prop := polynomialLevelAxioms → polynomialLevelOperations → filteredInverseModLinearProduct

def filteredInversePowerLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) (P Q V : A[X]) (c e : ℕ), V ∈ polynomialLevel F c →
    Q ∈ polynomialLevel F e → P ∣ 1 - V * Q →
      ∃ V' ∈ polynomialLevel F (4 * p * (c + e)), P ^ (p + 1) ∣ 1 - V' * Q ^ (p + 1)

def filtrationLawsImplyInverseLift : Prop := weightedFiltrationClosure → polynomialLevelAxioms → polynomialLevelOperations → filteredInversePowerLift

def filteredRecurrenceBound : Prop :=
  ∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (G : AlgebraFiltration k B) (σ : Type)
    [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (χ : σ → ℕ → B) (τ : (σ → ℕ) → B) (c₀ c₁ : ℕ),
    (∀ c i, i < n c → χ c i ∈ G.level c₀) →
    (∀ (β : σ → ℕ) (c : σ), τ (β + Pi.single c (n c)) =
      -∑ i ∈ Finset.range (n c), χ c i * τ (β + Pi.single c i)) →
    (∀ β : σ → ℕ, (∀ c, β c < n c) → τ β ∈ G.level c₁) →
      ∀ β : σ → ℕ, τ β ∈ G.level (c₁ + c₀ * ∑ c, β c)

def dividedDifferenceProperties : Prop :=
  (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A) (L : List A)
    (G : A[X]) (n : ℕ), (∀ b ∈ L, b ∈ F.level 1) → G ∈ polynomialLevel F n →
      dividedDifference L G ∈ F.level n) ∧
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (L : List A) (G : A[X]),
    f (dividedDifference L G) = dividedDifference (L.map f) (G.map f)

def polyOpsImplyDividedDifferenceLaws : Prop := polynomialLevelOperations → dividedDifferenceProperties

def residueInverseLinearProduct : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    IsResidueFunctional k R x B → ∀ L : List k, L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0

def residueDividedDifferenceFormula : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    IsResidueFunctional k R x B → ∀ (L : List k) (G : k[X]), (∀ b ∈ L, b ∈ B) →
      R (aeval x G / aeval x (linearFactorProduct L)) = dividedDifference L G

def inverseResidueImpliesDividedDiff : Prop := residueInverseLinearProduct → residueDividedDifferenceFormula

def residueWithRegularDenominator : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    IsResidueFunctional k R x B → ∀ (L : List k) (G V Q : k[X]), (∀ b ∈ L, b ∈ B) →
      (∀ b ∈ B, Q.eval b ≠ 0) → linearFactorProduct L ∣ 1 - V * Q →
        R (aeval x G / (aeval x (linearFactorProduct L) * aeval x Q)) = dividedDifference L (G * V)

def dividedDiffImpliesRegularDenomFormula : Prop := residueDividedDifferenceFormula → residueWithRegularDenominator

def affineResidueSum : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ι : Type) (res : k → K →ₗ[k] k) (t : K),
    (∀ c, IsResidueFunctional k (res c) t {c}) → ∀ (a : ι → k) (s : Finset ι) (b ρ : k),
      Set.InjOn a s → ρ ≠ 0 →
        IsResidueFunctional k (ρ⁻¹ • ∑ i ∈ s, res (a i)) ((t - algebraMap k K b) / algebraMap k K ρ)
          ((fun i => (a i - b) / ρ) '' s)

def separatedSplitBounds : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      HasSeparatedSplits v a (Fintype.card ι) ∧ (IsNonarchimedean v → HasSeparatedSplits v a 1)

def chartTreeFromSeparatedSplits : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L) (scaleLow κ : ℝ), Function.Injective a → scaleLow ≤ κ → HasSeparatedSplits v a scaleLow →
    (∀ x y : L, v y ≤ scaleLow * v x → v (x + y) ≤ κ * v x) →
      ∀ i, ShiftChainCondition (boundedRatios v a κ) Finset.univ i

def nonarchimedeanChartTree : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a → IsNonarchimedean v →
      ∀ i, ShiftChainCondition (boundedRatios v a 1) Finset.univ i

def chartTreeCardAddOne : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ∀ i, ShiftChainCondition (boundedRatios v a (Fintype.card ι + 1)) Finset.univ i

def chartFactorProperties : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r : ι × ι × ι × ι → R)
      (T : Finset ι) (i j l : ι), (chartFactor r T i j l).map f = chartFactor (f ∘ r) T i j l) ∧
    (∀ (k : Type) [Field k] (a : ι → k) (T : Finset ι) (i j l l' : ι), Function.Injective a →
      i ≠ j → i ∈ T → l ≠ l' →
        (chartFactor (differenceRatio a) T i j l').eval (differenceRatio a (l, i, j, i)) *
          (if l' ∈ T then differenceRatio a (j, i, l, l') else differenceRatio a (l', i, l', l)) = 1) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (a : ι → k) (T : Finset ι) (i j l : ι)
      (t : K), Function.Injective a → i ≠ j → i ∈ T →
        aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
            (chartFactor (differenceRatio a) T i j l) =
          if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
          else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i)) ∧
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AlgebraFiltration k A)
      (r : ι × ι × ι × ι → A) (T : Finset ι) (i j l : ι),
      (l ∈ T → r (l, i, j, i) ∈ F.level 1) → (l ∉ T → r (j, i, l, i) ∈ F.level 1) →
        chartFactor r T i j l ∈ polynomialLevel F 2

def chartTreeResidueSumBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (ι : Type) [Fintype ι]
    [DecidableEq ι] (Ω : Type) (F : AlgebraFiltration k (Ω → k)) (a : ι → Ω → WittVector p k)
    (K : Ω → Type) [∀ ω, Field (K ω)] [∀ ω, Algebra k (K ω)] (t H : ∀ ω, K ω)
    (res : ∀ ω, k → K ω →ₗ[k] k) (ub : Ω → k) (Q : Set (ι × ι × ι × ι)) (n : ℕ),
    (∀ ω, Function.Injective fun l => (a l ω).coeff 0) →
    (∀ ω c, IsResidueFunctional k (res ω c) (t ω) {c}) →
    (∀ q ∈ Q, (fun ω => differenceRatio (fun l => (a l ω).coeff 0) q) ∈ F.level 1) →
    ub ∈ F.level p →
    (∀ i j, i ≠ j → (fun ω => ub ω * normalizedSecondCoeff p (a j ω - a i ω)) ∈ F.level (2 * p)) →
    (∀ T i j, GaussianRayAgreement Q T i j → ∃ G ∈ polynomialLevel F n, ∀ ω,
      H ω * algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0) ^ (p + 1) *
          aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
              algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
            (factorProduct2 (differenceRatio fun l => (a l ω).coeff 0) T i j) ^ (p + 1) =
        aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
            algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
          (G.map (Pi.evalRingHom (fun _ => k) ω))) →
    ∀ T i, ShiftChainCondition Q T i →
      (fun ω => ub ω * ∑ l ∈ T, res ω ((a l ω).coeff 0)
          (H ω * aeval (t ω) (wittChartPolynomial p (a l ω) - wittChartPolynomial p (a i ω)))) ∈
        F.level (n + (20 * Fintype.card ι ^ 2 + 3) * p)

def chartLawsImplyResidueBound : Prop :=
  wittCarryProperties → wittSecondCoeffFormulas → wittChartDifferenceFormula → weightedFiltrationClosure → polynomialLevelAxioms →
    polynomialLevelOperations → filteredInverseModLinearProduct → filteredInversePowerLift → dividedDifferenceProperties → residueWithRegularDenominator →
      affineResidueSum → chartFactorProperties → chartTreeResidueSumBound

def integerRatioPlaceLogIdentity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U q : ℕ), 0 < U → 0 < q →
    -(∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) +
        ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F)))) =
      Module.finrank ℚ F * (Real.log q - 2 * Real.log U)

def boundedIntegerRescaling : Prop :=
  ∀ (s x : ℝ) (R : ℕ), 0 < s → s < 1 → 0 < x → |Real.log x| ≤ R * |Real.log s| →
    ∃ e : ℤ, |e| ≤ R ∧ s ≤ x * s ^ (-e) ∧ x * s ^ (-e) ≤ 1

def placeScalingMultipleExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (μ : Type) [Fintype μ] (x : μ → F)
    (S : Finset (FinitePlace F)) (C₁ J : ℝ) (R n : ℕ), 0 < R → 0 < n → (∀ m, x m ≠ 0) →
    (∀ m, Height.logHeight₁ (x m) ≤ C₁ * J) →
    ∃ U : ℕ, 0 < U ∧ n ∣ U ∧
      (∀ w ∈ S, w (U : F) < 1 ∧ ∀ m, |Real.log (w (x m))| ≤ R * |Real.log (w (U : F))|) ∧
      (∀ v : InfinitePlace F, 1 < v (U : F) ∧
        ∀ m, |Real.log (v (x m))| ≤ R * Real.log (v (U : F))) ∧
      Real.log U ≤ 2 * Fintype.card μ * C₁ * J / R +
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + Real.log n + Real.log 3

def integerPowerUpperApproximation : Prop :=
  ∀ (k : ℕ) (lam δ J : ℝ), 0 < k → 0 < δ → 0 ≤ J → Real.exp (δ * J) ≤ lam →
    ∃ q : ℕ, 1 ≤ q ∧ lam ≤ (q : ℝ) ^ (2 * k) ∧ (q : ℝ) ^ (2 * k) ≤ 4 ^ k * lam ∧
      δ * J / (2 * k) ≤ Real.log q ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → Real.exp (C₀ * J) ≤ (q : ℝ) ^ ⌈2 * k * C₀ / δ⌉₊

def exponentialPowerSandwich : Prop :=
  ∀ (k : ℕ) (δ J : ℝ), 0 < k → 4 * k * Real.log 2 ≤ δ * J →
    ∃ q : ℕ, 2 ≤ q ∧ Real.exp (δ * J / (4 * k)) ≤ q ∧ (q : ℝ) ^ (2 * k) ≤ Real.exp (δ * J) ∧
      Real.exp (δ * J) ≤ (q : ℝ) ^ (4 * k)

def integerPowerApproximationBounds : Prop := integerPowerUpperApproximation ∧ exponentialPowerSandwich

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
