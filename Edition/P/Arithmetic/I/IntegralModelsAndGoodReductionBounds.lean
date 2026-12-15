/- Reading edition
Defines quantitative statements for integral models, bounded integral solutions of
homogenized equations, polynomial norms, and preservation of irreducibility and common
divisor bounds under reduction.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialHeightReduction

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials IsDedekindDomain
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open D (depthTwo wittConstCoeff scaledPrimeThreshold evalBivariate8)
open HeightElimination (logHouse)

def base_proof (a N d : ℕ) : ℝ := 30 * a * N ^ 2 * d

section
variable {F : Type} [Field F] [NumberField F]
def Control (G : (𝓞 F)[X][X]) (Λ : ℝ) : Prop := ∀ i j, logHouse ((G.coeff i).coeff j) ≤ Λ
abbrev up (G : (𝓞 F)[X][X]) : F[X][X] := G.map (mapRingHom (algebraMap (𝓞 F) F))
end

def ImportedModel : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Module.finrank ℚ F = d → MonicRelationDegreeConditions a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  evalBivariate8 G t s = 0 →
  ∃ (ParameterInputIndex : (𝓞 F)[X][X]) (l' j : ℕ) (s' : F), RectangleRepresentation a N ParameterInputIndex ∧
      MonicRelationDegreeConditions a N l' (up ParameterInputIndex) ∧
    Irreducible ((up ParameterInputIndex).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    Control ParameterInputIndex (base_proof a N d ^ 3 * (1 + coefficientHeightSum2 G)) ∧ Real.log (l' + 1) ≤
        Real.log (l + 1) + base_proof a N d * (1 + coefficientHeightSum2 G) ∧
    evalBivariate8 (up ParameterInputIndex) (t + j) s' = 0 ∧ j ≤ d ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def Construction3 : Prop := ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), Module.finrank ℚ F = d → 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Y →
  ∃ x w u1 hTransBound m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + hTransBound * w ∧
    logHouse x ≤ StatementData.ht t + (10 * m * d) ^ 3 * Y ∧ m * logHouse w ≤ StatementData.ht t + (10 * m * d) ^ 3 * Y ∧
    logHouse u1 ≤ StatementData.ht t + (10 * m * d) ^ 3 * Y ∧ logHouse hTransBound ≤ StatementData.ht t + (10 * m * d) ^ 3 * Y ∧
    logHouse m0 ≤ (10 * m * d) ^ 3 * Y ∧ d * (StatementData.ht t - 1) ≤ integerLogHeight (Algebra.norm ℤ x)

def boundedIntegralHomogenizedPoint : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ParameterInputIndex :
    (𝓞 F)[X][X]) (s t : F)
  (x w u1 hTransBound m0 : 𝓞 F) (Λ L : ℝ), 1 ≤ a → 2 ≤ N → RectangleRepresentation a N ParameterInputIndex →
      Control ParameterInputIndex Λ → evalBivariate8 (up ParameterInputIndex) t s = 0 →
  (x : F) = t * (w : F) ^ (2 * N) → m0 = u1 * x + hTransBound * w → logHouse x ≤ L → 2 * N * logHouse w ≤ L → logHouse m0 ≤ Λ →
  ∃ y : 𝓞 F, logHouse y ≤ a * L + Λ + base_proof a N 1 ∧ ∀ q, (rho2 a N ParameterInputIndex m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧
    (∀ μ, logHouse ((rho2 a N ParameterInputIndex m0 q).coeff μ) ≤ Λ + base_proof a N 1) ∧
    MvPolynomial.eval ![x, y, w, u1, hTransBound] (rho2 a N ParameterInputIndex m0 q) = 0

def normDegreeAndHouseBounds : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ParameterInputIndex H : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → RectangleRepresentation a N ParameterInputIndex → H.natDegree ≤ N → (∀ i,
      (H.coeff i).natDegree ≤ a * (N - i)) → Control ParameterInputIndex Λ → Control H Λ →
  (norm2 ParameterInputIndex H).natDegree ≤ a * N ^ 2 ∧ ∀ j, logHouse ((norm2 ParameterInputIndex H).coeff j) ≤
      base_proof a N 1 ^ 4 * (1 + Λ)

def RootHeightBoundFromLogHouse : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (A : (𝓞 F)[X]) (t : F) (L : ℝ), A ≠ 0 →
  A.natDegree ≤ n → (∀ j, logHouse (A.coeff j) ≤ L) → (A.map (algebraMap (𝓞 F) F)).eval t = 0 →
  StatementData.ht t ≤ 2 * (n + 1) * (1 + L)

def commonDivisorGapReduction : Prop := ∀ (n N d : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  Module.finrank ℚ F = d → A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, logHouse (A.coeff j) ≤ L) →
  (∀ j, logHouse (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ 50 * d * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def absoluteIrreducibilityReduction : Prop := ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F] (ParameterInputIndex :
    (𝓞 F)[X][X]) (Λ : ℝ),
  Module.finrank ℚ F = d → 1 ≤ a → 2 ≤ N → RectangleRepresentation a N ParameterInputIndex → Control ParameterInputIndex Λ →
  Irreducible ((up ParameterInputIndex).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ base_proof a N d ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* PrimeFieldClosure p),
    ¬ (p : ℤ) ∣ E → N < p → Irreducible (ParameterInputIndex.map (mapRingHom φ))

def WittGrowthOutsideExceptionalPrimes : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F]
    (ParameterInputIndex : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), Module.finrank ℚ F = d → RectangleRepresentation a N ParameterInputIndex →
      MonicRelationDegreeConditions a N l (up ParameterInputIndex) →
  Irreducible ((up ParameterInputIndex).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      Control ParameterInputIndex Λ → Real.log (l + 1) ≤ Λ →
  logHouse m0 ≤ Λ → logHouse (z 0) ≤ L → 2 * N * logHouse (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (norm2 (up ParameterInputIndex) (derivative (up ParameterInputIndex))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (rho2 a N ParameterInputIndex m0 q) = 0) →
  ∃ M : ℤ, M ≠ 0 ∧ integerLogHeight M ≤ base_proof a N d ^ 12 * (1 + Λ) + base_proof a N d * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M → N < p →
      Good a N l p (ParameterInputIndex.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def rhoMapCompatibility : Prop := ∀ (a N : ℕ) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G : R[X][X]) (m0 : R)
  (q : Fin 2), rho2 a N (G.map (mapRingHom φ)) (φ m0) q = MvPolynomial.map φ (rho2 a N G m0 q)

def goodReductionFromPolynomialBounds : Prop := normDegreeAndHouseBounds → commonDivisorGapReduction →
    absoluteIrreducibilityReduction → rhoMapCompatibility → WittGrowthOutsideExceptionalPrimes

end ArithmeticCore.EffectiveDiophantineBounds
