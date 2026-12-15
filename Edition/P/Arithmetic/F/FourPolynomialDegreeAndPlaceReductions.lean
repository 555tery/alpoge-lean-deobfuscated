/- Reading edition
Combines local valuation estimates and global reductions to derive a characteristic-zero
polynomial degree bound and two exclusions concerning divisibility and special places.
-/

import P.Arithmetic.D.DyadicValuationComplexConditions

noncomputable section
namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv

def FourPolynomialDegreeBound (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def Specialization3 : Prop := ∀ (k : Type) [Field k] [CharZero k], FourPolynomialDegreeBound k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def AtNormalizedPlaces (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, IsGeometricValuation K v → (∃ t, secondaryOrder (v t) = 1) →
    ∀ i, P i (normalizedCoordOrder v u i)
def AdmissibleOddExponents (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def HasRationalResidueData (v : Valuation F Γ) : Prop := IsGeometricValuation K v ∧ (∃ t, secondaryOrder (v t) ≠ 0) ∧
    ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (logDeriv2 D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : DirectionalValuationSystem 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def HasNonconstantReduction : Prop := ∃ i j, S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u ∧
    ∀ c : K, ¬ S.projectedUnitValuation (u j / u i - algebraMap K F c) < 1
def directionalRadiusOrder (d : S.Dir) : ℤ := secondaryOrder (pairingGrowth D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, directionalRadiusOrder u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, directionalRadiusOrder u S d = 0
def FlatWithActiveSet (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → to_absolute_value_apply D (S.w d)
    (S.δ d) (q d) u k = pairingGrowth D S.projectedUnitValuation S.δ0 u) ∧
  (k ∉ I → ∃ Y, secondaryOrder Y = 0 ∧ to_absolute_value_apply D (S.w d) (S.δ d) (q d) u k ≤ Y ∧
      Y < pairingGrowth D S.projectedUnitValuation S.δ0 u)
end

def ForallNondegenerateSolutions (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), NondegenerateSolution D u → P D u
def NoAdmissibleOrderDivisibility : Prop := ForallNondegenerateSolutions fun {K _} _ _ _ D u =>
    DyadicComplexExistence D → AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, AdmissibleOddExponents k → ¬ AtNormalizedPlaces K u fun i e => (k i : ℤ) ∣ e
def NoOcticSpecialPlace : Prop := ForallNondegenerateSolutions fun {K _} _ _ _ D u => DyadicComplexExistence D →
    AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ HasRationalResidueData D u v

def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  ForallNondegenerateSolutions fun D u => ∀ w δ q, w 2 < 1 → IsApproximateDerivation2 2 w δ →
      QuadraticCorrectionBounds w δ q → P D u w δ q
def ForallCorrectedSquareSteps (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : DirectionalValuationSystem 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  ForallNondegenerateSolutions fun {K F} _ _ _ D u => ∀ (S : DirectionalValuationSystem 2 K F D) q0 q, (∃ t,
      IsDerivativeControlParameter2 S t) → QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0 →
    (∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) → P u S q0 q
def ForallStepGraphs (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    SquareStepGraph D B (fun δ q => extendedComparisonSet D δ q u) → Prop) : Prop :=
  ForallNondegenerateSolutions fun {K _} _ _ _ D u => AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, base_proof u ⊆ B →
    ∀ C : SquareStepGraph D B (fun δ q => extendedComparisonSet D δ q u), P u C

def RatFuncSquareBasisExistence : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : DirectionalValuationSystem 2 K (RatFunc K) D), D RatFunc.X = 1 → S.HasGaussParameterWithApproximation →
      (∃ t, IsDerivativeControlParameter2 S t) ∧ ∀ d, ∃ t, IsApproximateSquareBasis (S.w d) t
def QuadraticCorrectionExistence : Prop := ForallNondegenerateSolutions fun {_ F} _ _ _ _ _ =>
    ∀ (w : Valuation F Γ) δ t, w 2 < 1 → IsApproximateDerivation2 2 w δ → IsApproximateSquareBasis w t →
  ∃ q, QuadraticCorrectionBounds w δ q
def QuadraticSymbolBounds : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (quadraticSymbol D δ q (g * g') h - quadraticSymbol D δ q g h - quadraticSymbol D δ q g' h) ≤ w 2 *
      max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (quadraticSymbol D δ q (-1) h - logDeriv2 D h ^ 2) ≤ w 2 * w (logDeriv2 D h) ^ 2 ∧
  w (quadraticSymbol D δ q h h - logDeriv2 D h ^ 2) ≤ w 2 * w (logDeriv2 D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * quadraticSymbol D δ q g (1 + h) - h ^ 2 * quadraticSymbol D δ q g h - h * logDeriv2 D g *
        (logDeriv2 D h - logDeriv2 D g)) ≤
      w 2 * max (w (halfSymbol D δ g (1 + h))) (w (logDeriv2 D g)) * w (logDeriv2 D g))
def WeightedSymbolSumBounds : Prop := Val fun D u w δ q => w (u 3) = n746359 w u →
  w (u 1 * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) + u 0 * halfSymbol D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * logDeriv2 D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * auxiliaryExpression D δ q u + u 0 ^ 2 * auxiliaryExpression D δ q (u ∘ swap 0 1) - u 0 * u 1 *
      logDeriv2 D (u 2 / u 3) * sumLogDerivRatios D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * logDeriv2 D (u 2 / u 3))) ^ 2
def DirectionalTripleFormBound : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.projectedUnitValuation (quadraticSymbol D (S.δ d) (q d) g h - quadraticSymbol D S.δ0 q0 g h) ≤
      S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 g h ^ 2
def RadiusProperties : Prop := Val fun D u w δ _ => pairingGrowth D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4),
    pairingGrowth D w δ (u ∘ σ) = pairingGrowth D w δ u) ∧
  (o153732 D w u < f670928 D w u → pairingGrowth D w δ u = localValuationBound D w δ u)
def RadiusDimInvariant : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S _ _ =>
    ∀ d, size2 (pairingGrowth D (S.w d) (S.δ d) u) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u)
def AdmissibleValueEstimates : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧
    IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E) ∧
  ∀ E, IsAdmissibleAuxiliaryValue D w δ q u E → nu2 w u E ≤ pairingGrowth D w δ u ∧ ∀ (σ : Perm (Fin 4)) E',
      σ 0 = 0 → IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E' →
    nu2 w u (E - E') ≤ w 2 ^ 49 * pairingGrowth D w δ u
def AdmissibleValueDifferenceBound : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S q0 q =>
    ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 u E → IsAdmissibleAuxiliaryValue D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  nu2 S.projectedUnitValuation u (E - E') ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u
def StrictPairingGapEstimates : Prop := Val fun D u w δ q => ActiveKeysBounded D w δ q u → o153732 D w u < f670928 D w u →
  o153732 D w u < pairMaxRatio w u ^ 2 * f670928 D w u ∧ (¬ LocalConfiguration D w u → pairMaxRatio w u < 1 ∧
      pairingGrowth D w δ u = (pairMaxRatio w u * f670928 D w u) ^ 14) ∧
  (LocalConfiguration D w u → pairingGrowth D w δ u = (pairMaxRatio w u * f670928 D w u) ^ 6 *
      symbolOrMinorSize D w δ u ^ 8 ∧ symbolOrMinorSize D w δ u < pairMaxRatio w u * f670928 D w u ∧
    (f670928 D w u * o153732 D w u) ^ 7 < pairingGrowth D w δ u ∧
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 < pairingGrowth D w δ u)
def SubOfUnboundedActiveKeys : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S q0 _ =>
    ¬ ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u → Sub u S
def SubFlatOfMaximalPairSum : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S q0 _ =>
    ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u → ¬ HasSubmaximalPairing D S.projectedUnitValuation u →
    ¬ AllPairSumsBelowMax S.projectedUnitValuation u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ HasSubmaximalPairing D (S.w d) u) ∧ (HasNonconstantReduction u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def SubFlatOfSmallPairSums : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S q0 _ =>
    ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u → ¬ HasSubmaximalPairing D S.projectedUnitValuation u →
    AllPairSumsBelowMax S.projectedUnitValuation u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ HasSubmaximalPairing D (S.w d) u)
def SubFlatOfStrictPairingGap : Prop := ForallCorrectedSquareSteps fun {K F} _ _ _ {D} u S q0 _ =>
    ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u → o153732 D S.projectedUnitValuation u <
    f670928 D S.projectedUnitValuation u →
  Sub u S ∧ (Flat u S → S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) →
      S.projectedUnitValuation (u 0) < n746359 S.projectedUnitValuation u →
    (∀ c : K, ¬ S.projectedUnitValuation (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, secondaryOrder (S.w d (logDeriv2 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def DirectionalOrderNonnegativity : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S _ q => ∀ d B,
    base_proof u ⊆ B → (S.HasStableIntegralSubalgebra B d → 0 ≤ directionalRadiusOrder u S d) ∧
  (HasStableBoundarySubalgebra S (q d) B d → ∀ k, 0 ≤ secondaryOrder (to_absolute_value_apply D (S.w d) (S.δ d) (q d) u k))
def RadiusOrderLowerBound : Prop := ForallNondegenerateSolutions fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ),
    IsGeometricValuation K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → n ≤ secondaryOrder (v (D g))) ∧ n - e ≤ secondaryOrder (v (D g)) -
      secondaryOrder (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, normalizedCoordOrder v u i = 0 ∨ a ≤ normalizedCoordOrder v u i) → (∀ g ∈ pairing_radical_bound D δ u,
      secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ secondaryOrder (pairingGrowth D w δ u)
def AuxiliaryOrderAndSevenDivisibility : Prop := ForallCorrectedSquareSteps fun {K _} _ _ _ {D} u S _ q =>
    AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  HasCompatibleBoundaryPlace S (q d) (extendedComparisonSet D (S.δ d) (q d) u) d → to_absolute_value_apply D (S.w d)
      (S.δ d) (q d) u k ≠ 0 →
  0 ≤ secondaryOrder (to_absolute_value_apply D (S.w d) (S.δ d) (q d) u k) ∧
  (secondaryOrder (to_absolute_value_apply D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ normalizedCoordOrder (S.w d) u i)
def ComparisonSetRepresentations : Prop := ForallNondegenerateSolutions fun D u => ∀ w w' δ q,
    ((∀ g ∈ pairing_radical_bound D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ pairing_radical_bound D δ u, pairingGrowth D w δ u = w g ∧ pairingGrowth D w' δ u = w' g) ∧
        pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u ∧
  ((∀ g ∈ extendedComparisonSet D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (to_absolute_value_apply D w δ q u k = 0 ∧ to_absolute_value_apply D w' δ q u k = 0) ∨
        ∃ g ∈ extendedComparisonSet D δ q u, to_absolute_value_apply D w δ q u k = w g ∧
        to_absolute_value_apply D w' δ q u k = w' g)
def SubForCorrectedSteps : Prop := ForallCorrectedSquareSteps fun u S _ _ => Sub u S
def OddRamificationReciprocalBound : Prop := ForallNondegenerateSolutions fun {K F} _ _ _ D _ =>
    ∀ (S : DirectionalValuationSystem 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  HasAdaptedDerivativeParameter S X → S.projectedUnitValuation g = 1 → (∀ a : K, ¬ S.projectedUnitValuation (g -
      algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.projectedUnitValuation (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.projectedUnitValuation (algebraMap K F (c i -
      c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (secondaryOrder (S.w d g) < 0 → (l : ℤ) ∣ secondaryOrder (S.w d g)) ∧
      ∀ i, 0 < secondaryOrder (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ secondaryOrder (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def SymmetricFlatIndexClassification : Prop := ForallCorrectedSquareSteps fun {_ _} _ _ _ {D} u S _ q =>
    ∀ I, I.Nonempty → FlatWithActiveSet u S q I → HasNonconstantReduction u S →
  (∀ d, f670928 D (S.w d) u ≤ f670928 D S.projectedUnitValuation u) → ∃ σ : Perm (Fin 4),
      o153732 D S.projectedUnitValuation (u ∘ σ) < f670928 D S.projectedUnitValuation u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def ExistsLargeAuxiliaryValue : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, HasRationalResidueData D u v →
    ValuationResidueCompatibility 2 K (extendedComparisonSet D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * pairingGrowth D w δ u < to_absolute_value_apply D w δ q u k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
def NormalizedOrdersDivisible (k : Fin 4 → ℕ) : Prop := ∀ x d, HasCompatibleBoundaryPlace (C.S x) (C.q x d)
    (extendedComparisonSet D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ normalizedCoordOrder ((C.S x).w d) u i
def UniformRadiusAndActiveSet (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, pairingGrowth D (C.S x).projectedUnitValuation
    (C.S x).δ0 u = X) ∧ ∀ x, FlatWithActiveSet u (C.S x) (C.q x) I
end

def UniformGraphDichotomy : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C => (∃ I,
    UniformRadiusAndActiveSet u C I) ∧ (NormalizedOrdersDivisible u C (fun _ => 7) ∨ ∀ x d k,
  to_absolute_value_apply D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * pairingGrowth D
      ((C.S x).w d) ((C.S x).δ d) u)
def ExistsNonconstantReductionWithActivePair : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ I, I.Nonempty → UniformRadiusAndActiveSet u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  HasNonconstantReduction u (C.S x) ∧ o153732 D (C.S x).projectedUnitValuation (u ∘ σ) < f670928 D
      (C.S x).projectedUnitValuation u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def FullIndexGapExclusion : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    UniformRadiusAndActiveSet u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  HasNonconstantReduction u (C.S x) → ¬ o153732 D (C.S x).projectedUnitValuation (u ∘ σ) < f670928 D (C.S x).projectedUnitValuation u
def PairIndexGapExclusion : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x,
    UniformRadiusAndActiveSet u C {σ 0, σ 1} →
  HasNonconstantReduction u (C.S x) → ¬ o153732 D (C.S x).projectedUnitValuation (u ∘ σ) < f670928 D (C.S x).projectedUnitValuation u
def EmptyIndexExclusionSomeNoPairing : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    UniformRadiusAndActiveSet u C ∅ → (∃ x, ¬ HasSubmaximalPairing D (C.S x).projectedUnitValuation u) →
  ∀ k, AdmissibleOddExponents k → ¬ NormalizedOrdersDivisible u C k
def EmptyIndexExclusionAllHavePairing : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    UniformRadiusAndActiveSet u C ∅ → (∀ x, HasSubmaximalPairing D (C.S x).projectedUnitValuation u) →
  ∀ k, AdmissibleOddExponents k → ¬ NormalizedOrdersDivisible u C k

def LocalSymbolBounds : Prop := QuadraticCorrectionExistence ∧ QuadraticSymbolBounds ∧ WeightedSymbolSumBounds ∧
    DirectionalTripleFormBound
def Loc : Prop := LocalSymbolBounds ∧ RadiusProperties ∧ RadiusDimInvariant ∧ AdmissibleValueEstimates ∧
    AdmissibleValueDifferenceBound ∧ StrictPairingGapEstimates
def degreeBounded : Prop := Loc ∧ SubOfUnboundedActiveKeys ∧ SubFlatOfMaximalPairSum ∧ SubFlatOfSmallPairSums ∧
    SubFlatOfStrictPairingGap ∧ SubForCorrectedSteps ∧ DirectionalOrderNonnegativity ∧ RadiusOrderLowerBound ∧
    AuxiliaryOrderAndSevenDivisibility ∧ ComparisonSetRepresentations
def WeightedBoundsFromQuadraticSymbol : Prop := QuadraticSymbolBounds → WeightedSymbolSumBounds
def RadiusPropertiesReduction : Prop := LocalSymbolBounds → RadiusProperties
def RadiusDimInvarianceReduction : Prop := LocalSymbolBounds → RadiusProperties → RadiusDimInvariant
def AdmissibleEstimatesReduction : Prop := LocalSymbolBounds → RadiusProperties → AdmissibleValueEstimates
def DirectionalAgreementReduction : Prop := LocalSymbolBounds → RadiusProperties → AdmissibleValueEstimates →
    AdmissibleValueDifferenceBound
def StrictPairingGapReduction : Prop := LocalSymbolBounds → RadiusProperties → StrictPairingGapEstimates
def SubFromPairingCases : Prop := RadiusProperties → SubOfUnboundedActiveKeys → SubFlatOfMaximalPairSum →
    SubFlatOfSmallPairSums → SubFlatOfStrictPairingGap → SubForCorrectedSteps
def PadicClosureReduction : Prop := RatFuncComplexExistence → RatFuncSquareBasisExistence → degreeBounded →
    FourPolynomialDegreeBound (PadicAlgCl 2)
def PadicToCharZeroDegreeReduction : Prop := FourPolynomialDegreeBound (PadicAlgCl 2) → Specialization3
def FinalValuationReduction : Prop := UniformGraphDichotomy → ExistsNonconstantReductionWithActivePair →
    FullIndexGapExclusion → PairIndexGapExclusion → EmptyIndexExclusionSomeNoPairing → EmptyIndexExclusionAllHavePairing →
    ComparisonSetRepresentations → ExistsLargeAuxiliaryValue → NoAdmissibleOrderDivisibility ∧ NoOcticSpecialPlace
def LocalToUnboundedKeysSub : Prop := Loc → SubOfUnboundedActiveKeys
def LocalToMaximalPairSumCase : Prop := Loc → SubFlatOfMaximalPairSum
def LocalToSmallPairSumsCase : Prop := Loc → SubFlatOfSmallPairSums
def LocalToStrictPairingGapCase : Prop := Loc → SubFlatOfStrictPairingGap
def LocalToFlatIndexClassification : Prop := Loc → SymmetricFlatIndexClassification
def LocalToSpecialPlaceLowerBound : Prop := Loc → ExistsLargeAuxiliaryValue
def GraphDichotomyReduction : Prop := degreeBounded → UniformGraphDichotomy
def ActivePairReduction : Prop := degreeBounded → SymmetricFlatIndexClassification → ExistsNonconstantReductionWithActivePair
def FullIndexGapExclusionReduction : Prop := degreeBounded → FullIndexGapExclusion
def PairIndexGapExclusionReduction : Prop := degreeBounded → PairIndexGapExclusion
def SomeNoPairingExclusionReduction : Prop := degreeBounded → OddRamificationReciprocalBound → EmptyIndexExclusionSomeNoPairing
def AllHavePairingExclusionReduction : Prop := degreeBounded → OddRamificationReciprocalBound → EmptyIndexExclusionAllHavePairing

theorem conclusions_of_reduction_steps (l : RatFuncComplexExistence) (a1 : RatFuncSquareBasisExistence) (a2 :
    QuadraticCorrectionExistence) (a3 : QuadraticSymbolBounds) (hMulLeftLe : WeightedBoundsFromQuadraticSymbol)
    (hHeightMul : DirectionalTripleFormBound) (valuation_second_log_deriv_diff_eq_one : RadiusPropertiesReduction)
    (b2 : RadiusDimInvarianceReduction) (first_index_card_le_two_pow_T : AdmissibleEstimatesReduction)
        (first_construction_cost_le_size : DirectionalAgreementReduction) (first_size_le_two_pow_T :
        StrictPairingGapReduction) (c1 : LocalToUnboundedKeysSub) (c2 : LocalToMaximalPairSumCase)
    (finiteness_branch_of_auxiliary_results : LocalToSmallPairSumsCase) (slotLabels : LocalToStrictPairingGapCase)
        (widthFactor : SubFromPairingCases) (d1 : DirectionalOrderNonnegativity) (d2 : RadiusOrderLowerBound)
        (d3 : AuxiliaryOrderAndSevenDivisibility)
    (twice_combined_width_bound : ComparisonSetRepresentations) (e1 : PadicClosureReduction) (e2 :
        PadicToCharZeroDegreeReduction) (f1 : OddRamificationReciprocalBound) (f2 : LocalToFlatIndexClassification)
        (hCombined3 : LocalToSpecialPlaceLowerBound)
    (g1 : GraphDichotomyReduction) (g2 : ActivePairReduction) (reduce_last_normalized_ratio_eq_one :
        FullIndexGapExclusionReduction) (hComp11 : PairIndexGapExclusionReduction)
    (hSizeBound9 : SomeNoPairingExclusionReduction) (hGLe4 : AllHavePairingExclusionReduction) (hDoubleG :
        FinalValuationReduction) : Specialization3 ∧ NoAdmissibleOrderDivisibility ∧ NoOcticSpecialPlace :=
  have A : LocalSymbolBounds := ⟨a2, a3, hMulLeftLe a3, hHeightMul⟩
  have L : Loc := ⟨A, valuation_second_log_deriv_diff_eq_one A, b2 A (valuation_second_log_deriv_diff_eq_one A),
      first_index_card_le_two_pow_T A (valuation_second_log_deriv_diff_eq_one A),
      first_construction_cost_le_size A (valuation_second_log_deriv_diff_eq_one A) (first_index_card_le_two_pow_T A
      (valuation_second_log_deriv_diff_eq_one A)), first_size_le_two_pow_T A (valuation_second_log_deriv_diff_eq_one A)⟩
  have G : degreeBounded := ⟨L, c1 L, c2 L, finiteness_branch_of_auxiliary_results L, slotLabels L,
      widthFactor (valuation_second_log_deriv_diff_eq_one A) (c1 L) (c2 L) (finiteness_branch_of_auxiliary_results L)
      (slotLabels L), d1, d2, d3, twice_combined_width_bound⟩
  ⟨e2 (e1 l a1 G), hDoubleG (g1 G) (g2 G (f2 L)) (reduce_last_normalized_ratio_eq_one G) (hComp11 G)
      (hSizeBound9 G f1) (hGLe4 G f1) twice_combined_width_bound (hCombined3 L)⟩

end ArithmeticCore.DiophantineExamples
