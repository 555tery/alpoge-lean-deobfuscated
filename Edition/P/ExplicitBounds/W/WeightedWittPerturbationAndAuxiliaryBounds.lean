/- Reading edition
Defines weighted Witt perturbations, Jacobian conditions, and auxiliary polynomial bounds,
together with implications connecting monomial counts, tangent translations, and
coefficient transformations.
-/

import P.Vojta.E.EffectiveGrowthAndPolynomialBounds
import P.ExplicitBounds.C.ChartWeightSeriesEstimates
import P.ExplicitBounds.T.TruncatedWittPolynomialRelationToolkit
import P.ExplicitBounds.W.WittVectorAuxiliaryPolynomialSetup

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.Vojta
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def perturbationWeight (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def RationalPairAbove {ι S : Type} [CommRing S] (w : ℕ) (P : CoordPolynomial S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => perturbationWeight p m v.1.2) a

def coordinateSubmodule {ι S : Type} [CommRing S] (w : ℕ) (P : CoordPolynomial S fun _ : ι =>
    m + 1) : CoordPolynomial S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => perturbationWeight p m v.1.2) w P

def ratio_scalar_descends {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (CoordPolynomial S fun _ : ι => m + 1) →ₐ[S] CoordPolynomial S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) (Q :
    Construction6.TruncWittPoly K (m + 1) ι) :
    CoordPolynomial S fun _ : ι => m + 1 := ev K _ (CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : ι =>
        m + 1) x + wittVariables p _ S) Q

def IsWeightedPerturbation {ι κ S : Type} [Fintype κ] [CommRing S] (x : CoordinateFamily p ι S) (J : ι → κ → S)
    (x' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
        ∀ v : CoordIndex fun _ : ι => m + 1, RationalPairAbove p m (perturbationWeight p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - ratio_scalar_descends p m J (X v))

def admitsRelationPreservingPerturbations (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S]
    [Algebra K S] (x : CoordinateFamily p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', IsWeightedPerturbation p m x J x' ∧ ∀ f : Construction6.TruncWittPoly K (m + 1) ι, ev K _ x f = 0
        →
        RationalPairAbove p m t (ev K _ x' f)

def dependentJacobianDet {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def jacobianSaturatedVanishing (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : Construction6.TruncWittPoly K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (Construction6.wittEval p K (wittVariables p
      (fun _ : σ ⊕ ν => m + 1) K) (dependentJacobianDet ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        Construction6.wittEval p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 θ})

def hasBoundedRescalingFormula (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : Construction6.TruncWittPoly K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ weightAtMost p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : CoordinateFamily p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, Construction6.coeffsAgreeBelow (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def IsAdmissibleRescaling {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def isWeightedAuxiliaryPolynomial (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : Construction6.TruncWittPoly K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, slotDegree p a l ≤ (D + 1) * p ^ m) ∧ jacobianSaturatedVanishing p m K ρ θ Q ∧
    ∀ e ε N, IsAdmissibleRescaling p D W e ε N → hasBoundedRescalingFormula p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def chartWeightDoubleExponentialLowerTail : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * WeightedMonomials.weightSum2 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (Construction6.wittBlockWeight p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * WeightedMonomials.weightSum2 p (s := s) (m := 2 ^ l) x (fun _ => True)

def chartWeightCountingInequality : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (Construction6.wittBlockWeight p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (Construction6.wittBlockWeight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def boundedWittJacobianInversion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → Construction6.WittChartPoly (MvPolynomial (Fin s) K) s m, (∀ v, WeightedDegeneration
      (Construction6.chartLevelWeight p) (Construction6.chartLevelWeight p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * Construction6.chartLevelWeight p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin s) A) (v : Fin s × Fin m),
      (Construction6.wittEval p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * Construction6.chartLevelWeight p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (Construction6.wittEval p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def weightedAuxiliaryPolynomialExistence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, isWeightedAuxiliaryPolynomial p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def perturbationInitialFormFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : Construction6.TruncWittPoly K (m + 1) ι) (x : CoordinateFamily p ι S) (J : ι → κ → S)
      (x' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) (w : ℕ),
  RationalPairAbove p m w (shift p m x Q) → IsWeightedPerturbation p m x J x' →
    RationalPairAbove p m w (ev K _ x' Q) ∧ coordinateSubmodule p m w (ev K _ x' Q) =
        ratio_scalar_descends p m J (coordinateSubmodule p m w (shift p m x Q))

def weightedPerturbationChainRule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : CoordinateFamily p ι S) (J : ι → κ → S), (IsWeightedPerturbation p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * wittVariables p (fun _ : κ => m + 1) S k) ∧
    ∀ x', IsWeightedPerturbation p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      IsWeightedPerturbation p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def regularSystemPerturbationLifting : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : CoordinateFamily p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, Construction6.coeffsAgreeBelow (m + 1) (eval x (ρ i)) 0) →
  IsRegularSystemAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', IsWeightedPerturbation p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        RationalPairAbove p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def genericRelationPerturbationLifting : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : CoordinateFamily p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, Construction6.coeffsAgreeBelow (m + 1) (Construction6.wittEval p K x (ρ i)) 0) →
  IsRegularSystemAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (Construction6.wittEval p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    admitsRelationPreservingPerturbations p m K x J

def ShiftedCoordinateSubmoduleDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : Construction6.TruncWittPoly K (m + 1) ι) (x : CoordinateFamily
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  RationalPairAbove p m w (shift p m x Q) → admitsRelationPreservingPerturbations p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), ratio_scalar_descends p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((coordinateSubmodule p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          ratio_scalar_descends p m ν ((coordinateSubmodule p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def normalSlotDegreeLowerBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : Construction6.TruncWittPoly K (m + 1) (σ ⊕ ν)) (x
      : CoordinateFamily p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), jacobianSaturatedVanishing p m K ρ θ Q →
      (∀ i, Construction6.coeffsAgreeBelow (m + 1) (Construction6.wittEval p K x (ρ i)) 0) →
  (Construction6.wittEval p K x (dependentJacobianDet ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (Construction6.wittEval p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    RationalPairAbove p m w (shift p m x Q) → ∀ I ∈ (ratio_scalar_descends p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (coordinateSubmodule p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          slotDegree p I (.inr k)

def Basic2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : CoordPolynomial S fun _ : Fin n => m + 1)
  (I : WittMultiIndex fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (slotDegree p I') ≤ toLex (slotDegree p I)) →
  (∀ i j, j < i → a i j = 0) → (ratio_scalar_descends p m a P).coeff I = (∏ i, a i i ^ slotDegree p I i) * P.coeff I

def rescaledCoefficientRepresentation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : Construction6.TruncWittPoly K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : WittMultiIndex
      fun _ : μ => m + 1),
  hasBoundedRescalingFormula p m K Q D k e ε N → indexWeight p 1 I ≤ θ →
    ∃ R ∈ weightAtMost p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : CoordinateFamily p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      RationalPairAbove p m w (shift p m x Q) → Finsupp.weight (fun v => perturbationWeight p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (ratio_scalar_descends p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (coordinateSubmodule p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev AdaptedRescalingIndex (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def TriangularColumnRelations {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def adaptedBasisAuxiliaryFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : Construction6.TruncWittPoly K (m + 1) (σ ⊕
      Fin r))
  (x : CoordinateFamily p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), isWeightedAuxiliaryPolynomial p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, Construction6.wittEval p K x (ρ i) = 0) → (Construction6.wittEval p K x (dependentJacobianDet ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (admitsRelationPreservingPerturbations p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (Construction6.wittEval p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ weightAtMost p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), IsAdmissibleRescaling p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ weightAtMost p (fun _ : AdaptedRescalingIndex (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : CoordinateFamily p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := CoordinateFamily.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          TriangularColumnRelations (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def chartWeightTailBounds (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    WeightedMonomials.weightSum2 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    WeightedMonomials.weightSum2 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * WeightedMonomials.weightSum2 p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (Construction6.wittBlockWeight p i) b) ≤
        4 * WeightedMonomials.weightSum2 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * WeightedMonomials.weightSum2 p (m := 2 ^ l) x
          (fun b => Finsupp.weight (Construction6.wittBlockWeight p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * WeightedMonomials.weightSum2 p (s := s) (m := 2 ^ l) x (fun _ => True)

def wittPowerSubstitutionProperties (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : Construction6.WittChartPoly R s m),
    (∀ N, WeightedDegeneration (Construction6.chartLevelWeight p) N Q →
        WeightedDegeneration (Construction6.chartLevelWeight p) N (Construction6.wittMonomialSubstitution p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (Construction6.wittMonomialSubstitution p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (Construction6.wittMonomialSubstitution p R m e i₀ Q) =
          eval₂ f (fun v => ((Construction6.wittOfInitialCoeffs p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else Construction6.wittOfInitialCoeffs p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def countingFromChartWeightTails : Prop := (∀ (p : ℕ) [Fact p.Prime], chartWeightTailBounds p) →
    chartWeightDoubleExponentialLowerTail → chartWeightCountingInequality
def auxiliaryExistenceFromCounting : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  wittPowerSubstitutionProperties p K ∧ Construction6.TrivialExponentReduction p K ∧ Construction6.CoprimeExponentReduction p K ∧
      Construction6.UnitShiftReduction p K) → chartWeightCountingInequality →
  boundedWittJacobianInversion → weightedAuxiliaryPolynomialExistence
def regularLiftingFromChainRule : Prop := weightedPerturbationChainRule → regularSystemPerturbationLifting
def genericLiftingFromRegularLifting : Prop := regularSystemPerturbationLifting → genericRelationPerturbationLifting
def translationInvarianceFromPerturbations : Prop := weightedPerturbationChainRule → perturbationInitialFormFormula →
    ShiftedCoordinateSubmoduleDescent
def normalDegreeFromPerturbationLifting : Prop := weightedPerturbationChainRule → perturbationInitialFormFormula →
    regularSystemPerturbationLifting → normalSlotDegreeLowerBound
def coefficientFormulaFromPerturbations : Prop := weightedPerturbationChainRule → perturbationInitialFormFormula →
    rescaledCoefficientRepresentation
def adaptedFormulaFromInitialFormBounds : Prop := ShiftedCoordinateSubmoduleDescent → normalSlotDegreeLowerBound →
    Basic2 → rescaledCoefficientRepresentation →
    adaptedBasisAuxiliaryFormula

end ArithBounds.ProjectiveEstimates.OrderedLevels
