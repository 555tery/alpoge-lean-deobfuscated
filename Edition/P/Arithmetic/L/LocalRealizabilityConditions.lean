/- Reading edition
Defines norm-compatible valuations centered at t, degree-bounded sets, frames of
valuations, and a family of approximation and specialization predicates on a quadruple
used to express local realizability of quartic-type relations.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly
import P.Arithmetic.D.DyadicQuadraticLiftAndComplexTransfer

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

def isNormCompatible (w : Valuation F Γ) : Prop := ∀ c c' : K, w (ι c) ≤ w (ι c') ↔ ‖c‖ ≤ ‖c'‖
def gaussValuations (t : F) : Set (Valuation F Γ) :=
  {w | isNormCompatible K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w (ι (P.coeff n))}
def degreeBounded (t : F) (k : ℕ) : Set F := {g | ∀ u, IsGeometricValuation K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ gaussValuations K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w (ι c)
def StrictLe (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def twoPowNeg (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def ComplexExists (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (pairing_radical_bound : (F → F) → Set F), base.Finite → (∀ δ, (pairing_radical_bound δ).Finite) →
    ∃ C : Complex 2 K F D base pairing_radical_bound, Nonempty (Core C) ∧ (∀ x,
        DiophantineExamples.HasAdaptedDerivativeParameter (C.S x) ∅ ∧ isNormCompatible K (C.S x).projectedUnitValuation) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ gaussValuations K (g / h), ∃ x, (C.S x).projectedUnitValuation.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ pairing_radical_bound ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationSystem 2 K F D
  coneMetricMatrix : ∀ x, (S x).projectedUnitValuation ∈ gaussValuations K t
  jet_block_map_eq_top : ∀ w ∈ gaussValuations K t, ∃ x, (S x).projectedUnitValuation.IsEquiv w
  localSpec : ∀ x, DiophantineExamples.HasAdaptedDerivativeParameter (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.Good (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - ι c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - ι c) < 1
def Frame.IsAdapted3 (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ degreeBounded K t s.1 → Le K t s.2 1 → Φ.Good s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ degreeBounded K t k → 0 ≤ r → Le K t g r → IsGeometricValuation K u → u (t - ι b) < 1 → ‖b‖ ≤ 1 →
    u (g - ι c) < 1 → ‖c‖ ≤ r
  residue_structure : ∀ k g, g ∈ degreeBounded K t k → ¬ StrictLe K t g 1 → ∃ (u : Valuation F Γ) (b c : K),
      IsGeometricValuation K u ∧ u (t - ι b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - ι c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ degreeBounded K t k → (∀ i, f i ∈ degreeBounded K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, StrictLe K t (∑ i, ι (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      StrictLe K t ((g - ∑ i, ι (c i) * f i) / ι π - ∑ i, ι (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def secondMinusOne : F := a 2 - 1
def diffZeroOne : F := a 0 - a 1
def normalizedDigitCombo (i j : Fin 4) : F := derivativeBracket D a j i / ι la
def quarticRelation : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure BaseHypotheses : Prop where
  flow : RegularDerivationWithConstantKernel D
  is_curve_function_field_of_good_reduction : IsCurveFunctionField K F
  presentedSubmodule : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a
  badPrimes : ExistsOcticWithUniqueSingularRoot.HasBalancedPairMaxima K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (normalizedDigitCombo D a la i j) 1
  speed : StrictLe K (a 1) (normalizedDigitCombo D a la 0 2 - a 0 * a 2) 1
def ResidueApproxStatement : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (hyPos one_le_y : F), G.Finite →
    twoPowNeg (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (secondMinusOne a) μ → Le K (a 1) (diffZeroOne a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ →
      hyPos ∈ degreeBounded K (a 1) 3 → one_le_y ∈ degreeBounded K (a 1) 3 →
  Le K (a 1) (ι κ * quarticRelation a ^ 2 * normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * hyPos - one_le_y) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.IsAdapted3 G ∧ ∃ y y', Φ.Good 3 y ∧ Φ.Good 3 y' ∧ ∀ x, (Φ.S x).projectedUnitValuation
    ((ι κ * quarticRelation a ^ 2 * normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * hyPos - one_le_y) / ι π - a 1 ^ 7 * y x - y' x) < 1
def FullHypotheses : Prop := BaseHypotheses D a la ∧ Spec K (a 1) ∧ ResidueApproxStatement D a la

variable (K)
def LinearApprox (v : K) : Prop :=
  StrictLe K (a 1) (secondMinusOne a - ι v * (1 + a 1)) ‖v‖ ∧ StrictLe K (a 1) (diffZeroOne a - ι v * (1 + a 1)) ‖v‖
def ExistsBalancedUnit : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ LinearApprox K a v
def SignedSumProduct : Prop := StrictLe K (a 1) (secondMinusOne a) 1 ∧ StrictLe K (a 1) (diffZeroOne a) 1
def ExistsResidueValuation : Prop := ∃ (u : Valuation F Γ) (c : K), IsGeometricValuation K u ∧ u (a 0) < 1 ∧
    u (a 1 - ι c) < 1 ∧ twoPowNeg (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def SmallDeviations : Prop := Le K (a 1) (secondMinusOne a) (twoPowNeg (1 / 4)) ∧ Le K (a 1) (diffZeroOne a) (twoPowNeg (1 / 4))
def QuadraticDescentData : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ secondMinusOne a = ι v₁ * a 1 + ι v₂ + ι ρ * s ∧ StrictLe K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (diffZeroOne a - secondMinusOne a) ‖ρ‖
def NearQuadricForm (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + ι k * y ^ 2 - ι c * z) r
def LocalConfiguration (r : ℝ) : Prop := NearQuadricForm K (a 1) (a 0) (a 1) (a 2) r ∧ NearQuadricForm K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def ApproximationData : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ LinearApprox K a v) ∧ (∃ s, StrictLe K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - ι k * a 1 ^ 8 - ι k') (twoPowNeg (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (normalizedDigitCombo D a la 0 2 - ι k * a 0 * a 2) (twoPowNeg (3 / 2))

def OctavicParametrization {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def pairing_radical_bound {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end ArithmeticCore.GaussNorm
