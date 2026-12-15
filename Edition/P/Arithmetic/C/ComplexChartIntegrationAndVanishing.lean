/- Reading edition
Formulates integrability and integration by parts with coordinate denominators, chart
transition identities, global vanishing, projective partitions of unity and implicit
parametrization.
-/

import Mathlib

noncomputable section

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace ArithmeticCore.imports

variable {n : ℕ}

def complexLinearPart2 (χ : (Fin n → ℂ) → ℝ) (w v : Fin n → ℂ) : ℂ := ((fderiv ℝ χ w v : ℝ) - I * (fderiv ℝ χ w (I • v) : ℝ)) / 2

def prodExcept (l : Fin n) (w : Fin n → ℂ) : ℂ := ∏ i ∈ Finset.univ.erase l, w i

def coordinateQuotientIntegrability : Prop := ∀ (n : ℕ) (U C : Set (Fin n → ℂ)) (g : (Fin n → ℂ) → ℂ) (l : Fin n), IsOpen U →
  IsCompact C → C ⊆ U → ContinuousOn g U → (∀ w ∈ U \ C, g w = 0) → IntegrableOn (fun w => g w / prodExcept l w) U

def CoordinateQuotientIntegrationByParts : Prop := ∀ (n : ℕ) (U C : Set (Fin n → ℂ)) (χ : (Fin n → ℂ) → ℝ) (b h : (Fin n → ℂ) → ℂ) (l : Fin n),
  IsOpen U → IsCompact C → C ⊆ U → ContDiffOn ℝ 1 χ U → (∀ w ∈ U \ C, χ w = 0) → ContDiffOn ℂ 1 b U →
  ContDiffOn ℂ 1 h U →
    ∫ w in U, (χ w * fderiv ℂ b w (Pi.single l 1) + complexLinearPart2 χ w (Pi.single l 1) * b w) * conj (h w) / prodExcept l w = 0

def ComplexChangeOfVariables : Prop := ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (T : (Fin n → ℂ) → Fin n → ℂ) (g : (Fin n → ℂ) → ℂ),
  MeasurableSet S → InjOn T S → (∀ w ∈ S, DifferentiableAt ℂ T w) →
    ∫ v in T '' S, g v = ∫ w in S, (fderiv ℂ T w).det * conj (fderiv ℂ T w).det * g (T w)

structure CompatibleChartIntegralData {J : Type} [Fintype J] (U : J → Set (Fin n → ℂ)) (V : J → J → Set (Fin n → ℂ))
    (T : J → J → (Fin n → ℂ) → Fin n → ℂ) (χ : J → J → (Fin n → ℂ) → ℝ) (h : J → (Fin n → ℂ) → ℂ)
    (b : J → Fin n → (Fin n → ℂ) → ℂ) : Prop where
  isOpen : ∀ i j, IsOpen (U j) ∧ IsOpen (V i j) ∧ V i j ⊆ U j
  transition : ∀ i j, ∀ w ∈ V i j, T i j w ∈ V j i ∧ T j i (T i j w) = w ∧ DifferentiableAt ℂ (T i j) w
  smooth : ∀ k j, ContDiffOn ℝ 1 (χ k j) (U j) ∧ ∀ w ∈ U j, 0 ≤ χ k j w
  agree : ∀ k i j, ∀ w ∈ V i j, χ k i (T i j w) = χ k j w
  support : ∀ i j, ∀ w ∈ U j \ V i j, χ i j w = 0
  compact : ∀ j, ∃ C ⊆ U j, IsCompact C ∧ ∀ w ∈ U j \ C, χ j j w = 0
  roots_eq_of_dist_lt_one : ∀ j, ∀ w ∈ U j, ∑ k, χ k j w = 1
  holomorphicDiscAlgebra : ∀ j, ContDiffOn ℂ 1 (h j) (U j) ∧ ∀ l, ContDiffOn ℂ 1 (b j l) (U j)
  chartCompatibility2 : ∀ j, ∀ w ∈ U j, (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (b j l) w (Pi.single l 1) / prodExcept l w = h j w
  top : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w)
  below : ∀ i j, ∀ w ∈ V i j, (∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → fderiv ℂ (T i j) w (fun l => b j l w / prodExcept l w) =
    (fderiv ℂ (T i j) w).det • fun l => b i l (T i j w) / prodExcept l (T i j w)

def compatibleChartVanishing : Prop := ∀ (n : ℕ) (J : Type) [Fintype J] (U : J → Set (Fin n → ℂ)) V T χ h b, CompatibleChartIntegralData U V T χ h b →
  ∀ j, ∀ w ∈ U j, h j w = 0

def projectivePartitionOfUnity : Prop := ∀ (N : ℕ) (Z : Set (Fin N → ℂ)) (b : Z → Fin N) (W : Z → Set (Fin N → ℂ)),
  IsClosed (insert 0 Z) → (∀ y ∈ Z, ∀ c : ℂ, c ≠ 0 → c • y ∈ Z) →
  (∀ y : Z, y.1 (b y) ≠ 0 ∧ IsOpen (W y) ∧ (y.1 (b y))⁻¹ • y.1 ∈ W y) →
  ∃ (r : ℕ) (s : Fin r → Z) (χ : Fin r → (Fin N → ℂ) → ℝ), (∀ y ∈ Z, ∑ j, χ j y = 1) ∧ ∀ j,
    ContDiffOn ℝ 1 (χ j) {0}ᶜ ∧ (∀ y, 0 ≤ χ j y ∧ ∀ c : ℂ, c ≠ 0 → χ j (c • y) = χ j y) ∧
      ∃ C ⊆ W (s j), IsCompact C ∧ ∀ y, χ j y ≠ 0 → y (b (s j)) ≠ 0 ∧ (y (b (s j)))⁻¹ • y ∈ C

def implicitCoordinateParametrization : Prop := ∀ (N r n : ℕ) (F : (Fin N → ℂ) → Fin r → ℂ) (ζ : (Fin N → ℂ) → Fin n → ℂ) (y₀ : Fin N → ℂ)
  (W₀ : Set (Fin N → ℂ)), r + n = N → IsOpen W₀ → y₀ ∈ W₀ → ContDiffOn ℂ 1 F W₀ → ContDiffOn ℂ 1 ζ W₀ →
  Function.Surjective (fderiv ℂ F y₀) → (∀ i, ∃ v, fderiv ℂ F y₀ v = 0 ∧ fderiv ℂ ζ y₀ v = Pi.single i 1) →
  ∃ (U : Set (Fin n → ℂ)) (W : Set (Fin N → ℂ)) (ψ : (Fin n → ℂ) → Fin N → ℂ), IsOpen U ∧ IsOpen W ∧ y₀ ∈ W ∧ W ⊆ W₀ ∧
    ContDiffOn ℂ 1 ψ U ∧ (∀ y ∈ W, F y = 0 → ∃ w ∈ U, ψ w = y) ∧ ∀ w ∈ U, ψ w ∈ W ∧ F (ψ w) = 0 ∧ ζ (ψ w) = w ∧
      ∀ u v, fderiv ℂ F (ψ w) v = 0 → fderiv ℂ ζ (ψ w) v = u → fderiv ℂ ψ w u = v

end ArithmeticCore.imports
