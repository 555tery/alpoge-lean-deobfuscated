/- Reading edition
Establishes height normalization and embedding invariance, then formulates bounds and
transfer properties for adic absolute values, radicals and Witt–Hensel conditions.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G

open NumberField IsDedekindDomain

noncomputable section

def AffineHeightNormalization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * affineHeight2 x

def AffineHeightEmbeddingInvariance : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    affineHeight2 (φ x) = affineHeight2 x

def NormalizedHeightEmbeddingInvariance : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem affine_height_normalization : AffineHeightNormalization := log_height_one_eq_degree_mul_affine

theorem affine_height_embedding_invariance : AffineHeightEmbeddingInvariance := affine_height_map

theorem normalized_height_embedding_invariant : NormalizedHeightEmbeddingInvariance := normalized_log_height_map2

def affineHeightCoordinates {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def JointHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.jointHeightCoordinates y q) ≤ Height.logHeight (affineHeightCoordinates y) + Height.logHeight (affineHeightCoordinates q)

def AffineHeightOneSubAndInv : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    affineHeight2 (1 - x) ≤ affineHeight2 x + Real.log 2 ∧ affineHeight2 x⁻¹ = affineHeight2 x

def AdicAbsoluteValueProperties : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.adicAbs2 w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.adicAbs2 w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.adicAbs2 w x < 1 → Core.adicAbs2 w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.adicAbs2 w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.adicAbs2 w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.adicAbs2 w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.adicAbs2 w x = 1)

def AdicFinitePlaceInjection : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ hInput30 : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective hInput30 ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), hInput30 w x = Core.adicAbs2 w x

def ExistsPlaceBelow : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.adicAbs2 w (φ x) = Core.adicAbs2 w0 x ^ c

def ExistsPlaceAbove : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.adicAbs2 w (φ x) = Core.adicAbs2 v x ^ c

def CompatibleAdditiveValuations : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.adicAbs2 w (φ x) = Core.adicAbs2 v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (valF : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, valF (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.adicAbs2 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), valF x = (k : WithTop ℤ) →
        Core.adicAbs2 w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def PrimeIdealLogNormSumBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def NormalizedLogRadicalFormula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ normalizedLogRadical F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      normalizedLogRadical F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def WeightedRadicalMonotonicity : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * normalizedLogRadical E t ≤ (Module.finrank ℚ F : ℝ) * normalizedLogRadical F (φ t)

def WittHenselDescent : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.adicAbs2 w (φ x) = Core.adicAbs2 w0 x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.TaylorCongruence w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.TaylorCongruence w0 y q T

def CoordinateConditionsEmbeddingIff : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (Good (fun i => φ (y i)) ↔ Good y) ∧ (Core.holdsAfterForwardStep (fun i => φ (y i)) M ↔ Core.holdsAfterForwardStep y M)

def LegendreJHeightBound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight2 (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * affineHeight2 t + Real.log 6912

end

end CyclicIsogenyBounds.G
