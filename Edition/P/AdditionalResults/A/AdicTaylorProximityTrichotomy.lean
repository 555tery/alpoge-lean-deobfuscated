/- Reading edition
Defines local Taylor approximation conditions and a trichotomy giving a height bound,
bounded polynomial relations along the derivation, or a bound on accumulated local
proximity.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.Core

open NumberField IsDedekindDomain MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

abbrev adicAbs2 (w : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F w x

def jointHeightCoordinates (y q : Fin 5 → F) : Fin 11 → F :=
  ![1, y 0, y 1, y 2, y 3, y 4, q 0, q 1, q 2, q 3, q 4]

def TaylorCongruence (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F) (T : ℕ) : Prop :=
  (∀ i, w.valuation F (y i) ≤ 1) ∧ (∀ i, w.valuation F (q i) ≤ 1) ∧
    adicAbs2 w (q 0 - y 0) < 1 ∧
    ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      adicAbs2 w ((T.factorial : F) * (q i - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j / (j.factorial : F))) ≤
        adicAbs2 w (q 0 - y 0) ^ T

def holdsAfterForwardStep (y : Fin 5 → F) (M : ℕ) : Prop :=
  ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.totalDegree ≤ M ∧
    ∀ j : ℕ, aeval y ((D ℚ)^[j] (aeval (![X 0, X i] : Fin 2 → FiveVarPoly ℚ) G)) = 0

def towerBound4 (K : ℕ) : ℕ := K ^ (50000 ^ 11)

def Core : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K →
      affineHeight2 (y 0) ≤ (towerBound4 K : ℝ) ∨ holdsAfterForwardStep y (towerBound4 K) ∨
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ towerBound4 K, TaylorCongruence w y q T) →
          ∑ w ∈ S, Real.log (adicAbs2 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
            Height.logHeight (jointHeightCoordinates y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) + (towerBound4 K : ℝ)

end

end CyclicIsogenyBounds.Core
