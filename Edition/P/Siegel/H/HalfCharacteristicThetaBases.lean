/- Reading edition
Defines finsets of level characteristics corresponding bijectively to half-integer
characteristics and derives eventual theta base existence and grading properties from
base, basis and auxiliary index hypotheses.
-/

import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria

set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix

def isHalfCharacteristicSet {g M : ℕ} (T : Finset (LayeredIndex g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : LayeredIndex g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (LayeredIndex g M)) {e | ∀ i, e i < 2}

open Classical in
def admissibleFamilies (g M : ℕ) : Finset (Finset (LayeredIndex g M)) := Finset.univ.filter isHalfCharacteristicSet

theorem mem_halfCharacteristicSets {g M : ℕ} {T : Finset (LayeredIndex g M)} : T ∈ admissibleFamilies g M ↔ isHalfCharacteristicSet T := by simp [admissibleFamilies]

def ThetaBaseEventually : Prop := ∀ g (c : ℝ), 0 < c → FrobeniusData fun M => 4 ∣ M ∧ Base g M c (admissibleFamilies g M)

def GradingEventually : Prop := ∀ g, FrobeniusData fun M => GradingRep g M (admissibleFamilies g M)

def GaloisThetaTwist : Prop := ∀ g, FrobeniusData fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegelProof g, ∃ τ' ∈ siegelProof g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : SymplecticIndex g → ℤ, σ (exceptionRateNNReal τ fun i => (y i : ℚ) / L) =
      κ * exceptionRateNNReal τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : MatrixFamily g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem thetaBase_existence (h : ThetaBaseEventually) : ThetaBaseExistence := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem grading_eventually_of_inputs (hB : ThetaBaseEventually) (hR : AdaptedPolynomialBasis) (hA : FirstAuxIndex) : GradingEventually := by
  intro g
  obtain ⟨c, hc, hCSpec⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, hEtaSpec⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, hCSpec, hEtaSpec, (hM M m d).2⟩⟩

end Siegel2
