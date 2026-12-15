/- Reading edition
Formulates house, ideal counting and trace approximation bounds and combines them with a
multiplier ideal criterion to obtain a bounded multiplier.
-/

import P.NumberFields.T.TraceDualApproximationAndTaylorLifting

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

def traceDualHouseLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-logRootDiscriminant F) ≤ house x

def commonTraceDualApproximationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-logRootDiscriminant F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def commonTraceDualApproximationReduction : Prop := traceDualHouseLowerBound → commonTraceDualApproximationStatement

def houseBallCardLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def traceDualCosetRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), hasBoundedTraceDualFrame b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, hasIntegralTracePairings b t) ∧
    ∀ g, hasIntegralTracePairings b g → ∃ t ∈ T, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (g - t)

def idealBoxCardUpperBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def traceDualApproximationCountBound : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, hasIntegralTracePairings b l → ∃ t ∈ T, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ nearTraceDual b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def traceDualMultiplierReduction : Prop := houseBallCardLowerBound → traceDualCosetRepresentatives → idealBoxCardUpperBound →
  traceDualApproximationCountBound → commonTraceDualApproximationStatement → traceDualMultiplierStatement

theorem bounded_multiplier_of_counting_bounds (hl : traceDualHouseLowerBound) (hlo : commonTraceDualApproximationReduction)
    (hb : houseBallCardLowerBound) (hc : traceDualCosetRepresentatives) (hi : idealBoxCardUpperBound) (hn :
        traceDualApproximationCountBound)
    (h : traceDualMultiplierReduction) : traceDualMultiplierStatement :=
  h hb hc hi hn (hlo hl)

end ArithmeticCore.NumberFields
