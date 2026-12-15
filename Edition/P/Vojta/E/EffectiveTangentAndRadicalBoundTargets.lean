/- Reading edition
Defines exceptional set and error bounds for logarithmic tangent minors, together with
explicit tower functions for tangent place sums and tuple height radical estimates.
-/

module
public import P.Vojta.T.ThreeExceptionalHeightInequalities
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta
open Fintype (card)

def off_lines_criterion {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)

def TangentMinorEstimate (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, Bounded2 (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), IsTangentData (off_lines_criterion R) x v →
      Exceptional2 (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def UniformTangentMinorEstimate (E : ℕ → ℕ → ℕ) : Prop :=
  TangentMinorEstimate (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β

def tangentMinorTowerBound (a β : ℕ) : ℕ := expTower 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))

def ExplicitTangentMinorEstimate : Prop := UniformTangentMinorEstimate tangentMinorTowerBound

def arithmeticTowerBound (g : ℕ) : ℕ := expTower 5 (10 ^ 8 * (g + 1) ^ 3)

def ExplicitTangentAndRadicalBounds : Prop := Main7.DegreeBoundStatement arithmeticTowerBound arithmeticTowerBound ∧ Main7.EffectiveHeightBound arithmeticTowerBound arithmeticTowerBound

end ArithmeticCore.V.AtlasAssembly
