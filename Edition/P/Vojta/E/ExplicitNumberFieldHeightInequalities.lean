/- Reading edition
Defines explicit growth parameters and formulates number field height inequalities
involving local divisor contributions, truncated counting, extension degrees and
discriminants.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module TopologicalSpace ArithmeticCore.Complete2
open StatementData (expTower)

def powerDegreeBound (G : ℕ → ℕ) (n β : ℕ) : ℕ := n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β))

def auxiliaryBound5 (g j : ℕ) : ℕ := expTower 3 (10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] g (logSizeBudget g j) + 1) ^ 5) +
  (expTower 3 (endpointCutWeight g 3) + expTower 4 (endpointCutWeight g 4) + 1)

def ExplicitTowerGrowthStatement : Prop := ParameterizedAtlasPlaceBound (fun g j _ => auxiliaryBound5 g j) fun g j d L =>
  auxiliaryBound5 g j * (d * (1 + Real.log d) ^ auxiliaryBound5 g j + L)

def VariableDivisorHeightInequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ) (D : Fin p → V.Divisor2),
    K.IsCanonical2 → A.IsBig2 → (∀ i, (D i).IsNormalCrossings2) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (lK2 hLocPair8 : V.LocalHeight2) (onePlusLogAbsDiscriminant : Fin p → V.LocalHeight2),
    K.IsWeilFunction2 lK2 → A.IsWeilFunction2 hLocPair8 → (∀ i, (D i).IsWeilFunction2 (onePlusLogAbsDiscriminant i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
    ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
      lK2.height2 P + (∑ w : T, (onePlusLogAbsDiscriminant (j w) F P w - w.1.logNorm2)) / finrank k F ≤ ε * hLocPair8.height2 P +
        C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

def TruncatedCountingHeightInequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (S : Finset (IndexSet k)) (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2),
    K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 hLocPair8 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
    lK2.height2 P + onePlusLogAbsDiscriminant.height2 P ≤ onePlusLogAbsDiscriminant.truncatedCount2 P S + ε * hLocPair8.height2 P +
      C * Real.log (2 * finrank ℚ F) ^ B * (1 + Real.log |(discr F : ℝ)| / finrank ℚ F)

end ArithmeticCore.V.AtlasAssembly
