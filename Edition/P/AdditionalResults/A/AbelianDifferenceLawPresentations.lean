/- Reading edition
Defines polynomial difference laws, presentations of closed subsets of abelian varieties
and a height bound allowing an exceptional infinite subgroup translate.
-/

import P.AdditionalResults.A.AbelianCosetAndHeightStatements
import P.Consequences.C.CoefficientHeightAndCosetAlternative

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2

def AbelianVariety2.importedCharts.IsLawOn2 {F : Ground2} {A : AbelianVariety2 F} {r n : ℕ} (c :
    A.importedCharts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.RationalPoint2 (algebraMap F Algebraic2)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.RepresentsPoint P x →
    c.RepresentsPoint Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.RepresentsPoint (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def importedOffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground2) [NumberField F] (A : AbelianVariety2 F) (r : ℕ) (c : A.importedCharts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous2 σ →
    (∀ y : Fin (r + 1) → Algebraic2, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.RepresentsPoint P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn2 X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.RationalPoint2 (algebraMap F Algebraic2)) (z : Fin (r + 1) → F), c.RepresentsPoint P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.RationalPoint2 (algebraMap F Algebraic2)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight2 (σ i) + ∑ j, ∑ l, coeffHeight2 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def importedAdditionLawsExist : Prop :=
  ∀ (F : Ground2) [NumberField F] (A : AbelianVariety2 F) (r : ℕ) (c : A.importedCharts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous2 σ ∧
      (∀ y : Fin (r + 1) → Algebraic2, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.RepresentsPoint P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn2 X law

end AbelianSetting2
