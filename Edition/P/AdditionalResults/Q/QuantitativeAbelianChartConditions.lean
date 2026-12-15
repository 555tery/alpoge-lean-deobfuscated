/- Reading edition
Defines size conditions for abelian charts and subgroups and formulates bounds for coset
representatives, finite place proximity, divisor support and polynomial image heights.
-/

import P.AdditionalResults.A.AbelianDifferenceLawPresentations
import P.Consequences.L.LogFormHeightAndProximityStatements

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2
  ArithmeticResults.GeneratedCotangent2 ArithmeticCore.V.Vojta

namespace AbelianVariety2.importedCharts
variable {K : Ground2} {A : AbelianVariety2 K} {r : ℕ} (c : A.importedCharts (r + 1))

def DataAndLawsOfSize (g : ℕ) (θ : K) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧ Exceptional2 g (fun _ : Unit => θ) ∧
    ∃ (m n : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K), m + n + r ≤ g ∧ Homogeneous2 ρ ∧
      (∀ i, Sized2 g θ (ρ i)) ∧ (∀ j l, ∃ q, Bounded2 g q ∧
        aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) ∧ c.IsLawOn2 Set.univ law ∧
      ∀ (f : MvPolynomial (Fin (r + 1)) K) (e : ℕ), f.IsHomogeneous e →
        ((∀ P y, c.RepresentsPoint P y → aeval y f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ))

def SizedSubgroup2 (a : ℕ) (H : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2))) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra Algebraic2 L) (o : Fin (r + 1)) (b : Fin (r + 1) → L)
    (T : Finset (Fin (r + 1))), b o = 1 ∧ AlgebraicIndependent Algebraic2 (fun t : T => b t) ∧
    (∀ l, AlgOfSize2 a (fun t : T => b t) (b l)) ∧ ∀ P y, c.RepresentsPoint P y → (P ∈ H ↔
      ∀ (q : MvPolynomial (Fin (r + 1)) Algebraic2) (e : ℕ), q.IsHomogeneous e → aeval b q = 0 → aeval y q = 0)

end AbelianVariety2.importedCharts

def BoundedCosetRepresentatives2 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground2) [NumberField K] (θ : K) (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)),
      c.DataAndLawsOfSize g θ →
    ∀ (κ : Type) (σ : κ → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F : Ground2) [NumberField F], K ≤ F → ∀ (P : A.RationalPoint2 (algebraMap K Algebraic2)) (x : Fin (r + 1) → Algebraic2) (n : ℕ)
      (z : Fin (r + 1) → F), c.RepresentsPoint P x → (∀ i, aeval x (σ i) = 0) → n ≠ 0 →
      c.RepresentsPoint (P ^ n) (fun l => z l) → ∃ (H : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)))
        (Q : A.RationalPoint2 (algebraMap K Algebraic2)) (F' : Ground2) (_ : NumberField F') (y : Fin (r + 1) → F'),
        c.SizedSubgroup2 (α (g + finrank ℚ F)) H ∧ F ≤ F' ∧ c.RepresentsPoint Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧
        (∀ b ∈ H, ∀ w, c.RepresentsPoint (Q * b) w → ∀ i, aeval w (σ i) = 0) ∧
        finrank ℚ F' ≤ α (g + finrank ℚ F) ∧ logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def FinitePlaceProximityBound (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground2) [NumberField K] (θ : K) (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)),
      c.DataAndLawsOfSize g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, Sized2 g θ (σ i)) → ∀ (F : Ground2) [NumberField F] (h : K ≤ F) (P : A.RationalPoint2 (algebraMap K Algebraic2))
      (z : Fin (r + 1) → F), c.RepresentsPoint P (fun l => z l) → (∃ i, eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i) ≠ 0) →
      ∀ V : Finset (FinitePlace F), placeLogHeightRatioSum e z (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) V ≤
        (1 / (g + 1) : ℝ) * logHeight z + α g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def DivisorSupportHeightBound (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground2) [NumberField K] (θ : K) (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)),
      c.DataAndLawsOfSize g θ →
    ∀ (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → Sized2 g θ s →
    (∃ P y, c.RepresentsPoint P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.RepresentsPoint P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.RepresentsPoint P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), Sized2 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.RepresentsPoint P y ∧ aeval y q ≠ 0) ∧ ∀ (F : Ground2) [NumberField F] (h : K ≤ F)
      (P : A.RationalPoint2 (algebraMap K Algebraic2)) (z : Fin (r + 1) → F), c.RepresentsPoint P (fun l => z l) →
      (∃ H : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.RepresentsPoint (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logCoordinateRadical z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PolynomialImageHeightBound (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground2) [NumberField K] (θ : K) (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)),
      c.DataAndLawsOfSize g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, Sized2 g θ (σ i)) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.RepresentsPoint P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), Sized2 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.RepresentsPoint P y ∧ aeval y q ≠ 0) ∧ ∀ (F : Ground2) [NumberField F] (h : K ≤ F)
      (P : A.RationalPoint2 (algebraMap K Algebraic2)) (z : Fin (r + 1) → F), c.RepresentsPoint P (fun l => z l) →
      (∃ H : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.RepresentsPoint (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ExistsCommonChartSize : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K), ∃ g θ, c.DataAndLawsOfSize g θ ∧ ∀ i, Sized2 g θ (σ i)

end AbelianSetting2
