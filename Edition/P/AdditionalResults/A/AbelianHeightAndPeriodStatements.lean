/- Reading edition
Defines rational point coordinates, symmetrized height limits, and density conditions,
then formulates uniform bounds for torsion, bad reduction, and period data.
-/

import P.AdditionalResults.A.AbelianVarietyArithmeticAndEnumeration

namespace NumberFieldHeights4

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Height Module Matrix Filter

variable {K : Ground2} {g h m : ℕ}

namespace AbelianVariety2

variable {A : AbelianVariety2 K}

abbrev rationalPoints2 (A : AbelianVariety2 K) : Type := A.RationalPoint2 (RingHom.id K)

def importedCharts.RationalCoordinates (c : A.importedCharts m) (P : A.rationalPoints2) (y : Fin m → K) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value2 P.left _ (c.ratio j i)

noncomputable def importedCharts.heightBound16 [NumberField K] (c : A.importedCharts m) (P : A.rationalPoints2) : ℝ :=
  sInf {t | ∃ y, c.RationalCoordinates P y ∧ t = logHeight y / finrank ℚ K}

def importedCharts.HasCanonicalHeight2 [NumberField K] (c : A.importedCharts m) (P : A.rationalPoints2) (q : ℝ) : Prop :=
  Tendsto (fun j : ℕ => (c.heightBound16 (P ^ j) + c.heightBound16 (P ^ j)⁻¹) / (2 * j ^ 2)) atTop (nhds q)

def IsDense (S : Set A.rationalPoints2) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ Q ∈ S, ⊤ ≤ Q.left ⁻¹ᵁ O

def zpowRange (P : A.rationalPoints2) : Set A.rationalPoints2 := .range fun j : ℤ => P ^ j

def maps2 (P : A.rationalPoints2) : Set A.rationalPoints2 := .range fun f : A.toGrp ⟶ A.toGrp => P ≫ f.hom.hom

end AbelianVariety2

open AbelianVariety2

def LatticeMapsWithScalarComposite (Λ : AddSubgroup (Fin g → ℂ)) (Ω : sourceSiegel h) (k : ℕ) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = k • 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω, Q *ᵥ z ∈ Λ

def forallGroupLevels (c : ℕ → ℕ → ℕ)
    (p : ∀ {K : Ground2} [NumberField K] {A : AbelianVariety2 K}, A.rationalPoints2 → ℝ → ℕ → Prop) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) m (X : A.importedCharts m) (P : A.rationalPoints2) (q : ℝ),
    X.HasCanonicalHeight2 P q → p P q (c A.dim2 (finrank ℚ K))

def TorsionOrHeightLowerBound (c : ℕ → ℕ → ℕ) : Prop := forallGroupLevels c fun P q C => (∃ n, 0 < n ∧ n ≤ C ∧ P ^ n = 1) ∨ 1 ≤ C * q

def BadReductionHeightBound (c : ℕ → ℕ → ℕ) : Prop := forallGroupLevels c fun {_ _ A} P q C => A.dim2 ≠ 0 → IsDense (maps2 P) →
  ∃ S : Finset _, (∀ w ∉ S, A.GoodReduction3 w) ∧ 1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ C * q

def EndomorphismOrbitPeriodBound (c : ℕ → ℕ → ℕ) : Prop := forallGroupLevels c fun {K _ A} P q C => A.dim2 ≠ 0 → IsDense (maps2 P) →
  ∀ σ Λ, A.PeriodLatticeRealization2 σ Λ → let H := C * (q + Real.log |(discr K : ℝ)|)
    (∃ Ω : sourceSiegel (8 * A.dim2), IsPeriodRetract2 Λ Ω ∧ ThetaHeightBounded Ω C H) ∧ ∀ Ω, IsPeriodLatticeUpTo2 Λ Ω 1 → ThetaHeightBounded Ω C H

def CyclicOrbitPeriodBound (c : ℕ → ℕ → ℕ) : Prop := forallGroupLevels c fun {_ _ A} P q C => A.dim2 ≠ 0 →
  IsDense (zpowRange P) → ∀ σ Λ, A.PeriodLatticeRealization2 σ Λ →
    ∃ h ≤ 8 * A.dim2, ∃ (Ω : sourceSiegel h) (k : ℕ), 0 < k ∧ k ≤ C ∧ LatticeMapsWithScalarComposite Λ Ω k ∧ ThetaHeightBounded Ω C (C * q)

def CanonicalHeightExists : Prop := (∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K), (∃ m, Nonempty (A.importedCharts m)) ∧
  ∀ P : A.rationalPoints2, zpowRange P ⊆ maps2 P ∧ ∀ m (X : A.importedCharts m), (∃ y, X.RationalCoordinates P y) ∧
    (∀ y, X.RationalCoordinates P y → X.heightBound16 P = logHeight y / finrank ℚ K) ∧ ∃ q, X.HasCanonicalHeight2 P q) ∧
  AdmissibleIndexWords 1 fun A => ∃ P : A.rationalPoints2, IsDense (zpowRange P)

end NumberFieldHeights4
