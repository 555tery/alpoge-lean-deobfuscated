/- Reading edition
Defines null spaces using products of lifted variables and a recursive exponent sequence,
then formulates a closure criterion yielding membership at level d + 1.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def productNullSpace (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : CoordinateFamily p (κ × Fin d) (CoordPolynomial K fun _ : ι × Fin d => m + 1)) (seqIndex : ℕ → ι) (τ : ι → ℝ) (γ : ℕ →
        ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (CoordPolynomial K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, wittFrobeniusSubstitution p _ K (X (seqIndex j, i))) ^ g j)

def levelExponent2 (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => levelExponent2 d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def ProductNullSpaceClosure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k halfK integerShift kY : ℕ)
    (r : CoordinateFamily p (κ × Fin d) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι × Fin d =>
        m + 1)) (seqIndex : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι × Fin d
        => m + 1)
    (yWeight : ℝ) (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → seqIndex j = cc ∧ g j = G (j + 1) ∧
      yWeight + max (τ a) (τ cc) * levelExponent2 d integerShift G (j + 1) ≤ γ j) →
    kY + 4 * (levelExponent2 d integerShift G (d + 1) + G (d + 1) + integerShift + 2) ≤ halfK → 2 * halfK ≤ k →
    (∀ i, wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ :
        PrimeCoordinates.PrimeFieldClosure p)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ integerShift) →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 kY →
    Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (fun x => τ x.1) yWeight →
    Y * wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (productNullSpace p (PrimeCoordinates.PrimeFieldClosure p) d m k r seqIndex τ γ g 1 ⊔ relationSpace p
          (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k r) *
        weightAtMost p (fun _ : ι × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 halfK →
    ∃ e : Fin d → ℕ, Y * wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i, X (cc, i) ^ e i) ∈
      productNullSpace p (PrimeCoordinates.PrimeFieldClosure p) d m k r seqIndex τ γ g (d + 1)

end ArithBounds.SubspaceTheorem2
