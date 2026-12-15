/- Reading edition
Defines theta functions with rational characteristics, the quasi-periodicity predicate,
symplectic action on period matrices, reduced Siegel conditions, the theta-constant cone
and its vanishing ideal, quarter characteristics, and primitive-element presentation data.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

variable {g : ℕ}

def thetaWithCharacteristic (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def intVecToComplex2 (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def isThetaFunctionOfLevel (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + intVecToComplex2 m) = f z ∧
      f (z + τ *ᵥ intVecToComplex2 m) =
        exp (-(Real.pi * I * a * (intVecToComplex2 m ⬝ᵥ τ *ᵥ intVecToComplex2 m)) -
          2 * Real.pi * I * a * (intVecToComplex2 m ⬝ᵥ z)) * f z

def productSpan2 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, isThetaFunctionOfLevel a τ f ∧ isThetaFunctionOfLevel b τ h ∧ F = f * h}

def productThetaGaussianTerm (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def symplecticNumerator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def symplecticDenominator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def symplecticAction2 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  symplecticNumerator γ τ * (symplecticDenominator γ τ)⁻¹

def isMinkowskiReduced (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def perturbedPeriod (τ : Matrix (Fin g) (Fin g) ℂ) (t : SymmetricIndex g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • symmetricDirection p

def thetaConstantVector (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : ThetaCharacteristic g M → ℂ :=
  fun c => thetaConstant M τ c

def thetaConstantCone (g M : ℕ) : Set (ThetaCharacteristic g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ, x = s • thetaConstantVector M τ}

def thetaConstantVanishingIdeal (g M : ℕ) : Ideal (MvPolynomial (ThetaCharacteristic g M) ℂ) :=
  vanishingIdeal ℂ (thetaConstantCone g M)

def isQuarterCharacteristic (M : ℕ) (c : ThetaCharacteristic g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def quarterCharacteristicParity (M : ℕ) (c : ThetaCharacteristic g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def isCompleteCharacteristicSystem (M : ℕ) (T : Finset (ThetaCharacteristic g M)) : Prop :=
  (∀ c ∈ T, isQuarterCharacteristic M c) ∧
    Set.BijOn (quarterCharacteristicParity M) (T : Set (ThetaCharacteristic g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def characteristicMonomial {M : ℕ} (T : Finset (ThetaCharacteristic g M)) : MvPolynomial (ThetaCharacteristic g M) ℂ :=
  ∏ c ∈ T, X c

def nestedEval {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure PrimitiveElementPresentation (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  additional_joint_input_proof : MvPolynomial (Fin d) ℂ
  polys : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace PrimitiveElementPresentation

variable {ι : Type} {d : ℕ} (𝒢 : PrimitiveElementPresentation ι d)

def coordProjection2 (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def IsGenericProjection (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.additional_joint_input_proof ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, nestedEval E (𝒢.coordProjection2 x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, nestedEval 𝒢.eqn (𝒢.coordProjection2 x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof * x i = nestedEval (𝒢.polys i) (𝒢.coordProjection2 x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.additional_joint_input_proof ≠ 0 → nestedEval 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.coordProjection2 x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.additional_joint_input_proof ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end PrimitiveElementPresentation

end ArithmeticCore.AbelianHeights2
