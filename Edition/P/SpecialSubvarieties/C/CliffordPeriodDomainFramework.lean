/- Reading edition
Defines Clifford-type data attached to an integral quadratic form of signature two, its
period maps into Siegel space, and several propositional inputs including a transfer
principle for Zilber–Pink statements.
-/

import P.SpecialSubvarieties.O.OrthogonalPeriodDomainStatement
import P.SpecialSubvarieties.M.MixedShimuraZilberPinkStatements
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria

set_option autoImplicit false
noncomputable section
namespace Siegel4.Determinant3
open Matrix Complex Siegel2
open Siegel4.Uniformity2 (bilinearForm cone2 intMatrixAction IsStabilizing IsComplexStructureAt IsSignatureTwo ZilberPinkHolds2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}

abbrev SquareMatrix2 (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
structure GaussianFiltrationData (Q : SquareMatrix2 m ℤ) (g : ℕ) where
  c : Fin m → MatrixFamily g ℚ
  sp : ∀ i, IsInfinitesimallySymplectic (c i)
  cl : ∀ i j, c i * c j + c j * c i = (-2 * Q i j : ℚ) • 1
  pos : 0 < g
  sig : IsSignatureTwo Q
section
variable (R : Type) [Field R] (K : GaussianFiltrationData Q g)
def castMatrix (Q : SquareMatrix2 m ℤ) : SquareMatrix2 m R := Q.map (Int.cast : ℤ → R)
def IsOrthogonalLieElement {R : Type} [Field R] (Q : SquareMatrix2 m ℤ) (A : SquareMatrix2 m R) : Prop := Aᵀ * castMatrix R Q + castMatrix R Q * A = 0
def GaussianFiltrationData.coordinateMap : (Fin m → R) →ₗ[R] MatrixFamily g R := Fintype.linearCombination R fun i => (K.c i).map (Rat.cast : ℚ → R)
def GaussianFiltrationData.rho2 (A : SquareMatrix2 m R) : MatrixFamily g R := (-4 : R)⁻¹ • ∑ j, K.coordinateMap R ((A * (castMatrix R Q)⁻¹)ᵀ j) * K.coordinateMap R (Pi.single j 1)
def GaussianFiltrationData.logHeight2 : Lie g := LieSubalgebra.lieSpan ℚ _ {Y | ∃ A, IsOrthogonalLieElement Q A ∧ Y = K.rho2 ℚ A}
def GaussianFiltrationData.complexStructure (z : Fin m → ℂ) : MatrixFamily g ℝ :=
  (-2 / (bilinearForm Q z (star z)).re) • (K.coordinateMap ℝ (fun i => (z i).re) * K.coordinateMap ℝ fun i => (z i).im)
def GaussianFiltrationData.lo (z : Fin m → ℂ) : CoordinateFamily g := (K.coordinateMap ℂ z).toBlocks₂₁
def GaussianFiltrationData.toSiegel3 (z : Fin m → ℂ) : CoordinateFamily g := (K.coordinateMap ℂ z).toBlocks₁₁ * (K.lo z)⁻¹
def GaussianFiltrationData.periodDomain : Set (Fin m → ℂ) := {z ∈ cone2 Q | ∃ τ ∈ siegelProof g, hcLe2 τ = K.complexStructure z}
def GaussianFiltrationData.Lift (x : MatrixFamily g ℚ) (h : SquareMatrix2 m ℤ) (ε : ℚ) : Prop :=
  ∀ v, x * K.coordinateMap ℚ v = ε • K.coordinateMap ℚ (castMatrix ℚ h *ᵥ v) * x
def GaussianFiltrationData.IsEquivariantSection (σ : CoordinateFamily g → Fin m → ℂ) : Prop := (∀ i, Siegel4.IsHolomorphicAtIdentity (siegelProof g) fun τ => σ τ i) ∧
  ∀ z ∈ K.periodDomain, ∃ t : ℂ, t ≠ 0 ∧ σ (K.toSiegel3 z) = t • z
def GaussianFiltrationData.transportedAction (σ : CoordinateFamily g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : CoordinateFamily g) : CoordinateFamily g := K.toSiegel3 (intMatrixAction γ.1 (σ τ))
def GaussianFiltrationData.automorphyFactor2 (σ : CoordinateFamily g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : CoordinateFamily g) : ℂ :=
  (K.lo (intMatrixAction γ.1 (σ τ))).det / (K.lo (σ τ)).det
end

def ThetaAlgebraicityFromTorsion : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g), Q.IsSymm ∧ Q.det ≠ 0 ∧ (∀ (R : Type) [Field R] [CharZero R],
    Function.Injective (K.coordinateMap R) ∧ (∀ v, IsInfinitesimallySymplectic (K.coordinateMap R v) ∧ ∀ w,
      K.coordinateMap R v * K.coordinateMap R w + K.coordinateMap R w * K.coordinateMap R v = (-2 * v ⬝ᵥ castMatrix R Q *ᵥ w) • 1 ∧
      (K.coordinateMap R v * K.coordinateMap R w).trace = -2 * g * v ⬝ᵥ castMatrix R Q *ᵥ w ∧ IsOrthogonalLieElement Q ((vecMulVec v w - vecMulVec w v) * castMatrix R Q) ∧
      K.coordinateMap R v * K.coordinateMap R w - K.coordinateMap R w * K.coordinateMap R v = (-4 : R) • K.rho2 R ((vecMulVec v w - vecMulVec w v) * castMatrix R Q)) ∧
    IsLinearMap R (K.rho2 R) ∧ ∀ A, IsOrthogonalLieElement Q A → IsInfinitesimallySymplectic (K.rho2 R A) ∧
      (∀ v, K.rho2 R A * K.coordinateMap R v - K.coordinateMap R v * K.rho2 R A = K.coordinateMap R (A *ᵥ v)) ∧
      K.rho2 R A ∈ Submodule.span R {Y | ∃ v w, Y = K.coordinateMap R v * K.coordinateMap R w - K.coordinateMap R w * K.coordinateMap R v} ∧
      ∀ B, IsOrthogonalLieElement Q B → IsOrthogonalLieElement Q (A * B - B * A) ∧
        K.rho2 R (A * B - B * A) = K.rho2 R A * K.rho2 R B - K.rho2 R B * K.rho2 R A) ∧
  (∀ Y, Y ∈ K.logHeight2 ↔ ∃ A, IsOrthogonalLieElement Q A ∧ Y = K.rho2 ℚ A) ∧ (∀ Y, Y ∈ project2 K.logHeight2 ↔ ∃ A, IsOrthogonalLieElement Q A ∧ Y = K.rho2 ℝ A) ∧
  ∀ (𝔨 : LieSubalgebra ℚ (SquareMatrix2 m ℚ)) (𝔩 : Lie g), (∀ A, IsOrthogonalLieElement Q A → (A ∈ 𝔨 ↔ K.rho2 ℚ A ∈ 𝔩)) → ∀ A : SquareMatrix2 m ℝ, IsOrthogonalLieElement Q A →
    (A ∈ Submodule.span ℝ ((fun A : SquareMatrix2 m ℚ => A.map (Rat.cast : ℚ → ℝ)) '' (𝔨 : Set (SquareMatrix2 m ℚ))) ↔ K.rho2 ℝ A ∈ project2 𝔩)
def HasLocalUniformization : Prop := ∀ n (Q : SquareMatrix2 (n + 2) ℤ), IsSignatureTwo Q → ∀ z₀ ∈ cone2 Q, ∃ (g : ℕ) (K : GaussianFiltrationData Q g),
  ∃ z₁ ∈ connectedComponentIn (cone2 Q) z₀, ∃ τ ∈ siegelProof g, hcLe2 τ = K.complexStructure z₁ ∧ hFinMod K.logHeight2 τ = n
def AlgebraicityConditions : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g),
  (∀ z ∈ cone2 Q, K.complexStructure z * K.complexStructure z = -1 ∧ IsInfinitesimallySymplectic (K.complexStructure z) ∧ (∀ t : ℂ, t ≠ 0 → t • z ∈ cone2 Q ∧ K.complexStructure (t • z) = K.complexStructure z) ∧
    ∃ A, IsOrthogonalLieElement Q A ∧ K.complexStructure z = (2 : ℝ) • K.rho2 ℝ A ∧ (∀ B, IsComplexStructureAt Q z B ↔ B = A) ∧
      ∀ v, K.complexStructure z * K.coordinateMap ℝ v * K.complexStructure z = -K.coordinateMap ℝ (v + (2 : ℝ) • A *ᵥ A *ᵥ v)) ∧
  (∀ z ∈ K.periodDomain, K.toSiegel3 z ∈ siegelProof g ∧ hcLe2 (K.toSiegel3 z) = K.complexStructure z ∧ (K.lo z).det ≠ 0 ∧
    2 ^ g * (‖(K.lo z).det‖ * ((K.toSiegel3 z).map im).det) ^ 2 = (-(bilinearForm Q z (star z)).re) ^ g ∧
    ∀ (δ : SubFamily g) (h : GL (Fin m) ℤ), K.Lift (intToRat δ.1) h.1 1 → intMatrixAction h z ∈ K.periodDomain ∧ K.toSiegel3 (intMatrixAction h z) = act2 δ.1 (K.toSiegel3 z) ∧
      (K.lo (intMatrixAction h z)).det = (den δ.1 (K.toSiegel3 z)).det ^ 2 * (K.lo z).det) ∧ ∃ σ, K.IsEquivariantSection σ
def ComplexStructureNormComparable : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g), ∃ C : ℝ, ∀ z ∈ cone2 Q, bilinearForm Q z (star z) = -1 →
  1 + ((K.complexStructure z)ᵀ * K.complexStructure z).trace ≤ C * ‖z‖ ^ 4 ∧ ‖z‖ ^ 2 ≤ C * (1 + ((K.complexStructure z)ᵀ * K.complexStructure z).trace)
def PeriodDomainComponentMatch : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g), K.toSiegel3 '' K.periodDomain = domain2 K.logHeight2 ∧
  ∀ z ∈ K.periodDomain, connectedComponentIn (cone2 Q) z = K.periodDomain
def IsometryLiftingProperty : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g) (h : GL (Fin m) ℤ), h.1ᵀ * Q * h.1 = Q →
  ∃ (x : MatrixFamily g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧ K.Lift x h.1 ε ∧
    (∀ z, K.complexStructure (intMatrixAction h z) = toR x * K.complexStructure z * (toR x)⁻¹) ∧ ∃ φ : K.logHeight2 ≃ₗ⁅ℚ⁆ K.logHeight2, ∀ A, (φ A).1 = x * A.1 * x⁻¹
def DimensionUltraproduct : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g), K.periodDomain.Nonempty → ∃ F : Finset (GL (Fin m) ℤ), ∀ h, IsStabilizing Q K.periodDomain h →
  ∃ h' ∈ F, IsStabilizing Q K.periodDomain h' ∧ ∃ δ : SubFamily g, K.Lift (intToRat δ.1) (h * h'⁻¹).1 1
def CongruenceLiftingProperty : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g) (N : ℕ), 0 < N → ∀ z ∈ K.periodDomain, ∃ N' : ℕ, 0 < N' ∧ ∀ δ : SubFamily g,
  CongruentMod N' δ.1 1 → act2 δ.1 (K.toSiegel3 z) ∈ K.toSiegel3 '' K.periodDomain → ∃ h : GL (Fin m) ℤ, IsStabilizing Q K.periodDomain h ∧
    (∀ i j, (N : ℤ) ∣ (h.1 - 1) i j) ∧ K.Lift (intToRat δ.1) h.1 1
def sourceThreeBounds : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g) G, Uniformity2.IsCongruenceSubgroup Q K.periodDomain G → ∀ z ∈ K.periodDomain,
  ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ : SubFamily g, K.Lift (intToRat δ.1) γ.1.1 1) ∧
    ∀ δ : SubFamily g, CongruentMod N δ.1 1 → act2 δ.1 (K.toSiegel3 z) ∈ K.toSiegel3 '' K.periodDomain → ∃ γ ∈ G₀, K.Lift (intToRat δ.1) γ.1.1 1
def ArithmeticFormBounds : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g) G σ, Uniformity2.IsCongruenceSubgroup Q K.periodDomain G → K.periodDomain.Nonempty → K.IsEquivariantSection σ →
  ActionCompatibilityData K.logHeight2 (K.transportedAction σ G) (K.automorphyFactor2 σ G) 2
def ComponentBoundsAssembly : Prop := ∀ m g (Q : SquareMatrix2 m ℤ) (K : GaussianFiltrationData Q g) (G : Subgroup (GL (Fin m) ℤ)) σ (Λ : Subgroup G) (n : ℕ), (∀ γ ∈ G, IsStabilizing Q K.periodDomain γ) → K.IsEquivariantSection σ →
  ZilberPinkHolds2 (domain2 K.logHeight2) (Siegel4.forms2 K.logHeight2 (K.transportedAction σ G) (K.automorphyFactor2 σ G) 2 Λ) (Siegel4.IsSpecialSet K.logHeight2 (K.transportedAction σ G) Λ)
    (fun τ τ' => ∃ γ ∈ Λ, τ' = K.transportedAction σ G γ τ) n →
  ZilberPinkHolds2 K.periodDomain (Uniformity2.forms2 Q K.periodDomain (Λ.map G.subtype)) (Uniformity2.IsSpecialSet Q K.periodDomain (Λ.map G.subtype)) (Uniformity2.Eqv (Λ.map G.subtype)) n
def ZilberPinkTransfer : Prop := ∀ (A B : Type) (X : Set A) (Y : Set B) (φ : A → B) 𝓕 𝓖 (S : Set A → Prop) (T : Set B → Prop)
  (R : A → A → Prop) (R' : B → B → Prop) (n : ℕ), φ '' X = Y →
  (∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) → (∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) →
  (∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') → (∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) →
  ZilberPinkHolds2 Y 𝓖 T R' n → ZilberPinkHolds2 X 𝓕 S R n

end Siegel4.Determinant3
