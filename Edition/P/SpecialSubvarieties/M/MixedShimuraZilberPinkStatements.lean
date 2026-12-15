/- Reading edition
Sets up Siegel-type actions, automorphic forms, and special sets on Lie-subalgebra
domains, and states a quantitative Zilber–Pink property together with existence of such
data from arithmetic subgroups.
-/

import P.Siegel.S.SiegelModularAtypicalSetting
import P.SpecialSubvarieties.A.AbstractZilberPinkFramework

set_option autoImplicit false
noncomputable section
namespace Siegel4
open Matrix Complex Siegel4.Uniformity2
open Siegel2 (CoordinateFamily MatrixFamily SubFamily act2 den isComplexStructureAt realSpan2 domain2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def hom_isSaturated {A G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}

variable {g : ℕ}

def IsHolomorphicAtIdentity (D : Set (CoordinateFamily g)) (f : CoordinateFamily g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ D}

def IsPlaneNorm (𝔥 : LieSubalgebra ℚ (MatrixFamily g ℚ)) (u : MatrixFamily g ℝ) : Prop :=
  ∀ A ∈ 𝔥, ∃ B ∈ 𝔥, u * A.map (Rat.cast : ℚ → ℝ) = B.map (Rat.cast : ℚ → ℝ) * u

section
variable (𝔥 : LieSubalgebra ℚ (MatrixFamily g ℚ)) {G : Type} [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) (j : G → CoordinateFamily g → ℂ) (w : ℕ)

def DegreeCompatible (γ : G) (δ : SubFamily g) : Prop := ∀ τ ∈ domain2 𝔥, a γ τ = act2 δ.1 τ ∧ j γ τ = (den δ.1 τ).det ^ w

structure ActionCompatibilityData : Prop where
  sp : ∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0
  ne : (domain2 𝔥).Nonempty
  pos : 0 < w
  mul : ∀ τ ∈ domain2 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ domain2 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  holomorphic : ∀ γ, IsHolomorphicAtIdentity (domain2 𝔥) (j γ) ∧ ∀ p q, IsHolomorphicAtIdentity (domain2 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ),
    (∀ A : 𝔥, ψ (A.1.map (Rat.cast : ℚ → ℝ)) = (φ A).1.map (Rat.cast : ℚ → ℝ)) ∧
      ∀ τ ∈ domain2 𝔥, ∀ Y, isComplexStructureAt τ Y → isComplexStructureAt (a γ τ) (ψ Y)
  wittVariables : ∀ γ, ∀ τ ∈ domain2 𝔥, ‖j γ τ‖ ^ 2 * ((a γ τ).map im).det ^ w = (τ.map im).det ^ w
  arith : ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ, DegreeCompatible 𝔥 a j w γ δ) ∧
    ∀ δ : SubFamily g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → IsPlaneNorm 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) → ∃ γ ∈ G₀, DegreeCompatible 𝔥 a j w γ δ

structure IsForm2 (Γ : Subgroup G) (k : ℕ) (f : CoordinateFamily g → ℂ) : Prop where
  holo : IsHolomorphicAtIdentity (domain2 𝔥) f
  inv : ∀ γ ∈ Γ, ∀ τ ∈ domain2 𝔥, f (a γ τ) = j γ τ ^ k * f τ
  tagCoordMap : ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ domain2 𝔥, ∀ Y, isComplexStructureAt τ Y →
    ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + (Yᵀ * Y).trace) ^ n

def forms2 (Γ : Subgroup G) : Set (CoordinateFamily g → ℂ) := {f | ∃ k, IsForm2 𝔥 a j w Γ k f}

def IsSpecialSet (Γ : Subgroup G) (S : Set (CoordinateFamily g)) : Prop := ∃ 𝔨 ≤ 𝔥, (domain2 𝔨).Nonempty ∧ S = hom_isSaturated a Γ (domain2 𝔨)

end

def Quantitative2 : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (MatrixFamily g ℚ)) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g)
  (j : G → CoordinateFamily g → ℂ) (w : ℕ), ActionCompatibilityData 𝔥 a j w → ∀ τ ∈ domain2 𝔥, ∀ Y, isComplexStructureAt τ Y →
    ZilberPinkHolds2 (domain2 𝔥) (forms2 𝔥 a j w ⊤) (IsSpecialSet 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p)
      (Module.finrank ℝ ↥(realSpan2 (𝔥 : Set (MatrixFamily g ℚ)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℝ Y + LinearMap.mulRight ℝ Y)) / 2)

def automorphyDenominator (u : MatrixFamily g ℝ) (τ : CoordinateFamily g) : CoordinateFamily g := (u.map ofReal).toBlocks₂₁ * τ + (u.map ofReal).toBlocks₂₂
def symplecticAction (u : MatrixFamily g ℝ) (τ : CoordinateFamily g) : CoordinateFamily g := ((u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂) * (automorphyDenominator u τ)⁻¹

def ArithmeticSubgroupGivesDatum : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (MatrixFamily g ℚ)) (Γ : Subgroup (symplecticGroup (Fin g) ℝ)),
  (∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0) → (domain2 𝔥).Nonempty → (∀ u ∈ Γ, IsPlaneNorm 𝔥 u.1) →
  (∃ F : Finset Γ, ∀ u : Γ, ∃ v ∈ F, ∃ δ : SubFamily g, (u * v⁻¹).1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  (∃ N : ℕ, 0 < N ∧ ∀ δ : SubFamily g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → IsPlaneNorm 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) →
    ∃ u : Γ, u.1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  ActionCompatibilityData 𝔥 (fun u : Γ => symplecticAction u.1.1) (fun u τ => (automorphyDenominator u.1.1 τ).det) 1

def ZilberPink2 : Prop := Quantitative2 ∧ ArithmeticSubgroupGivesDatum

end Siegel4
