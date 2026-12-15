/- Reading edition
Defines the Siegel upper half space, symplectic action, Siegel modular forms, weakly
special sets from rational Lie subalgebras and the optimal and atypical finiteness
statements, including a curve case.
-/

import Mathlib

noncomputable section
namespace Siegel2
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev CoordinateFamily (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev MatrixFamily (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev SubFamily (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def siegelProof (g : ℕ) : Set (CoordinateFamily g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : MatrixFamily g ℤ) (τ : CoordinateFamily g) : CoordinateFamily g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def act2 (γ : MatrixFamily g ℤ) (τ : CoordinateFamily g) : CoordinateFamily g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure IsForm2 (Γ : Subgroup (SubFamily g)) (k : ℕ) (f : CoordinateFamily g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ siegelProof g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ siegelProof g, f (act2 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : SubFamily g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ siegelProof g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (act2 γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def forms2 (Γ : Subgroup (SubFamily g)) : Set (CoordinateFamily g → ℂ) := {f | ∃ k, IsForm2 Γ k f}

section
variable (𝓕 : Set (CoordinateFamily g → ℂ)) (Γ : Subgroup (SubFamily g))

def Closed2 (W : Set (CoordinateFamily g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ siegelProof g | ∀ f ∈ T, f τ = 0}

def Subvariety2 (W : Set (CoordinateFamily g)) : Prop :=
  Closed2 𝓕 W ∧ W.Nonempty ∧ ∀ A B, Closed2 𝓕 A → Closed2 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains2 (W : Set (CoordinateFamily g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (CoordinateFamily g), StrictMono c ∧ ∀ i, Subvariety2 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (CoordinateFamily g)) : ℕ := sSup (chains2 𝓕 W)

def isComplexStructureAt (τ : CoordinateFamily g) (J : MatrixFamily g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : CoordinateFamily g) = I • fromRows τ (1 : CoordinateFamily g)

def realSpan2 (U : Set (MatrixFamily g ℚ)) : Submodule ℝ (MatrixFamily g ℝ) :=
  Submodule.span ℝ ((fun A : MatrixFamily g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def domain2 (𝔥 : LieSubalgebra ℚ (MatrixFamily g ℚ)) : Set (CoordinateFamily g) :=
  {τ ∈ siegelProof g | ∃ J ∈ realSpan2 (𝔥 : Set (MatrixFamily g ℚ)), isComplexStructureAt τ J}

def IsSpecialSet (S : Set (CoordinateFamily g)) : Prop :=
  ∃ 𝔥, (domain2 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ domain2 𝔥, τ = act2 γ.1 τ'}

def sectionMassDefect (W : Set (CoordinateFamily g)) : ℤ :=
  (sInf {n | ∃ S, IsSpecialSet Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def Optimal2 (V W : Set (CoordinateFamily g)) : Prop :=
  Subvariety2 𝓕 W ∧ W ⊆ V ∧
    ∀ W', Subvariety2 𝓕 W' → W ⊂ W' → W' ⊆ V → sectionMassDefect 𝓕 Γ W < sectionMassDefect 𝓕 Γ W'

def Atypical2 (S V W : Set (CoordinateFamily g)) : Prop :=
  ∃ T, IsSpecialSet Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety2 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def OptFinite2 : Prop := ∀ V, Subvariety2 𝓕 V → {W | Optimal2 𝓕 Γ V W}.Finite

def AtypFinite2 : Prop :=
  ∀ S V, IsSpecialSet Γ S → Subvariety2 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (CoordinateFamily g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical2 𝓕 Γ S V Q) ∧ ∀ W, Atypical2 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def FinitenessConditions : Prop :=
  (∀ τ ∈ siegelProof g, Subvariety2 𝓕 {τ' | ∃ γ ∈ Γ, τ' = act2 γ.1 τ}) ∧
  (∀ S, IsSpecialSet Γ S → Subvariety2 𝓕 S) ∧
  IsGreatest (chains2 𝓕 (siegelProof g)) (g * (g + 1) / 2) ∧
  ∀ W, Subvariety2 𝓕 W → ∃ S, IsLeast {S | IsSpecialSet Γ S ∧ W ⊆ S} S

end

def IsCongruenceSubgroup (Γ : Subgroup (SubFamily g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : SubFamily g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def ZilberPink2 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (SubFamily g)), IsCongruenceSubgroup Γ →
    FinitenessConditions (forms2 Γ) Γ ∧ OptFinite2 (forms2 Γ) Γ ∧ AtypFinite2 (forms2 Γ) Γ

def ZilberPinkCurveCase : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (SubFamily g)), IsCongruenceSubgroup Γ → FinitenessConditions (forms2 Γ) Γ ∧
    ∀ V, Subvariety2 (forms2 Γ) V → dim (forms2 Γ) V = 1 → {W | Optimal2 (forms2 Γ) Γ V W}.Finite

end Siegel2
