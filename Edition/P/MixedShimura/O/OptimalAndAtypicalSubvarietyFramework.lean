/- Reading edition
Defines dimension, defect, optimal subvarieties and atypical intersections, then
formulates finiteness and covering statements for two domains using Jacobi forms and
special sets.
-/

import Mathlib
import P.Siegel.S.SiegelModularAtypicalSetting

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet2 : Set A → Prop)

def Closed2 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def Subvariety2 (W : Set A) : Prop :=
  Closed2 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains2 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety2 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains2 X 𝓕 W)
def sectionMassDefect (W : Set A) : ℤ := (sInf {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal2 (V W : Set A) : Prop := Subvariety2 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety2 X 𝓕 W' → W ⊂ W' → W' ⊆ V → sectionMassDefect X 𝓕 SpecialSet2 W < sectionMassDefect X 𝓕 SpecialSet2 W'
def Atypical2 (S V W : Set A) : Prop :=
  ∃ T, SpecialSet2 T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def OptFinite2 : Prop := ∀ V, Subvariety2 X 𝓕 V → {W | Optimal2 X 𝓕 SpecialSet2 V W}.Finite
def AtypFinite2 : Prop :=
  ∀ S V, SpecialSet2 S → Subvariety2 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical2 X 𝓕 SpecialSet2 S V Q) ∧ ∀ W, Atypical2 X 𝓕 SpecialSet2 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def hull2 (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def ZilberPinkHolds2 (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety2 X 𝓕 (hull2 R {p})) ∧ (∀ W, Closed2 X 𝓕 W → hull2 R W = W) ∧
    (∀ S, SpecialSet2 S → Subvariety2 X 𝓕 S) ∧ IsGreatest (chains2 X 𝓕 X) N ∧
    ∀ W, Subvariety2 X 𝓕 W → ∃ S, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S) ∧
  OptFinite2 X 𝓕 SpecialSet2 ∧ AtypFinite2 X 𝓕 SpecialSet2
end

def hIdem4 (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev SiegelFiberTorusPoint (g n : ℕ) := CoordinateFamily g × (Fin g → ℂ) × (Fin n → ℂ)
def univ2 (g n : ℕ) : Set (SiegelFiberTorusPoint g n) := {p | p.1 ∈ siegelProof g ∧ ∀ j, p.2.2 j ≠ 0}
def remaining_condition (τ : CoordinateFamily g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : CoordinateFamily g) (-τ) *ᵥ fun i => (v i : ℂ)
def fiberAction (γ : MatrixFamily g ℤ) (τ : CoordinateFamily g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def jacobiOrbitRel (Γ : Subgroup (SubFamily g)) (p q : SiegelFiberTorusPoint g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (act2 γ.1 p.1, fiberAction γ.1 p.1 (p.2.1 + remaining_condition p.1 fun i => (l i : ℝ)), p.2.2)

structure IsJacobiForm (Γ : Subgroup (SubFamily g)) (k m : ℕ) (f : CoordinateFamily g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ siegelProof g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ siegelProof g, ∀ z, f (act2 γ.1 τ) (fiberAction γ.1 τ z) = (den γ.1 τ).det ^ k *
    hIdem4 (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  shiftOverlap : ∀ τ ∈ siegelProof g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      hIdem4 (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : SubFamily g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ siegelProof g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (act2 γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((act2 γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def jacobiPolynomialFunctions (Γ : Subgroup (SubFamily g)) (n : ℕ) : Set (SiegelFiberTorusPoint g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → CoordinateFamily g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, IsJacobiForm Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def spanOver2 (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def IsJacobiSpecial (Γ : Subgroup (SubFamily g)) (S : Set (SiegelFiberTorusPoint g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (MatrixFamily g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (domain2 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = hull2 (jacobiOrbitRel Γ) {p | p.1 ∈ domain2 𝔥 ∧
        (∃ v ∈ spanOver2 ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = remaining_condition p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ spanOver2 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => hIdem4 ((w₀ j : ℂ) + w j)}

def JacobiOptimalityStatement : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (SubFamily g)), IsCongruenceSubgroup Γ →
    ZilberPinkHolds2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) (jacobiOrbitRel Γ) (g * (g + 1) / 2 + g + n)

def gridContraction (g r : ℕ) : Set (CoordinateFamily (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ siegelProof g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def FixesLowVectors (γ : SubFamily (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def idempotent_combination_mul (g : ℕ) (S : CoordinateFamily r) : CoordinateFamily (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure IsFourierJacobiForm (Γ : Subgroup (SubFamily (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : CoordinateFamily (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ gridContraction g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ gridContraction g r, f (act2 γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ gridContraction g r, ∀ S : CoordinateFamily r, S.IsSymm →
    f (T + idempotent_combination_mul g S) = hIdem4 (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : SubFamily (g + r), FixesLowVectors γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ gridContraction g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (act2 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def fourierJacobiSums (Γ : Subgroup (SubFamily (g + r))) : Set (CoordinateFamily (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → CoordinateFamily (g + r) → ℂ),
    (∀ μ ∈ s, IsFourierJacobiForm Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def IsAdaptedComplexStructure (T : CoordinateFamily (g + r)) (J : MatrixFamily (g + r) ℂ) : Prop :=
  J * fromRows T (1 : CoordinateFamily (g + r)) = I • fromRows T (1 : CoordinateFamily (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : CoordinateFamily (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : CoordinateFamily (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def mixedLieDomain (𝔥 : LieSubalgebra ℚ (MatrixFamily (g + r) ℚ)) : Set (CoordinateFamily (g + r)) :=
  {T ∈ gridContraction g r | ∃ J ∈ Submodule.span ℂ ((fun A : MatrixFamily (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (MatrixFamily (g + r) ℚ))), IsAdaptedComplexStructure T J}

def mixedOrbitRel (Γ : Subgroup (SubFamily (g + r))) (T T' : CoordinateFamily (g + r)) : Prop := ∃ γ ∈ Γ, T' = act2 γ.1 T
def IsMixedSpecial (Γ : Subgroup (SubFamily (g + r))) (S : Set (CoordinateFamily (g + r))) : Prop :=
  ∃ 𝔥, (mixedLieDomain 𝔥).Nonempty ∧ S = hull2 (mixedOrbitRel Γ) (mixedLieDomain 𝔥)
def IsLowCongruenceSubgroup (Γ : Subgroup (SubFamily (g + r))) : Prop :=
  (∀ γ ∈ Γ, FixesLowVectors γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : SubFamily (g + r), FixesLowVectors γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def MixedOptimalityStatement : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (SubFamily (g + r))), IsLowCongruenceSubgroup Γ →
    ZilberPinkHolds2 (gridContraction g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) (mixedOrbitRel Γ) ((g + r) * (g + r + 1) / 2)

end MixedShimura2
