/- Reading edition
Defines bounded rational coordinates, arithmetic index, equations of bounded weight and
qualitative and Ackermann bounds for component counts and defining weights.
-/

import P.Shimura.M.MixedPeriodDomainsAndIndexedForms

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open Matrix PureShimura2 MixedShimura3

variable {n : ℕ}

def HeightAtMost2 (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small2 (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAtMost2 s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost2 s x}

def Index2 (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura3.IsAut2 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, MixedShimura3.IsAut2 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def formsLe2 (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → MixedShimura3.Frame2 D μ₀ → ℂ),
    (∀ χ ∈ s, HeightAtMost2 δ χ ∧ MixedShimura3.IsForm2 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, MixedShimura3.IsAdaptedFrame2 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def CutOutInWeight2 (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := MixedShimura2.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (formsLe2 D μ₀ Γ δ) V

def OptimalWithin2 (V W : Set (Fin n → ℂ)) : Prop := MixedShimura2.Optimal2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) (MixedShimura3.IsSpecialSet D μ₀ Γ) V W

def Comp2 (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => MixedShimura2.Subvariety2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) Y ∧ Y ⊆ Z) W

def HasComponentBounds (C : ℕ → ℕ) : Prop := ∀ V, MixedShimura2.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) V → (∃ δ, CutOutInWeight2 D μ₀ Γ δ V) ∧
  ∀ δ, CutOutInWeight2 D μ₀ Γ δ V → {W | OptimalWithin2 D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin2 D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, OptimalWithin2 D μ₀ Γ V W → ∃ Z, CutOutInWeight2 D μ₀ Γ (C δ) Z ∧ Comp2 D μ₀ Γ W Z

def AckermannComponentBoundsForm : Prop := ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ MixedShimura3.periodPoints2 D → Small2 D s → Index2 D μ₀ Γ s → HasComponentBounds D μ₀ Γ fun δ => ack 26 (δ + s + 1)

def FaithfulActionComponentBoundsForm : Prop := ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ MixedShimura3.periodPoints2 D → Small2 D s → Index2 D μ₀ Γ s →
    (∀ x ∈ inducedMap D.L D.w ℚ 0, (∀ v ∈ inducedMap D.L D.w ℚ 1 ∪ inducedMap D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
      HasComponentBounds D μ₀ Γ fun δ => ack 14 (δ + s + 1)

def QualitativeComponentBoundsForm : Prop := ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
  μ₀ ∈ MixedShimura3.periodPoints2 D → MixedShimura3.IsArithmeticSubgroup D μ₀ Γ → ∃ C, HasComponentBounds D μ₀ Γ C

end ShimuraComponentBounds
