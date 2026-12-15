/- Reading edition
Defines graded Lie data, mixed period domains, arithmetic subgroups, indexed frame forms,
special sets, and the associated Zilber–Pink statement with a dimension correction.
-/

import P.PureShimura.L.LieDomainZilberPinkFormulation
import P.MixedShimura.O.OptimalAndAtypicalSubvarietyFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2

variable {n : ℕ}

def splitting_map (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def inducedMap (L : LieLattice2 n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | ad L R (splitting_map R w) *ᵥ x = (k : R) • x}

structure ActionCompatibilityData (n : ℕ) where
  L : LieLattice2 n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : ad L ℚ w * (ad L ℚ w - 1) * (ad L ℚ w - 2) = 0
  lieCenter : ∀ x ∈ inducedMap L w ℚ 0, x ⬝ᵥ killingMatrix2 L ℚ *ᵥ w = 0 → ∀ s ∈ inducedMap L w ℚ 2, ad L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ inducedMap L w ℚ 2

variable (D : ActionCompatibilityData n)

def IsHodgeGenerator (J : Fin n → ℝ) : Prop :=
  J ∈ inducedMap D.L D.w ℝ 0 ∧
  (∀ x ∈ inducedMap D.L D.w ℝ 0, (ad D.L ℝ J ^ 3) *ᵥ x = -(ad D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ splitting_map ℝ D.w = 0 →
    x ⬝ᵥ (killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ inducedMap D.L D.w ℝ 1, ((4 : ℝ) • ad D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ inducedMap D.L D.w ℝ 2, ad D.L ℝ J *ᵥ s = 0

def periodPoints2 : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, IsHodgeGenerator D J ∧ v ∈ inducedMap D.L D.w ℝ 1 ∧ s ∈ inducedMap D.L D.w ℂ 2 ∧
    μ = ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def hermitianDomain2 : Set (Fin n → ℂ) := connectedComponentIn (periodPoints2 D) μ₀

def complexDimension2 : ℕ := n - (ad D.L ℂ μ₀ + 1).rank

abbrev Frame2 := Fin n → Fin (complexDimension2 D μ₀) → ℂ

def IsAdaptedFrame2 (μ : Fin n → ℂ) (B : Frame2 D μ₀) : Prop :=
  μ ∈ hermitianDomain2 D μ₀ ∧ (ad D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = complexDimension2 D μ₀

def IsAut2 (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * ad D.L ℝ x = ad D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ inducedMap D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' hermitianDomain2 D μ₀ = hermitianDomain2 D μ₀

def IsArithmeticSubgroup (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut2 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, IsAut2 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm2 (k : ℕ) (χ : Fin n → ℚ) (f : Frame2 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsAdaptedFrame2 D μ₀ μ B}
  wt : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ∀ g : Matrix (Fin (complexDimension2 D μ₀)) (Fin (complexDimension2 D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ inducedMap D.L D.w ℂ 2, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = MixedShimura2.hIdem4 (splitting_map ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ∃ C : ℝ, ∀ a, IsAut2 D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def forms2 : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → Frame2 D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm2 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def Eqv (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad D.L ℂ s)) *ᵥ μ

def domain2 (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ hermitianDomain2 D μ₀ | μ ∈ MixedShimura2.spanOver2 ℂ (U : Set (Fin n → ℚ))}

def IsSpecialSet (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (domain2 D μ₀ U).Nonempty ∧ S = MixedShimura2.hull2 (Eqv D Γ) (domain2 D μ₀ U)

def ZilberPink2 : Prop :=
  ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ periodPoints2 D → IsArithmeticSubgroup D μ₀ Γ →
    MixedShimura2.ZilberPinkHolds2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) (IsSpecialSet D μ₀ Γ) (Eqv D Γ) (complexDimension2 D μ₀ - Module.finrank ℚ D.u)

end MixedShimura3
