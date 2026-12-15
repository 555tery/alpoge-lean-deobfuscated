/- Reading edition
Defines projective dynamical systems, normalized heights and invariant correspondences,
then formulates density equivalences for preperiodic points, small points and varieties
arising from torsion translates.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace Coordinates4
open MvPolynomial Filter Topology

section cmFieldPropertiesProof
variable {k : Type} [Field k] {ι : Type}

def Closed2 (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}
def Irred2 (U Z : Set (ι → k)) : Prop :=
  Closed2 U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def IsDenseIn (P Z : Set (ι → k)) : Prop :=
  ∀ A : MvPolynomial ι k, (∀ x ∈ P ∩ Z, eval x A = 0) → ∀ x ∈ Z, eval x A = 0
def dim (Z : Set (ι → k)) : ℕ :=
  sSup {n | ∃ c : Fin n → ι, ∀ A : MvPolynomial (Fin n) k, (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0}
end cmFieldPropertiesProof

structure ProjectiveEndomorphism (k : Type) [Field k] (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k
  homogeneous : ∀ i, (F i).IsHomogeneous d
  hSolutions : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section dyn
variable {k : Type} [Field k] {N M d e : ℕ}

def ProjectiveEndomorphism.map_mem2 (f : ProjectiveEndomorphism k N d) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (f.F i)
def IsConeVariety (Y : Set (Fin (N + 1) → k)) : Prop := Irred2 {x | x ≠ 0} Y ∧ ∀ x ∈ Y, ∀ c : k, c ≠ 0 → c • x ∈ Y
def ProjectiveEndomorphism.preperiodicPoints (f : ProjectiveEndomorphism k N d) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ ∃ c : k, f.map_mem2^[b] x = c • f.map_mem2^[a] x}
def input_bound_double_exp (k : Type) [Field k] (N M : ℕ) : Set (Fin (N + 1) ⊕ Fin (M + 1) → k) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0}
def BiProjectiveVariety (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)) : Prop :=
  Irred2 (input_bound_double_exp k N M) Γ ∧ ∀ p ∈ Γ, ∀ a b : k, a ≠ 0 → b ≠ 0 → Sum.elim (a • (p ∘ Sum.inl)) (b • (p ∘ Sum.inr)) ∈ Γ
end dyn

structure AbelianUniformization {M D : ℕ} (θ : ProjectiveEndomorphism ℂ M D) (B : Set (Fin (M + 1) → ℂ)) where
  g : ℕ
  t : ℕ
  basis : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
  ϑ : Fin (M + 1) → (Fin g → ℂ) → ℂ
  χ : Fin (M + 1) → Fin t → ℤ
  φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)
  Φ : (Fin g → ℂ) × (Fin t → ℂ) → Fin (M + 1) → ℂ
  thetaDiff : ∀ i, Differentiable ℂ (ϑ i)
  shape : ∀ z u i, Φ (z, u) i = ϑ i z * Complex.exp (∑ j, (χ i j : ℂ) * u j)
  period : ∀ l, ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] (Fin t → ℂ)) (b : (Fin g → ℂ) →ᵃ[ℂ] ℂ),
    ∀ z u, Φ (z + basis l, u + a z) = Complex.exp (b z) • Φ (z, u)
  mapBasisMemSpan : ∀ l, φ (basis l) ∈ Submodule.span ℤ (Set.range basis)
  lift : ∀ z u, ∃ c : ℂ, θ.map_mem2 (Φ (z, u)) = c • Φ (φ z, (D : ℂ) • u)
  bounded10 : IsConeVariety B
  mem : ∀ p, Φ p ∈ B
  dense : IsDenseIn {x | ∃ p, ∃ c : ℂ, x = c • Φ p} B
  dim_eq : dim B = g + t + 1

def AbelianUniformization.Torsion2 {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AbelianUniformization θ B)
    (S : Set (Fin (M + 1) → ℂ)) : Prop :=
  ∃ (p₀ : (Fin H.g → ℂ) × (Fin H.t → ℂ)) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))),
    H.Φ p₀ ∈ θ.preperiodicPoints ∧ IsConeVariety S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧
    IsDenseIn {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = Module.finrank ℂ L + 1

def IsSpecialByCorrespondence {N d : ℕ} (f : ProjectiveEndomorphism ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : ProjectiveEndomorphism ℂ M (d ^ j)) (B S : Set (Fin (M + 1) → ℂ)) (H : AbelianUniformization θ B)
    (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ H.Torsion2 S ∧ BiProjectiveVariety Γ ∧
    (∀ p ∈ Γ, Sum.elim (f.map_mem2^[j] (p ∘ Sum.inl)) (θ.map_mem2 (p ∘ Sum.inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧
    Maximal (fun Z' => BiProjectiveVariety Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.map_mem2^[n] '' Y ∧ dim Z = dim Y + 1

def PreperiodicDensityCriterion (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : ProjectiveEndomorphism ℂ N d), 2 ≤ d → ∀ Y, IsConeVariety Y → C N (dim Y) → (IsDenseIn f.preperiodicPoints Y ↔ IsSpecialByCorrespondence f Y)

abbrev Qbar : Type := AlgebraicClosure ℚ

def coordinateField {ι : Type} (x : ι → Qbar) : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ (Set.range x)
instance {ι : Type} [Finite ι] (x : ι → Qbar) : FiniteDimensional ℚ (coordinateField x) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).isIntegral
instance {ι : Type} [Finite ι] (x : ι → Qbar) : NumberField (coordinateField x) := ⟨⟩
def absoluteLogHeight2 {ι : Type} [Finite ι] (x : ι → Qbar) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : coordinateField x)) /
    (Module.finrank ℚ (coordinateField x) : ℝ)
def ProjectiveEndomorphism.small {N d : ℕ} (f : ProjectiveEndomorphism Qbar N d) (ε : ℝ) : Set (Fin (N + 1) → Qbar) :=
  {x | ∃ h < ε, Tendsto (fun n : ℕ => absoluteLogHeight2 (f.map_mem2^[n] x) / (d : ℝ) ^ n) atTop (𝓝 h)}

def SmallPointDensityCriterion (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : ProjectiveEndomorphism Qbar N d), 2 ≤ d → ∀ Y, IsConeVariety Y → C N (dim Y) →
    ((∀ ε > 0, IsDenseIn (f.small ε) Y) ↔ IsDenseIn f.preperiodicPoints Y)

def UnconditionalVariant : Prop := PreperiodicDensityCriterion fun _ _ => True
def UnconditionalStatement : Prop := SmallPointDensityCriterion fun _ _ => True
def HypersurfaceDensityCriteria : Prop := PreperiodicDensityCriterion (fun N m => m = N) ∧ SmallPointDensityCriterion fun N m => m = N

end Coordinates4
