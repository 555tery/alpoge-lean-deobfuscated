/- Reading edition
Defines coefficientwise derivatives, homogeneous polynomial convergence, real Gram
determinants, exponential curvature support, and invariant curved metric structures on
smooth complex forms with disk derivative bounds.
-/

import P.Hypersurfaces.S.SmoothFormsAndHyperbolicity

noncomputable section

open MvPolynomial Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces2

abbrev ComplexPolynomial (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def IsForm2 (d : ℕ) (F : ComplexPolynomial n) : Prop := F.IsHomogeneous d ∧ IsSmoothForm2 F

def tangent2 (F : ComplexPolynomial n) : Submodule ℂ (ComplexPolynomial n) :=
  Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)

def IsAnalyticGerm (d : ℕ) (Φ : ℂ → ComplexPolynomial n) (t₀ : ℂ) : Prop :=
  (∀ α, AnalyticAt ℂ (fun t => (Φ t).coeff α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, (Φ t).IsHomogeneous d

def HasCoeffDerivAt (Φ : ℂ → ComplexPolynomial n) (ξ : ComplexPolynomial n) (t₀ : ℂ) : Prop :=
  ∀ α, HasDerivAt (fun t => (Φ t).coeff α) (ξ.coeff α) t₀

def FormTendsto {T : Type} (d : ℕ) (l : Filter T) (Φ : T → ComplexPolynomial n) (F : ComplexPolynomial n) : Prop :=
  F.IsHomogeneous d ∧ (∀ᶠ t in l, (Φ t).IsHomogeneous d) ∧ ∀ α, Tendsto (fun t => (Φ t).coeff α) l (𝓝 (F.coeff α))

def gramDet {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (v : Fin p → V) : ℝ :=
  (Matrix.gram ℂ v).det.re

def HasLogSupport (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ : ℝ) : Prop := ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
  Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t

structure CurvedFormMetric (d r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop where
  pos : 0 < c
  ker : ∀ F ξ, IsForm2 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangent2 F)
  cont : ∀ (T : Type) (l : Filter T) (Φ ξ compositeMap : T → ComplexPolynomial n) (F η η' : ComplexPolynomial n), IsSmoothForm2 F → FormTendsto d l Φ F →
    FormTendsto d l ξ η → FormTendsto d l compositeMap η' → Tendsto (fun t => ⟪θ (Φ t) (ξ t), θ (Φ t) (compositeMap t)⟫_ℂ) l (𝓝 ⟪θ F η, θ F η'⟫_ℂ)
  support : ∀ (p : ℕ) (Φ : ℂ → ComplexPolynomial n) (ξ : Fin p → ℂ → ComplexPolynomial n) (η : ComplexPolynomial n) (t₀ : ℂ), IsAnalyticGerm d Φ t₀ →
    IsSmoothForm2 (Φ t₀) → (∀ a, IsAnalyticGerm d (ξ a) t₀) → HasCoeffDerivAt Φ η t₀ →
    0 < gramDet (fun a => θ (Φ t₀) (ξ a t₀)) →
      HasLogSupport (fun t => gramDet fun a => θ (Φ t) (ξ a t)) t₀ 0 ∧
      (θ (Φ t₀) η ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        HasLogSupport (fun t => gramDet fun a => θ (Φ t) (ξ a t)) t₀ (c * ‖θ (Φ t₀) η‖ ^ 2))

structure BoundedInvariantFormMetric (d r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop
    extends CurvedFormMetric d r c θ where
  diskBound2 : ∀ (Φ : ℂ → ComplexPolynomial n) (η : ComplexPolynomial n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsForm2 d (Φ s)) →
    t ∈ Metric.ball t₀ R → HasCoeffDerivAt Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2
  invariant : ∀ (F ξ compositeMap : ComplexPolynomial n) (g : GL (Fin n) ℂ), IsForm2 d F → ξ.IsHomogeneous d → compositeMap.IsHomogeneous d →
    ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val compositeMap)⟫_ℂ = ⟪θ F ξ, θ F compositeMap⟫_ℂ

def ExistsInvariantFormMetric : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (c : ℝ) (θ : ComplexPolynomial n → ComplexPolynomial n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  BoundedInvariantFormMetric d r c θ

end SmoothHypersurfaces2
