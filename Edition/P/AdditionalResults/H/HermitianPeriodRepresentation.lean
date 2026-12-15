/- Reading edition
Defines a rational period representation of a Lie algebra by symplectic matrices with
commuting central elements and a Siegel base point. It then states the hermitian transfer
finiteness proposition for arithmetic subgroups.
-/

import P.Siegel.S.SiegelModularAtypicalSetting
import P.PureShimura.L.LieDomainZilberPinkFormulation

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer
open Matrix PureShimura2
open Siegel2 (CoordinateFamily MatrixFamily siegelProof isComplexStructureAt)

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ)

structure PeriodRepresentation (g m : ℕ) where
  ρ : Fin n → MatrixFamily g ℚ
  z : Fin m → MatrixFamily g ℚ
  t : Fin m → ℝ
  τ₀ : CoordinateFamily g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  hRhoSymp : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  le_span_of_integral_closure : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  lieCenter : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ siegelProof g
  hcLe2 : isComplexStructureAt τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def ZilberPink2 : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ periodPoints2 L →
    (∃ g m, Nonempty (PeriodRepresentation L J₀ g m)) → IsArithmeticSubgroup L J₀ Γ → FinitenessConditions L J₀ Γ ∧
      (∀ V, Subvariety2 L J₀ Γ V → {W | Optimal2 L J₀ Γ V W}.Finite) ∧ AtypFinite2 L J₀ Γ

end HermitianTransfer
