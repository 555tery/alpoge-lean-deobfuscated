/- Reading edition
Defines frames for finite extensions of rational function fields, integrality conditions,
trace and characteristic polynomial representatives, and injective trivializations
compatible with multiplication.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

structure Frame (F K : Type) [Field F] [Field K] [Algebra F K] where
  T : K
  μ : K
  transcendental : Transcendental F T
  finite : FiniteDimensional F⟮T⟯ K
  hMuNe2 : μ ≠ 0

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] (η : Frame F K)

instance : FiniteDimensional F⟮η.T⟯ K := η.finite

def degree3 : ℕ := finrank F⟮η.T⟯ K

def triv (k : ℕ) : K →ₗ[F] K := LinearMap.mulRight F (η.μ ^ k)

def IsIntegralOverParameter (u : K) : Prop := IsIntegral (Algebra.adjoin F {η.T}) u

def HasPoleBound2 (D : ℕ) (u : K) : Prop :=
  η.IsIntegralOverParameter u ∧ IsIntegral (Algebra.adjoin F {η.T⁻¹}) (u / η.T ^ D)

def polynomialRepresentative (r : F⟮η.T⟯) : F[X] := Function.invFun (aeval (R := F) (AdjoinSimple.gen F η.T)) r

def tracePoly (u : K) : F[X] := η.polynomialRepresentative (Algebra.trace F⟮η.T⟯ K u)

def charPoly (u : K) : F[X][Y] :=
  ∑ j ∈ Finset.range (η.degree3 + 1), monomial j (η.polynomialRepresentative ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j))

@[simp] theorem triv_apply (k : ℕ) (s : K) : η.triv k s = s * η.μ ^ k := rfl

theorem triv_add_mul (k j : ℕ) (s t : K) : η.triv (k + j) (s * t) = η.triv k s * η.triv j t := by
  simp only [triv_apply, pow_add]; ring

theorem triv_injective (k : ℕ) : Function.Injective (η.triv k) :=
  mul_left_injective₀ (pow_ne_zero k η.hMuNe2)

theorem degree_pos5 : 0 < η.degree3 := finrank_pos

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
