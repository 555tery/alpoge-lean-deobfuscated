/- Reading edition
Packages algebraic theta values with a Galois action and complex period data, and defines
self-dual lattices satisfying scaling and Galois stability conditions.
-/

import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.A.AlgebraicNumbersAsRationalClosure

open Module Matrix Transcendence.K Torsion5 Jacobian2
open AbelianVarietyArithmetic hiding AlgNumbers
open AlgebraicNumberField (AlgNumbers)
open scoped InnerProductSpace
noncomputable section
namespace diagonalEqualizer

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : ComplexSubfield} [NumberField M] {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}

structure Ab (M : ComplexSubfield) (e : AlgNumbers →+* ℂ) (ε : ℚ → AlgNumbers) (n : Type) [Fintype n] [DecidableEq n] where
  θ : RatCharSpace n → AlgNumbers
  Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)
  Ω : Matrix n n ℂ
  c : ℂ
  mollify : AlgebraicAbsoluteValue ε θ Φ
  hFinMod : termModel e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem with_tensor_rat_smul (t : ℚ) (a : RatCharSpace n) : withTensor (t • a) = (t : ℝ) • withTensor a := by ext <;> simp [withTensor]

structure StableSelfDualLattice (Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)) (l : ℕ) (L : AddSubgroup (RatCharSpace n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, hyPolar a b = z
  le : ∀ a ∈ L, l • a ∈ intLattice n
  diagonal_equalizer_stable : ∀ g (a a' : RatCharSpace n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end diagonalEqualizer

end
