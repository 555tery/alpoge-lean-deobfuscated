/- Reading edition
Defines counts of integer determinant one matrices of bounded entries lifting a matrix
modulo p, of modular inverse pairs with prescribed residues, and a shifted fiber
parameter.
-/

module
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace SL2LiftCounting

def boundedLiftCount2 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 2 => Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(T : ℤ)) T).filter
    fun M => (Matrix.of M).det = 1 ∧ (Matrix.of M).map (Int.cast : ℤ → ZMod p) = g).card

def inversePairCount (p c : ℕ) (a₀ d₀ : ZMod p) : ℕ :=
  ((Finset.range c ×ˢ Finset.range c).filter fun x =>
    x.1 * x.2 ≡ 1 [MOD c] ∧ (x.1 : ZMod p) = a₀ ∧ (x.2 : ZMod p) = d₀).card

def liftedQuotient (p : ℕ) (c₀ : ZMod p) (l : ℕ) : ℕ :=
  p + (c₀ * (l : ZMod p)⁻¹).val

end SL2LiftCounting
