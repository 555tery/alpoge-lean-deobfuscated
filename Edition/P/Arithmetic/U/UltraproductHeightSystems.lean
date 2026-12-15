/- Reading edition
Defines places as optional primes, infinite-depth scaling data over an ultrafilter,
eventual membership of ultraproduct points, support functionals, cone systems of
homogeneous polynomial lifts, and adelic restriction data.
-/

import P.Arithmetic.P.PolynomialLiftMap
import P.Vojta.U.UltraproductSetupCoreDefinitions
import P.Vojta.P.PeriodRepresentationModelData

section

noncomputable section
namespace ArithmeticCore.UltraproductHeights
open Module MvPolynomial Filter Height Real
open ArithmeticCore.V (RationalPoint2)
open ArithmeticCore.V.AbcCriteria (BoundedUltraproduct placeNorm BoundedUltraproductExists)

abbrev IndexSet : Type := Option Nat.Primes

structure InfiniteDepthScaling : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : BoundedUltraproduct U J fun _ => ℚ

def InfiniteDepthScaling.IsMember2 (𝒮 : InfiniteDepthScaling) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def InfiniteDepthScaling.support2 (𝒮 : InfiniteDepthScaling) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : IndexSet) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (placeNorm w (𝒮.𝔸.val i (g a)))

structure System extends InfiniteDepthScaling where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  bounded_images_form_sublattice : ∀ j x, toInfiniteDepthScaling.IsMember2 (P (j + 1)) x → toInfiniteDepthScaling.IsMember2 (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toInfiniteDepthScaling.IsMember2 (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  noLinear : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  isUnit_ratio : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
end System

end ArithmeticCore.UltraproductHeights

end

end

section

noncomputable section
namespace ArithmeticCore.UltraproductHeights
open Module Real NumberField Matrix StatementData
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a

structure AdelicWeightedBasis (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  det_ne_zero2 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace AdelicWeightedBasis
variable (g : AdelicWeightedBasis K n)
end AdelicWeightedBasis

end ArithmeticCore.UltraproductHeights

end

end
