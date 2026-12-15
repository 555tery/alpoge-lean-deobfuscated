/- Reading edition
Defines Weyl sums with phases n and n³, counts of equal power sums, and reduces an eighth
moment bound to a ternary cubic form representation count via dyadic splitting.
-/

module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting
open UnitAddTorus MeasureTheory

def cubicWeylSum (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ n ∈ I, a n * mFourier ![n, n ^ 3] t

def repCount (I : Finset ℤ) (s c : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 4 => I).filter fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c).card

def coeffL2NormSq (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

def cubicSystemCountBound (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ s c : ℤ,
  (repCount (Finset.Icc (N : ℤ) (2 * N)) s c : ℝ) ≤ C ε * (N : ℝ) ^ ε

def ternaryFormCountBound (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ s : ℕ, 1 ≤ s → ∀ m : ℤ,
  ({p : ℤ × ℤ × ℤ | 3 * |p.1| ≤ s ∧ 3 * |p.2.1| ≤ s ∧ 3 * |p.2.2| ≤ s ∧
    s * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) + 2 * p.1 * p.2.1 * p.2.2 = m}.ncard : ℝ) ≤ C ε * (s : ℝ) ^ ε

def eighthMomentBound (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a : ℤ → ℂ,
  ∫ t, ‖cubicWeylSum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8 ≤
    K ε * (N : ℝ) ^ ε * coeffL2NormSq (Finset.Icc (-(N : ℤ)) N) a ^ 4

def EighthMomentEnergyIdentity : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ) (R : ℝ), (∀ s c, (repCount I s c : ℝ) ≤ R) →
  ∫ t, ‖cubicWeylSum I a t‖ ^ 8 ≤ R * coeffL2NormSq I a ^ 4

def SplitPointCountBoundAt : Prop := ∀ (J : ℕ) (I : Finset ℤ) (P : Fin J → Finset ℤ) (a : ℤ → ℂ),
  (∀ j k, j ≠ k → Disjoint (P j) (P k)) → (∀ j, P j ⊆ I) → (∀ n ∈ I, ∃ j, n ∈ P j) →
    ∫ t, ‖cubicWeylSum I a t‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖cubicWeylSum (P j) a t‖ ^ 8

def ReflectionMomentInvariance : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ),
  ∫ t, ‖cubicWeylSum (I.image fun n => -n) a t‖ ^ 8 = ∫ t, ‖cubicWeylSum I (fun n => a (-n)) t‖ ^ 8

def cubicCountMonotone : Prop := ∀ (I I' : Finset ℤ) (s c : ℤ), I ⊆ I' → repCount I s c ≤ repCount I' s c

def LogFactorAbsorption : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
  (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ^ 7 ≤ (14 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ ε

def FullRangeEighthMomentBound : Prop := ∀ C : ℝ → ℝ, cubicSystemCountBound C →
  eighthMomentBound fun ε => (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0

def Coordinates2 : Prop := ∀ (N : ℕ) (x : Fin 4 → ℤ), (∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N)) →
  3 * |x 0 + x 1 - x 2 - x 3| ≤ ∑ i, x i ∧ 3 * |x 0 - x 1 + x 2 - x 3| ≤ ∑ i, x i ∧
    3 * |x 0 - x 1 - x 2 + x 3| ≤ ∑ i, x i ∧
    3 * ((∑ i, x i) * ((x 0 + x 1 - x 2 - x 3) ^ 2 + (x 0 - x 1 + x 2 - x 3) ^ 2 + (x 0 - x 1 - x 2 + x 3) ^ 2) +
      2 * (x 0 + x 1 - x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 - x 2 + x 3)) =
      16 * ∑ i, x i ^ 3 - (∑ i, x i) ^ 3

def cubicCountFromTernaryCount : Prop := ∀ C : ℝ → ℝ, ternaryFormCountBound C →
  cubicSystemCountBound fun ε => max (C ε) 0 * 8 ^ ε

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
