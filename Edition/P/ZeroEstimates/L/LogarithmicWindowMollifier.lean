/- Reading edition
Builds a smooth-like window weight by sampling a bump along a geometric progression,
normalizing a partial sum of shifts, and defines a piecewise linear tent supported near
one.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates

structure isRadialMollifier (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  leHalf : ∀ x, e x ≤ 1 / 2
  lipschitz2 : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

def sampleExp (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

def windowRadius (η h : ℝ) : ℕ := ⌈η / h⌉₊

def sampleSum (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(windowRadius η h : ℤ)) (windowRadius η h), sampleExp e h r

def normalizedWindowSum (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, sampleExp e h (t - j)) / sampleSum e η h

def logWindowWeight (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then normalizedWindowSum e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

def tentBump (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end ZeroEstimates
