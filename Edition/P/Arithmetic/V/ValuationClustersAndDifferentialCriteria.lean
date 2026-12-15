/- Reading edition
Defines integer orders on fields, clusters determined by pairwise orders, weighted cluster
sums, conditions on derivations and a logarithmic differential criterion for algebraic
dependence.
-/

import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace ArithmeticCore.hasBasicBound

structure Place2 (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  germ_ne_zero_iff : π ≠ 0
  ordPi : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace Place2

variable (v : Place2 K)

def HasOrderAtLeast (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def exists_prime_valuation_of_not_integral (a : K) : ℤ := max 0 (-v.ord a)

def taylorOrderBound (c : K) (l n : ℤ) (h : K[X]) : Prop := ∀ j : ℕ, v.HasOrderAtLeast (n - j * l) ((taylor c h).coeff j)

def localSelection (I : Finset K) (c : K) (l : ℤ) : Finset K := I.filter fun x => v.HasOrderAtLeast l (x - c)

def pairwiseOrderBounds (I : Finset K) (ρ σ : ℤ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def nontrivialWeightLevelSets (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.localSelection I p.2 p.1)).filter fun E => 2 ≤ #E.2

def isNontrivialCluster (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop := c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.localSelection I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ := ∑ i ∈ Ioc ρ l, μ (i, v.localSelection I c i)

def exists_finset_linear_combination (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) := {e | ∀ a, v.HasOrderAtLeast 0 a → v.HasOrderAtLeast 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop := ∀ a : K, algebraMap K L a ∈ V ↔ v.HasOrderAtLeast 0 a

end Place2

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def Place2.F (v : Place2 K) (c : ℝ) (I : Finset K) : ℝ := ∑ E ∈ v.nontrivialWeightLevelSets I (-v.exists_finset_linear_combination I) (v.exists_finset_linear_combination I), wt c #I #E.2

inductive IsHomogeneousDerivationPolynomial : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : IsHomogeneousDerivationPolynomial 0 fun _ => a
  | lin (x : K) : IsHomogeneousDerivationPolynomial 1 fun e => e x
  | zero (n : ℕ) : IsHomogeneousDerivationPolynomial n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} : IsHomogeneousDerivationPolynomial n f → IsHomogeneousDerivationPolynomial n g → IsHomogeneousDerivationPolynomial n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} : IsHomogeneousDerivationPolynomial m f → IsHomogeneousDerivationPolynomial n g → IsHomogeneousDerivationPolynomial (m + n) fun e => f e * g e

def logDifferentialSpan (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) : Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def logDifferentialDependence : Prop := ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ logDifferentialSpan k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def Place2.finite_poles2 (v : Place2 K) (Z : Finset K) : ℝ := ∑ z ∈ Z, (v.exists_prime_valuation_of_not_integral z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : Place2 K → ℕ) (𝒱 : Set (Place2 K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.HasOrderAtLeast 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.HasOrderAtLeast 0 (a i) ∧ v.HasOrderAtLeast 0 (b i)) ∧ w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  toTensor2 : ∀ (N : ℕ) (Δ : Derivation k K K → K), IsHomogeneousDerivationPolynomial N Δ → (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η → ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧ (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.finite_poles2 Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end ArithmeticCore.hasBasicBound
