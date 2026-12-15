/- Reading edition
Defines finite complexes of valuations with compatible approximate derivations and
formulates existence and error estimates involving p-adic logarithms and sums of pth
powers.
-/

import Mathlib

noncomputable section
namespace ArithmeticCore.ValuationComplexes
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def size2 (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def secondaryOrder (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure IsApproximateDerivation2 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure DirectionalValuationSystem (D : Derivation K F F) where
  projectedUnitValuation : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : projectedUnitValuation p < 1
  real2 : ∀ g, secondaryOrder (projectedUnitValuation g) = 0
  size : ∀ d g, size2 (w d g) = size2 (projectedUnitValuation g)
  const : ∀ d (c : K), secondaryOrder (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, projectedUnitValuation g = projectedUnitValuation (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | secondaryOrder (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, secondaryOrder (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, projectedUnitValuation (g - algebraMap K F c) < 1
  alpha_grade_zero_projection : IsApproximateDerivation2 p projectedUnitValuation δ0
  ap : ∀ d, IsApproximateDerivation2 p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, projectedUnitValuation (δ d g - δ0 g - φ * D g) ≤ projectedUnitValuation p * projectedUnitValuation g

variable {p K F} {D : Derivation K F F}

def DirectionalValuationSystem.HasGaussParameterWithApproximation (S : DirectionalValuationSystem p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.projectedUnitValuation (Polynomial.aeval s P) =
      P.support.sup fun n => S.projectedUnitValuation (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.projectedUnitValuation (g - Polynomial.aeval s P / Polynomial.aeval s Q) <
        S.projectedUnitValuation g

def DirectionalValuationSystem.HasStableIntegralSubalgebra (S : DirectionalValuationSystem p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ secondaryOrder (S.w d g)

def DirectionalValuationSystem.hasCompatibleOrderValuation (S : DirectionalValuationSystem p K F D)
    (pairing_radical_bound : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, size2 (u g) = 0) ∧ (∀ c : K, secondaryOrder (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (u g) → n ≤ secondaryOrder (u (D g))) ∧ n - 1 ≤ secondaryOrder (u (D g)) - secondaryOrder (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ pairing_radical_bound, secondaryOrder (S.w d g) = secondaryOrder (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (pairing_radical_bound : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationSystem p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).HasStableIntegralSubalgebra base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).hasCompatibleOrderValuation (pairing_radical_bound ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ pairing_radical_bound ((S e.1).δ e.2), secondaryOrder ((S e'.1).w e'.2 g) = -secondaryOrder ((S e.1).w e.2 g) ∧
      size2 ((S e'.1).w e'.2 g) = size2 ((S e.1).w e.2 g) - len * secondaryOrder ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.RootedPolynomialStructure {base : Set F} {pairing_radical_bound : (F → F) →
    Set F} (C : Complex p K F D base pairing_radical_bound)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  independence : ∀ x, (C.S x).HasGaussParameterWithApproximation
  top : (C.S C.root).hasCompatibleOrderValuation (pairing_radical_bound ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  hEdgeUp : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ secondaryOrder ((C.S x).w d g))

def boundedLaurentProducts (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def padicApproximateLogExists : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def RatFuncComplexExistence : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (pairing_radical_bound : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (pairing_radical_bound δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base pairing_radical_bound,
      Nonempty (C.RootedPolynomialStructure (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def RatFuncComplexExistenceReduction : Prop := padicApproximateLogExists → RatFuncComplexExistence

def vanishingPowerSumDeltaBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → IsApproximateDerivation2 p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def shiftedPowerDeltaBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → IsApproximateDerivation2 p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def CombinedAuxiliaryConditions : Prop := vanishingPowerSumDeltaBound ∧ shiftedPowerDeltaBound

end ArithmeticCore.ValuationComplexes
