/- Reading edition
Defines p-adic correction, prime-weighted height gap and tangent matrix predicates, a
tower exponent, and a statement that height gaps for small integer systems with nonzero
Jacobian force translation bounds.
-/

module
public import P.Vojta.W.WeightedWittPerturbationHypotheses
public import P.Arithmetic.H.HeightDescentFramework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.One
open MvPolynomial NumberField ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

def HasPadicCorrection {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def HasHeightGap {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ) (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, HasPadicCorrection q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def IsNormalizedTangentFrame {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def IsHeightBoundData (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, Small2 X g (ρ i) ∧ aeval x (ρ i) = 0) →
    aeval x (ArithmeticCore.V.FourPointHypotheses.jacobian5 ρ) ≠ 0 → (∀ l, x l ≠ 0) → IsNormalizedTangentFrame ρ x V → T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → HasHeightGap x V (J / k) → IsTranslationBound κ m J fun i => x (.inl i)

def towerExponent (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def TowerExponentBound : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  IsHeightBoundData K k (2 ^ 2 ^ L) (2 ^ 2 ^ towerExponent K k L) m ((m + 2) ^ 2 ^ 2 ^ towerExponent K k L)

def IsHeightRelation {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ) (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def factorialBound (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def InvariantTangentHeightBound : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialBound d ∧
  (∀ i, Small2 2 (factorialBound d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
    IsHeightRelation ξ (lmulCharpolyCoeffs d x₀) v →
    HasHeightGap (fun i : {i // aeval (lmulCharpolyCoeffs d x₀) (ξ i) ≠ 0} => aeval (lmulCharpolyCoeffs d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (lmulCharpolyCoeffs d x₀) (pderiv l (ξ i)) * v b l)
      (s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) - factorialBound d)

end ArithmeticCore.One
