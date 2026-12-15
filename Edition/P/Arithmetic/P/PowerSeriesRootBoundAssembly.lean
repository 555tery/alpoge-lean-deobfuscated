/- Reading edition
Defines logarithmic derivative bounds and valuation congruences for power series roots and
combines their degree induction steps with the degree zero cases.
-/

module
public import P.Arithmetic.R.RecursiveRootInvariantsAndFactorization

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

section Defs
variable {L : Type} [Field L] [CharZero L]

def LevelConstantCoeffAndLogDerivCondition (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rootInvariants2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivativeAtZero s) ≤ 1

def LevelValuationCongruence (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rootInvariants2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w (logDerivativeAtZero s - ρ * e) < 1

def RootLogDerivBoundAtDegree (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → LevelConstantCoeffAndLogDerivCondition w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (logDerivativeAtZero x) ≤ B

def RootValuationCongruenceAtDegree (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → LevelConstantCoeffAndLogDerivCondition w n g → LevelValuationCongruence w q ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero x - ρ * e) < 1

end Defs

def TranslatedRootLogDerivIdentity : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1), PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
    (∑ k ∈ Finset.range (g.natDegree + 1),
        (k : L) * (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * logDerivativeAtZero y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * logDerivativeAtZero ((hasseDeriv k g).eval a) = 0

def NonzeroRootHasNonzeroConstantCoeff : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L), P.Monic →
  (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 → PowerSeries.coeff 0 y ≠ 0

def RootRescalingAtNearestCriticalPoint : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤ w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def ExistenceOfHasseCenter : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ rootInvariants2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (normalizedDerivative n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (hasseDerivativeCompanionCharpoly n k g).eval ((hasseDeriv k g).eval a) = 0)

def MaxOneInvAbsFactorialMonotone : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (m d : ℕ), m ≤ d →
  max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def RootValuationOfCoeffValuations : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L) (e : ℕ → ℚ) (y : L),
  q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 → ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def WeightedSumLogDerivCongruence : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ) (ρ j : L) (z matrix_point_norm_two_sided : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 → ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (matrix_point_norm_two_sided k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * matrix_point_norm_two_sided i = 0 →
  w (j - ρ * (f : L)) < 1

def RootLogDerivBoundStep : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ),
  n + 1 ≤ d → RootLogDerivBoundAtDegree w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    RootLogDerivBoundAtDegree w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def RootLogDerivIntegralStep : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ),
  n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → RootLogDerivBoundAtDegree w n 1 → RootLogDerivBoundAtDegree w (n + 1) 1

def RootValuationCongruenceStep : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (q n : ℕ) (ρ : L),
  q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    RootValuationCongruenceAtDegree w q ρ n → RootValuationCongruenceAtDegree w q ρ (n + 1)

def HasseCenterOfInvariantsAndCharpoly : Prop := PowerSeriesSplittingWithSeparatedRoots → SplitCompanionAevalCharpoly → NonzeroRootHasNonzeroConstantCoeff → ExistenceOfHasseCenter
def RootLogDerivBoundStepOfAuxiliaryBounds : Prop := CoeffBoundOfCriticalPointsAwayFromOne → NonzeroRootHasNonzeroConstantCoeff → TranslatedRootLogDerivIdentity → RootRescalingAtNearestCriticalPoint → ExistenceOfHasseCenter → MaxOneInvAbsFactorialMonotone → RootLogDerivBoundStep
def RootLogDerivIntegralStepOfAuxiliaryBounds : Prop := CoeffBoundOfCriticalPointsAwayFromOne → NonzeroRootHasNonzeroConstantCoeff → TranslatedRootLogDerivIdentity → RootRescalingAtNearestCriticalPoint → ExistenceOfHasseCenter → RootLogDerivIntegralStep
def RootValuationStepOfAuxiliaryBounds : Prop :=
  CoeffBoundOfCriticalPointsAwayFromOne → NonzeroRootHasNonzeroConstantCoeff → TranslatedRootLogDerivIdentity → RootRescalingAtNearestCriticalPoint → ExistenceOfHasseCenter → RootValuationOfCoeffValuations → WeightedSumLogDerivCongruence → RootValuationCongruenceStep

section HeightBoundReduction
variable {L : Type} [Field L] [CharZero L]

private theorem root_log_deriv_bound_degree_zero (w : AbsoluteValue L ℝ) (B : ℝ) : RootLogDerivBoundAtDegree w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem root_valuation_congruence_degree_zero (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) : RootValuationCongruenceAtDegree w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end HeightBoundReduction

theorem root_log_deriv_bounds_of_steps (h₁ : TranslatedRootLogDerivIdentity) (h₂ : NonzeroRootHasNonzeroConstantCoeff) (h₃ : RootRescalingAtNearestCriticalPoint) (h₄ : HasseCenterOfInvariantsAndCharpoly)
    (h₅ : MaxOneInvAbsFactorialMonotone) (h₆ : RootValuationOfCoeffValuations) (h₇ : WeightedSumLogDerivCongruence) (h₈ : RootLogDerivBoundStepOfAuxiliaryBounds) (h₉ : RootLogDerivIntegralStepOfAuxiliaryBounds) (h₁₀ : RootValuationStepOfAuxiliaryBounds) :
    RootBoundsFromSplittingAndCoeffBounds := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have hCpConsequence := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg hIndexWeightEq hx hx0 hsym
    have bound : ∀ m ≤ d, RootLogDerivBoundAtDegree w m ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact root_log_deriv_bound_degree_zero w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have hValLeOne : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
        ∀ m ≤ d, RootValuationCongruenceAtDegree w q ρ m := by
      intro q ρ hq hqPrime hna hwq hρ m
      induction m with
      | zero => intro _; exact root_valuation_congruence_degree_zero w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg hIndexWeightEq hsym x hx hx0, ?_⟩
    intro q ρ hq hqPrime hna hwq hρ hcong
    exact hValLeOne q ρ hq hqPrime hna hwq hρ n hn g hg hIndexWeightEq hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg hIndexWeightEq hx hna hd hsym
    have hUnitEstimate : ∀ m ≤ d, RootLogDerivBoundAtDegree w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact root_log_deriv_bound_degree_zero w _
      | succ m ih => intro hm; exact hCpConsequence L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [logDerivativeAtZero]
    · exact hUnitEstimate n hn g hg hIndexWeightEq hsym x hx hx0

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
