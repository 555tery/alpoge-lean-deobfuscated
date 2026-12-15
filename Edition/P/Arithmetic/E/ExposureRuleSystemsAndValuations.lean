/- Reading edition
Defines constraint atoms, rule systems with well-formedness, valuations of integer data
and grade exposure via good primes, plus Witt relation spaces, null filtrations and
polynomial height bounds.
-/

module
public import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
public import P.CoordinateModels.V.ValuedLatticeExpressionError
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def integerLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive Constraint (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace Constraint
variable {ι V : Type}
def withinBounds (k : ℕ) : Constraint ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def Support2 (A : Set V) : Constraint ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end Constraint

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def constraintSpace : Constraint ι V → Submodule (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep
    (PrimeCoordinates.PrimeFieldClosure p) N)
  | .t z T θ => truncatedAnnihilator p dep _ N (translatedWeightAbove dep _ (integerWittPoint p _ (y z)) (indicatorWeight2 T) (θ * N))
  | .c ω γ => truncatedAnnihilator p dep _ N (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N))
def relativeDimensionGain (x x' : LatticeExpression (Constraint ι V)) : ℝ :=
  dimensionGain (x.eval (constraintSpace p dep N y)) (x'.eval (constraintSpace p dep N y)) / Module.finrank
      (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N)
end

structure RulePiece (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : LatticeExpression (Constraint ι V)
structure Rule2 (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (RulePiece ι V)
def Rule2.S {ι V : Type} (r : Rule2 ι V) : LatticeExpression (Constraint ι V) := .atom (.t r.z r.T r.θ)
def Rule2.K {ι V : Type} (o : V) (r : Rule2 ι V) : LatticeExpression (Constraint ι V) :=
  .joinExpressions (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure RuleSystem : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (Rule2 ι V)
attribute [instance] RuleSystem.fin RuleSystem.dec
namespace RuleSystem
variable (T : RuleSystem)
structure WellFormed : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => CoordinateModels.AuxiliaryEstimate.atomCount (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.everyAtom (Constraint.withinBounds T.k) ∧ (r.K T.o).everyAtom (fun a =>
      a.withinBounds T.k ∧ a.Support2 T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
def rulesInequality (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * relativeDimensionGain p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (relativeDimensionGain p T.dep N y r.S f.P + relativeDimensionGain p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, integerLogHeight (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * integerLogHeight (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  sum_product_of_injective_placement : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ integerLogHeight (y r.z f.ϖ) ∧
          2 * integerLogHeight (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def IsGradeExposed (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.rulesInequality p N y fun v l => integerLogHeight (y v l) / J
end RuleSystem
def gradeExposedConj : Prop := ∀ T : RuleSystem, T.WellFormed → ∃ J₀ Q : ℕ, T.IsGradeExposed J₀ Q
def ComputableExposureThreshold : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : RuleSystem, T.WellFormed →
    T.IsGradeExposed (F T.k) (F T.k)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def relationSpace (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) : Submodule K (CoordPolynomial K fun _ : ι => n) :=
  (weightAtLeast p (fun _ : κ => n) K 1 1 ⊓ weightAtMost p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ →
    CoordPolynomial K fun _ : ι => n) :
    ℕ → Submodule K (CoordPolynomial K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ weightAtMost p _ K 1 k ⊓ weightAtMost p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ relationSpace p K n k r ⊔ null r τ γ U j) * weightAtMost p _ K 1 k
end
def SmallHeight {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧
    ∀ a, Q * integerLogHeight (F.coeff a) ≤ J

def PrimeSelectionBound (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, SmallHeight k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, SmallHeight k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        integerLogHeight (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (fun i => aeval (wittVariables p (fun _ : ι =>
          n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F = 0

open NumberField in
def NumberFieldPrimeSelectionBound (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end ArithmeticCore
