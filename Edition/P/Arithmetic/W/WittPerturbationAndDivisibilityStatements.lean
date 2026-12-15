/- Reading edition
Defines a truncated Witt expansion and formulates scaling, inverse numerator, filtration,
divisibility, and local root approximation properties for constructing bounded
annihilating polynomials.
-/

module
public import P.Arithmetic.C.CopiedWittRelationPolynomials

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

def frobeniusWeight2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : CoordIndex dep → ℕ := fun v => p ^ v.1.2

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def evalAuxiliaryBinaryForm (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (CoordPolynomial K (auxVarDepth r m)) :=
  eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariablePair p K r m) G

def rootCofactor {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (CoordPolynomial K (auxVarDepth r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar - WittVector.map C (θ w) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar)

end

def lowWeightTaylorSum (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (x e : CoordinateFamily p (Fin 2) S) : S :=
  ∑ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
    ev K (constantDepth 2 (m + 1)) x (D p K I P) * ev K (constantDepth 2 (m + 1)) e (monomial I 1)

def RootConstraintClosedUnderWeightedComponents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N : ℕ), P ∈ rootConstraintSpace p K m θ R l T s →
    weightedHomogeneousComponent (frobeniusWeight2 p (constantDepth 2 (m + 1))) N P ∈ rootConstraintSpace p K m θ R l T s

def TeichmullerScaling : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : CoordinateFamily p ι S) (c : S) (N : ℕ) (P : CoordPolynomial K dep), P.IsWeightedHomogeneous (frobeniusWeight2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def BoundedWittInverseNumerator : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (CoordPolynomial K dep)), ∃ w : WittVector p (CoordPolynomial K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ weightAtMost p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ weightAtMost p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : CoordIndex dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def WittArithmeticWeightBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (CoordPolynomial K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ weightAtMost p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ weightAtMost p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ weightAtMost p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ weightAtMost p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ weightAtMost p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : CoordPolynomial K dep) (lam : ℝ), 0 ≤ lam → c ∈ weightAtMost p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ weightAtMost p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* CoordPolynomial K dep) c).coeff j ∈ weightAtMost p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (wittVariables p dep K l).coeff j ∈ weightAtMost p dep K ω (ω l * p ^ j / p ^ m)

def WittEvaluationWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : CoordinateFamily p (Fin n) (CoordPolynomial K dep)) (Λ D' : ℝ) (Q : CoordPolynomial K (constantDepth n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ weightAtMost p _ K 1 D' →
    ev K (constantDepth n (m + 1)) x Q ∈ weightAtMost p dep K ω (Λ * D')

def MovingDerivativeDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (I : WittMultiIndex (constantDepth 2 (m + 1))) (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (N : ℕ), P ∈ movingDerivativeSupportSpace p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * indexWeight p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (U.coeff j).vars) →
    ∃ R : CoordPolynomial K (auxVarDepth r m),
      ev K (constantDepth 2 (m + 1)) ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] (D p K I P) =
        liftedVariable p K r m y ^ N * R

def WeightBoundAfterFactorRemoval : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) (N : ℕ) (Q R : CoordPolynomial K (auxVarDepth r m))
    (ω : Constraint r → ℝ) (γ : ℝ), Q = liftedVariable p K r m y ^ N * R → Q ∈ weightAtMost p (auxVarDepth r m) K ω γ →
    R ∈ weightAtMost p (auxVarDepth r m) K ω (γ - N * ω y)

def DistinctPowerProductDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → Constraint r) (N : Fin n → ℕ)
    (Q : CoordPolynomial K (auxVarDepth r m)), Function.Injective y → (∀ j, ∃ R, Q = liftedVariable p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, liftedVariable p K r m (y j) ^ N j) * R

def LowWeightTaylorRemainderBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : CoordPolynomial K (constantDepth 2 (m + 1))) (x : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)))
    (w : WittVector p (CoordPolynomial K (auxVarDepth r m))) (D' Λ Γ : ℝ),
    P ∈ weightAtMost p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w]) P -
        lowWeightTaylorSum p K m P x ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] ∈
      relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ) * D')

def TruncatedRootCofactorIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (CoordPolynomial K (auxVarDepth r m))),
    WittVector.truncate (m + 1) (rootCofactor p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          wittVariables p (auxVarDepth r m) K Constraint.numeratorVar) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) +
          evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def TaylorStepMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (CoordPolynomial K (auxVarDepth r m))) (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (rootCofactor p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * evaluatedRelations p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (frobeniusWeight2 p (constantDepth 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        wittVariables p (auxVarDepth r m) K Constraint.denominatorVar).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) →
    (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (wittVariablePair p K r m) P -
        ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          lowWeightTaylorSum p K m P
            ![WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w]
            ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] ∈
      relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def LowWeightTaylorDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (E' : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) (N : ℕ), P ∈ movingDerivativeSupportSpace p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) ∉ (U.coeff j).vars) →
    ∃ R, lowWeightTaylorSum p K m P ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] E' = liftedVariable p K r m y ^ N * R

def LowWeightTaylorWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (x e : CoordinateFamily p (Fin 2) (CoordPolynomial K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ weightAtMost p _ K 1 D' → lowWeightTaylorSum p K m P x e ∈ weightAtMost p dep K ω (Λ * D')

end ArithmeticCore.Gadget.MonicPolynomialData
