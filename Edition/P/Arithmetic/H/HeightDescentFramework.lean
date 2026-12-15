/- Reading edition
Defines bounded polynomial models, Jacobian determinants, coordinate descent states and
recursive thresholds, then formulates the hypotheses sufficient for the main height
inequality.
-/

module
public import P.Arithmetic.C.CriterionImplicationChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore ArithmeticCore.UniformSelection.Core MvPolynomial NumberField IsDedekindDomain

def coeffNatAbsSum5 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def Small2 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ coeffNatAbsSum5 P ≤ X ^ b

def SmallUnivariate (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, Small2 X b (q.coeff k)

def SmallModel3 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : ImportedModel Empty s Φ B) : Prop :=
  Small2 X b 𝓜.dl ∧ SmallUnivariate X b 𝓜.W ∧ (∀ f, SmallUnivariate X b (𝓜.el f) ∧ SmallUnivariate X b (𝓜.mp f)) ∧ ∀ β, Small2 X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def coordinateTransform2 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def coordinateDerivative : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure OrbitIndex (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  permIndex2 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def OrbitIndex.IsAdmissible12 (b : OrbitIndex d) : Prop := b.shift = true → (b.permIndex2 : ℕ) = 0

def OrbitIndex.base_proof (b : OrbitIndex d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.permIndex2 : ℕ)) * coordinateTransform2 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def OrbitIndex.val (b : OrbitIndex d) : L := b.base_proof ζ x ^ d.factorial

def OrbitIndex.orbitDerivativeRow (b : OrbitIndex d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.permIndex2 : ℕ)) * coordinateDerivative b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def jacobian5 (H : Fin s → OrbitIndex d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).base_proof ζ x) • (H a).orbitDerivativeRow ζ x g).det

structure ForGenericSequence : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  base_ne_zero : ∀ b : OrbitIndex d, b.orbitDerivativeRow ζ x g ≠ 0 → b.base_proof ζ x ≠ 0

def RealizesPermutation [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop := γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section NumberFieldCase
variable {L : Type} [Field L] [NumberField L]

def nonunitBaseIndicator {d s : ℕ} (ζ : L) (x : Fin d → L) (w : pairConsistencyIndicator L) (H : Fin s → OrbitIndex d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).base_proof ζ x) = 1 then 0 else 1

def IsInertiaGenerator (w : pairConsistencyIndicator L) (γ : L ≃ₐ[ℚ] L) : Prop := ActsTriviallyOnResidueField2 w γ ∧ ∀ h, ActsTriviallyOnResidueField2 w h → h ∈ Subgroup.zpowers γ

def localContribution (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end NumberFieldCase

def GlobalOrbitDeterminantBound : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → ForGenericSequence ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → pairConsistencyIndicator L) (H : Nat.Primes → Fin s → OrbitIndex d) (τ : L →+* ℂ) (sigmaImage : Fin s → OrbitIndex d),
      (∀ q : Nat.Primes, Over (w q) q ∧ jacobian5 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧ (∀ a, (H q a).IsAdmissible12) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, IsInertiaGenerator (w q) γ ∧ RealizesPermutation ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H q a).perm = π)) ∧
      jacobian5 ζ (fun i => σ i x₀) g sigmaImage ≠ 0 ∧ (∀ a, (sigmaImage a).perm = 1 ∧ (sigmaImage a).IsAdmissible12) ∧
      s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-normalizedValue2 (w q) q (jacobian5 ζ (fun i => σ i x₀) g (H q)) -
          nonunitBaseIndicator ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (jacobian5 ζ (fun i => σ i x₀) g sigmaImage)‖

def OrbitValueInvariance : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (b : OrbitIndex d),
    IsPrimitiveRoot ζ d.factorial → b.IsAdmissible12 → RealizesPermutation ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (OrbitIndex d)

abbrev FrameLabel (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ OrbitIndex d ⊕ OrbitIndex d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure ModelSpecialization {s : ℕ} {Φ B : Type} (𝓜 : ImportedModel Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  published_result : 𝓜.IsGradeExposed Empty.elim
  ne : evalParameters Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (evalParameters Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (evalParameters Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (evalParameters Empty.elim fun i => (t i : L))).Splits
  root : evalConstraintExpr Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def TangentMinorHeightBound (d : ℕ) (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : ImportedModel Empty s (FrameLabel d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → pairConsistencyIndicator L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → SmallModel3 X b 𝓜 → dyadicThreshold b m * Real.log X ≤ J → ModelSpecialization 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, IsFixedByInertia (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (normalizedValue2 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.twistedBlock (β q))) -
        𝓜.firstErrorBound Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.twistedBlock βi))‖ →
    IsTranslationBound (ackermannBound2 b) m J t

def UniformTranslationBoundReduction : Prop :=
  valuationModelCriterion → ∀ d, ∃ (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ), ∀ G : ℕ → ℕ, (∀ b, ackermannBound2 b ≤ G b) → TangentMinorHeightBound d G dyadicThreshold

def lmulCharpolyCoeffs {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def HasBoundedRelation (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small2 X κ H ∧ aeval t H = 0

structure SumProductState (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  leadingBound : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  entries2 : ∀ i, (eqn i).Monic ∧ SmallUnivariate X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def SumProductState.leftCoordinateMap {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def HoldsEventually (P : (ℕ → ℕ) → Prop) : Prop := ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def BoundedRelationDescent (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : SumProductState X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    HasBoundedRelation X b S.leftCoordinateMap → Nonempty (SumProductState X (G b) s (r + 1) a)

def HeightGrowthStatement (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    SumProductState X b 0 d (lmulCharpolyCoeffs d x₀) → StatementData.ht x₀ < G b * Real.log X

def RestrictedCoordinateHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : SumProductState X b s r (lmulCharpolyCoeffs d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ StatementData.ht x₀ →
    ∀ i, Height.logHeight₁ (S.leftCoordinateMap i) ≤ G b * StatementData.ht x₀

def SmallRelationOrModel (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S₀ : SumProductState X b s r (lmulCharpolyCoeffs d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    HasBoundedRelation X (G b) S₀.leftCoordinateMap ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s)) (𝓜 : ImportedModel Empty s (FrameLabel d s S) S),
      SmallModel3 X (G b) 𝓜 ∧ ModelSpecialization 𝓜 (G b) S₀.leftCoordinateMap L ϑ ∧ ForGenericSequence ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → OrbitIndex d, jacobian5 ζ (fun i => σ i x₀) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.leftCoordinateMap ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.leftCoordinateMap ϑ (𝓜.twistedBlock β) * jacobian5 ζ (fun i => σ i x₀) g H) ^ 2 = 1

def SumProductMonotone : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : SumProductState X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : SumProductState X' b' s r a, S'.leftCoordinateMap = S.leftCoordinateMap) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → HasBoundedRelation X κ t → HasBoundedRelation X' κ' t

def descentBound2 (G : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => dyadicThreshold (G b) (2 * descentBound2 G dyadicThreshold s (G^[4] b)) + 4 * descentBound2 G dyadicThreshold s (G^[4] b) +
      2 * G (G b)

def heightThreshold5 (G : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := descentBound2 G dyadicThreshold d (d + 2 * n + 5)

def SharpInequalityOfDescentBounds : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    BoundedRelationDescent G → HeightGrowthStatement G → RestrictedCoordinateHeightBound G → SmallRelationOrModel G → TangentMinorHeightBound d G dyadicThreshold → GlobalOrbitDeterminantBound → OrbitValueInvariance → SumProductMonotone →
    ∀ n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (heightThreshold5 G dyadicThreshold d n)

end ArithmeticCore.UniformSelection.PolyNorms
