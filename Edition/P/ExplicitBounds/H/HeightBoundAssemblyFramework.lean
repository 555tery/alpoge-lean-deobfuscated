/- Reading edition
Defines size and height conditions, orbit data built from coordinate transforms, and the
chain of hypotheses that together yield an explicit sharp height inequality with a
recursively defined constant.
-/

import P.ExplicitBounds.I.IntegerPolynomialCoefficientNorm
import P.ExplicitBounds.W.WittLiftsAndLocalTowerCriteria
import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart2

section

noncomputable section
namespace ArithBounds.Construction6
open MvPolynomial NumberField IsDedekindDomain
def coeffL1Norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def Small2 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ coeffL1Norm P ≤ X ^ b

def HasSmallCoefficientsAndDegree (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, Small2 X b (q.coeff k)

def HasSmallPresentation (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : FrameSpecialization Empty s Φ B) : Prop :=
  Small2 X b 𝓜.dl ∧ HasSmallCoefficientsAndDegree X b 𝓜.W ∧ (∀ f, HasSmallCoefficientsAndDegree X b (𝓜.el f) ∧
      HasSmallCoefficientsAndDegree X b (𝓜.mp f)) ∧
    ∀ β, Small2 X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]
def coordinateTransform2 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def coordinateDerivative : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure OrbitIndex (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  index4 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
def OrbitIndex.isAdmissibleKind (b : OrbitIndex d) : Prop := b.shift = true → (b.index4 : ℕ) = 0

def OrbitIndex.base_proof (b : OrbitIndex d) : L :=
  (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.index4 : ℕ)) * coordinateTransform2 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def OrbitIndex.value2 (b : OrbitIndex d) : L := b.base_proof ζ x ^ d.factorial

def OrbitIndex.weightedOrbitDerivative (b : OrbitIndex d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.index4 : ℕ)) * coordinateDerivative b.coord (x ((b.perm ^ j) b.start))) •
      g ((b.perm ^ j) b.start)

def dependentJacobianDet (H : Fin s → OrbitIndex d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).base_proof ζ x) • (H a).weightedOrbitDerivative ζ x g).det

structure ForGenericSequence : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  hDerivNonzero : ∀ b : OrbitIndex d, b.weightedOrbitDerivative ζ x g ≠ 0 → b.base_proof ζ x ≠ 0

def FixesRootAndPermutesCoordinates [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols
section IdealPrimes
variable {L : Type} [Field L] [NumberField L]
def nonunitIndicator {d s : ℕ} (ζ : L) (x : Fin d → L) (w : FinitePlace3 L) (H : Fin s → OrbitIndex d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).base_proof ζ x) = 1 then 0 else 1

def GeneratesLocalSubgroup (w : FinitePlace3 L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  isInInertia w γ ∧ ∀ h, isInInertia w h → h ∈ Subgroup.zpowers γ

def localValuationContribution (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end IdealPrimes
def FrameProductFormulaBound : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → ForGenericSequence ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → FinitePlace3 L) (H : Nat.Primes → Fin s → OrbitIndex d) (τ : L →+* ℂ)
      (chosenIndex2 : Fin s → OrbitIndex d),
      (∀ q : Nat.Primes, LiesAbovePrime (w q) q ∧ dependentJacobianDet ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
        (∀ a, (H q a).isAdmissibleKind) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, GeneratesLocalSubgroup (w q) γ ∧ FixesRootAndPermutesCoordinates ζ (fun i => σ i x₀) γ π ∧
          ∀ a, (H q a).perm = π)) ∧
      dependentJacobianDet ζ (fun i => σ i x₀) g chosenIndex2 ≠ 0 ∧ (∀ a, (chosenIndex2 a).perm = 1 ∧ (chosenIndex2 a).isAdmissibleKind) ∧
      s * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-normalizedOrder (w q) q (dependentJacobianDet ζ (fun i => σ i x₀) g (H q)) -
          nonunitIndicator ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (dependentJacobianDet ζ (fun i => σ i x₀) g chosenIndex2)‖

def OrbitValueFixedByAutomorphism : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : OrbitIndex d),
    IsPrimitiveRoot ζ d.factorial → b.isAdmissibleKind → FixesRootAndPermutesCoordinates ζ x γ b.perm → γ (b.value2 ζ x) = b.value2 ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (OrbitIndex d)

abbrev FrameVariableIndex (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ OrbitIndex d ⊕ OrbitIndex d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure SpecializationConditions {s : ℕ} {Φ B : Type} (𝓜 : FrameSpecialization Empty s Φ B) (b : ℕ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  published_result : 𝓜.IsGradeExposed Empty.elim
  ne : evalSumHom Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (evalSumHom Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (evalSumHom Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (evalSumHom Empty.elim fun i => (t i : L))).Splits
  root : evalPolyAt Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def FrameSpecializationEstimate (d : ℕ) (growth4 : ℕ → ℕ) (countBound3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : FrameSpecialization Empty s (FrameVariableIndex d s S) S) (X b m : ℕ)
    (J : ℝ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L)
    (w : Nat.Primes → FinitePlace3 L) (β : Nat.Primes → S) (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → HasSmallPresentation X b 𝓜 → countBound3 b m * Real.log X ≤ J →
    SpecializationConditions 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, LiesAbovePrime (w q) q ∧
      (b < (q : ℕ) → ∀ i, isInertiaFixed (w q) (𝓜.value2 Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (normalizedOrder (w q) q (𝓜.value2 Empty.elim t ϑ (𝓜.twistedBlock (β q))) -
        𝓜.nonunitFrameIndicator Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.value2 Empty.elim t ϑ (𝓜.twistedBlock βi))‖ →
    Construction6.hasSmallHeightRelation (growth4 b) m J t

def charpolyCoefficients {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def HasSmallRelation2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small2 X κ H ∧ aeval t H = 0

structure SumProductState (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧
    ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  hDenom3 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  hEntries2 : ∀ i, (eqn i).Monic ∧ HasSmallCoefficientsAndDegree X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def SumProductState.leftCoordinates {X b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def ForAllSufficientlyLargeMonotoneBounds (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def SumProductStateReduction2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : SumProductState X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    HasSmallRelation2 X b S.leftCoordinates → Nonempty (SumProductState X (G b) s (r + 1) a)

def TerminalStateHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    SumProductState X b 0 d (charpolyCoefficients d x₀) → StatementData.ht x₀ < G b * Real.log X

def LeftCoordinateHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S : SumProductState X b s r (charpolyCoefficients d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ StatementData.ht x₀ →
    ∀ i, Height.logHeight₁ (S.leftCoordinates i) ≤ G b * StatementData.ht x₀

def SmallRelationOrFrameSpecialization (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S₀ : SumProductState X b s r (charpolyCoefficients d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    HasSmallRelation2 X (G b) S₀.leftCoordinates ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
      (S : Finset (Frame d s)) (𝓜 : FrameSpecialization Empty s (FrameVariableIndex d s S) S),
      HasSmallPresentation X (G b) 𝓜 ∧ SpecializationConditions 𝓜 (G b) S₀.leftCoordinates L ϑ ∧
          ForGenericSequence ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → OrbitIndex d, dependentJacobianDet ζ (fun i => σ i x₀) g H ≠ 0 →
        ∃ (β : S) (π : Equiv.Perm (Fin s)),
          (∀ a, 𝓜.value2 Empty.elim S₀.leftCoordinates ϑ (𝓜.fr β a) = (H (π a)).value2 ζ fun i => σ i x₀) ∧
          (𝓜.value2 Empty.elim S₀.leftCoordinates ϑ (𝓜.twistedBlock β) * dependentJacobianDet ζ (fun i => σ i x₀) g H) ^ 2 = 1

def SumProductStateAndRelationMonotonicity : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : SumProductState X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : SumProductState X' b' s r a, S'.leftCoordinates = S.leftCoordinates) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' →
    HasSmallRelation2 X κ t → HasSmallRelation2 X' κ' t

def recursiveHeightBound (G : ℕ → ℕ) (countBound3 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => countBound3 (G b) (2 * recursiveHeightBound G countBound3 s (G^[4] b)) +
      4 * recursiveHeightBound G countBound3 s (G^[4] b) + 2 * G (G b)

def initialHeightBound (G : ℕ → ℕ) (countBound3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  recursiveHeightBound G countBound3 d (d + 2 * n + 5)

def MainHeightBound : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (countBound3 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    SumProductStateReduction2 G → TerminalStateHeightBound G → LeftCoordinateHeightBound G →
        SmallRelationOrFrameSpecialization G → FrameSpecializationEstimate d G countBound3 →
    FrameProductFormulaBound → OrbitValueFixedByAutomorphism → SumProductStateAndRelationMonotonicity →
    ∀ n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (initialHeightBound G countBound3 d n)

end ArithBounds.Construction6
