/- Reading edition
Defines admissible specializations, bounded derivations, local and global volumes, and the
growth and induction principles used to obtain arithmetic height bounds.
-/

module
public import P.Vojta.T.ThreeExceptionalHeightInequalities
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7
open StatementData NumberField MvPolynomial Module Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor)
open Fintype (card)

def InvMemOfValNeZero {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : Prop := ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def ContainsAlgebraicElementsOfSize (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : RationalPoint2 K F) : Prop :=
  ∀ f, AlgOfSize2 e y f → f ∈ z.A

structure GaussianRayAgreement : Type 1 extends DerivationFrame where
  γ : Type
  ι : Type
  [fintypeGamma : Fintype γ]
  [fintypeIota : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : RationalPoint2 K ℚ
  isLocal : InvMemOfValNeZero z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] GaussianRayAgreement.fintypeGamma GaussianRayAgreement.fintypeIota

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def mass2 (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace GaussianRayAgreement
variable (X : GaussianRayAgreement)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def Size2 (g : ℕ) : Prop := Sized2 g X.toDerivationFrame X.y X.c X.w

def CoordinateHeightBound (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i, ht (X.z.val (X.T i)) ≤ g * J

def SmallHeight (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def ExceptionalOrSmallAuxPolynomial (e : ℕ) (r : ℝ) : Prop := Exceptional2 e (X.z.val ∘ X.y) ∨ HasBoundedRelation e r (X.z.val ∘ X.T)

def StronglyAdmissible (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.Size2 g ∧ X.CoordinateHeightBound g J ∧ ∃ g' ≥ g, X.SmallHeight (G g') J ∧ ¬ X.ExceptionalOrSmallAuxPolynomial (G g) (J / (g' + 1))

def Admissible4 (g e : ℕ) (J : ℝ) : Prop := X.Size2 g ∧ X.CoordinateHeightBound g J ∧ X.SmallHeight e J ∧ ContainsAlgebraicElementsOfSize e X.y X.z

def RepresentsWithOpposite (g : ℕ) (Φ : Finset X.K) : Prop :=
  IsAdmissible8 g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def IndependentVerticalDerivations (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, AlgOfSize2 g X.y (v a (X.T i))

def InvolutiveVerticalDerivations (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.IndependentVerticalDerivations g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def admissibleTermAssignment (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → placeNorm w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

open Classical in
def localVolume (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  determinantValue (stageFactor w) fun f : Φ => if X.admissibleTermAssignment E w f then X.row v f else 0

def volume3 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.localVolume E Φ v w)

def symmetricTowerExcess (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.volume3 E Φ X.D - X.volume3 E Φ v

def HasBoundedRowTransform (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.admissibleTermAssignment E w f → ∀ a, placeNorm w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def HasSmallRowCombination (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k) ∧ placeNorm w (c k) ≤ bound (-Λ) w) ∧ logJacobianDet v f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def HasIndependentFirstIntegrals (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ (∀ k, AlgOfSize2 g X.y (t k)) ∧
    ∀ a k, v a (t k) = 0

structure Extension3 (X X' : GaussianRayAgreement) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize2 g X.y x → AlgOfSize2 g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def Extension3.RealizesRationalValues {X X' : GaussianRayAgreement} (ε : Extension3 X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K, (∀ x ∈ X'.κ, u x = 0) →
    (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def HasAdmissibleRationalExtension (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : GaussianRayAgreement) (ε : Extension3 X X') (g₁ : ℕ), ε.RealizesRationalValues ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.StronglyAdmissible G g₁ J
end GaussianRayAgreement

variable (G G' : ℕ → ℕ)

def AdmissibleSpecializationTransfer : Prop := ∀ (G G' : ℕ → ℕ) (X : GaussianRayAgreement) (g g₁ k : ℕ) (J : ℝ), Good G → g ≤ g₁ → g₁ ≤ G^[k] g →
  (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.StronglyAdmissible G' g J → X.StronglyAdmissible G g₁ J

def PlaceResidueProperties : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (J : ℝ), (X.StronglyAdmissible G g J → X.Admissible4 g g J) ∧
  (X.Admissible4 g (G g) J → ∀ f, AlgOfSize2 g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g * J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def RationalExtensionExistence : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.StronglyAdmissible G' g J → X.HasAdmissibleRationalExtension G ω g (G' g) J

def SmallCombinationOrRowTransform : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.Admissible4 g (G g) J → X.RepresentsWithOpposite g Φ → X.IndependentVerticalDerivations g v →
    X.HasSmallRowCombination E Φ v Λ ∨ X.HasBoundedRowTransform E Φ v (Λ + G g)

def TowerExcessComparison : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Admissible4 g (G g) J → X.RepresentsWithOpposite g Φ → X.RepresentsWithOpposite g Φ' → Φ ⊆ Φ' →
    X.IndependentVerticalDerivations g v → X.symmetricTowerExcess E Φ v ≤ X.symmetricTowerExcess E Φ' v + G g

def RankReductionOfSmallCombination : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.StronglyAdmissible G' g J → X.RepresentsWithOpposite g Φ → X.InvolutiveVerticalDerivations g v → -(g * J) ≤ Λ →
    X.HasSmallRowCombination E Φ v Λ → ∃ (X' : GaussianRayAgreement) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ g ≤ g₁ ∧ X'.StronglyAdmissible G g₁ J ∧ X'.RepresentsWithOpposite g₁ Φ' ∧ X'.InvolutiveVerticalDerivations g₁ v' ∧
        X.symmetricTowerExcess E Φ v + min Λ (r * Λ) ≤ X'.symmetricTowerExcess E Φ' v' + J / (g + 1)

def FirstIntegralCriterion : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Admissible4 g (G g) J → X.RepresentsWithOpposite g Φ → X.InvolutiveVerticalDerivations g v →
    (∀ Φ', X.RepresentsWithOpposite (G g) Φ' → Φ ⊆ Φ' → X.HasBoundedRowTransform E Φ' v (-(J / (g + 1)))) → X.HasIndependentFirstIntegrals (G g) v

def FirstIntegralHeightBound : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.StronglyAdmissible G g J → X.RepresentsWithOpposite g Φ → X.IndependentVerticalDerivations g v → X.HasIndependentFirstIntegrals g v →
    X.symmetricTowerExcess E Φ v ≤ mass2 E + J / (g + 1)

def SymmetricTowerExcessBoundBelowRank (n : ℕ) : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.StronglyAdmissible G g J → X.RepresentsWithOpposite g Φ → X.InvolutiveVerticalDerivations g v →
    X.symmetricTowerExcess E Φ v ≤ mass2 E + J / (g + 1)

def CoordinateRowTransformBound (q : ℕ → Prop) : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  q X.s → X.StronglyAdmissible G g J → X.RepresentsWithOpposite g Φ → X.HasBoundedRowTransform E Φ X.D (mass2 E + J / (g + 1))

def ExceptionalOfLargePlaceLogJacobianSum : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      IsTangentData ρ x v → G g ≤ ∑ l, ht (x l) → (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b → Exceptional2 (G g) (x ∘ .inl)

def TwoStageLift (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def diagonalIteratedJump (G : ℕ → ℕ) (b : ℕ) : ℕ := jump2^[4 * b + 8] G b

def elevenJumpBound (B importedBlockSize : ℕ → ℕ) : ℕ → ℕ := jump2^[9] (diagonalIteratedJump (jump2^[8] (importedBaseBound B importedBlockSize)))

def ResidueBoundsFromBoxEstimates : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → QuotientHeightBound G → PlaceResidueProperties G'
def SymmetricTowerExcessBoundInductionStep : Prop := AdmissibleSpecializationTransfer → ∀ n G G₁ H G', TwoStageLift G G₁ H G' → PlaceResidueProperties G → SmallCombinationOrRowTransform G → TowerExcessComparison G →
  FirstIntegralCriterion G → FirstIntegralHeightBound G → RankReductionOfSmallCombination G H → SymmetricTowerExcessBoundBelowRank G n → SymmetricTowerExcessBoundBelowRank G' (n + 1)
def CoordinateRowTransformBoundReduction : Prop := AdmissibleSpecializationTransfer → Assumptions2.DerivationBasisExpansion → ∀ n G G₁ H G', TwoStageLift G G₁ H G' → PlaceResidueProperties G →
  SmallCombinationOrRowTransform G → RankReductionOfSmallCombination G H → SymmetricTowerExcessBoundBelowRank G n → CoordinateRowTransformBound G' (· ≤ n)
def CoordinateRowTransformBoundOfIteratedJump : Prop := AdmissibleSpecializationTransfer → ∀ G, Good G → Good (diagonalIteratedJump G) ∧ (∀ b, G b ≤ diagonalIteratedJump G b) ∧
  ((∀ n, CoordinateRowTransformBound (jump2^[4 * n + 4] G) (· ≤ n)) → HoldsAbove (diagonalIteratedJump G) fun G' => CoordinateRowTransformBound G' fun _ => True)
def ImportedGrowthComputable : Prop := ∀ B importedBlockSize : ℕ → ℕ, Computable B → Computable importedBlockSize → Computable (elevenJumpBound B importedBlockSize)
def DiscriminantPairBoundOfPeriodBound : Prop := ∀ e C, chartBoundsStatement e C → SharpDiscriminantPairHeightBound

end ArithmeticCore.V.Main7
