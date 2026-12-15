/- Reading edition
Sets up an ultraproduct of number field values with height growth J, place absolute
values, scaled embeddings with transcendence bases and dual derivations, local volumes,
volume excess, and the main statements relating them.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria
open NumberField Module StatementData Filter Matrix

structure BoundedUltraproduct (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

attribute [instance] BoundedUltraproduct.field BoundedUltraproduct.charZero

def BoundedUltraproduct.SmallHeight {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : BoundedUltraproduct U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def placeNorm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure ProductCompatibility : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : BoundedUltraproduct U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure ScaledEmbedding (𝒮 : ProductCompatibility) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.SmallHeight (ι x)
  jet_block_map_eq_top : ∀ y, 𝒮.𝔸.SmallHeight y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] ScaledEmbedding.field ScaledEmbedding.charZero

namespace ScaledEmbedding
variable {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮)

def RepresentsWithOpposite (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def admissibleTermAssignment (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → placeNorm w (𝒮.𝔸.val i (X.ι f)) = 1

def logDerivVector {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def localVolume {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)},
    placeNorm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def volume3 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.localVolume Φ m i w)) / 𝒮.J i) 𝒮.U

def EventualCoordinatePlaceBound {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.admissibleTermAssignment i w f →
    placeNorm w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def HasBoundedRowTransform {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.EventualCoordinatePlaceBound Φ (fun f => e *ᵥ X.logDerivVector v f) a μ

def IndependentVerticalDerivations {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def InvolutiveVerticalDerivations {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.IndependentVerticalDerivations v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def symmetricTowerExcess {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.volume3 Φ (X.logDerivVector X.D) - X.volume3 Φ (X.logDerivVector v)

def HasIndependentFirstIntegrals {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end ScaledEmbedding

def BoundedUltraproductExists : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (BoundedUltraproduct U J F)

def ScaledEmbeddingsExist : Prop := ∀ 𝒮 : ProductCompatibility, (∀ y : Finset 𝒮.𝔸.L, ∃ X : ScaledEmbedding 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.SmallHeight x} ∪ y)) ∧ ∀ X : ScaledEmbedding 𝒮, X.InvolutiveVerticalDerivations X.D

open Classical in
def JacobianDefectAsymptotics : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (B : Type)
    [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, logJacobianDet X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, placeNorm w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def TowerExcessComparison : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ Φ' : Finset X.K)
    (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.RepresentsWithOpposite Φ → X.RepresentsWithOpposite Φ' → Φ ⊆ Φ' → X.IndependentVerticalDerivations v →
      X.symmetricTowerExcess Φ v ≤ X.symmetricTowerExcess Φ' v

def FirstIntegralCriterion : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.RepresentsWithOpposite Φ → X.InvolutiveVerticalDerivations v →
    (∀ Φ', X.RepresentsWithOpposite Φ' → Φ ⊆ Φ' → X.HasBoundedRowTransform Φ' v (-lam)) → X.HasIndependentFirstIntegrals v

def FirstIntegralHeightBound : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K)
    (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.RepresentsWithOpposite Φ → X.IndependentVerticalDerivations v → X.HasIndependentFirstIntegrals v → X.symmetricTowerExcess Φ v ≤ 𝒮.η

def CoordinateRowTransformBound : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K),
    X.RepresentsWithOpposite Φ →
  ∀ ε > (0 : ℝ), X.HasBoundedRowTransform Φ X.D (𝒮.η + ε)

def JacobianDefectAsymptoticsStep : Prop := DualDerivationsExist → TransferCertificate {1} → JacobianDefectAsymptotics

end ArithmeticCore.V.AbcCriteria
