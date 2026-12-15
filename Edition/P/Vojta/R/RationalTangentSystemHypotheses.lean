/- Reading edition
Packages a rational polynomial system with constants and an embedding, defines its size,
height, tangent vectors and four-point hypotheses, and states bounded tangent generator
conditions leading to small-height polynomial relations.
-/

module
public import P.Vojta.Q.QuantitativeEliminationInterfaces
public import P.Arithmetic.T.TangentHeightGapStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial StatementData ArithmeticCore.V.Vojta ArithmeticCore.One
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)

structure RationalPolynomialData (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] RationalPolynomialData.fintype

namespace RationalPolynomialData
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalPolynomialData σ r)

def Size2 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded2 g (𝓛.R i)) ∧ ∀ i, Bounded2 g (𝓛.ρ i)

def height2 : ℝ := 1 + ∑ k, ht (𝓛.c k)

def IsTangentVectorAt (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, evaluationHom2 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure FieldInequalityAt (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evaluationHom2 𝓛.c x (𝓛.ρ i) = 0
  isGood2 : aeval x (jacobian5 fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : IsRegularSystemAt (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.IsTangentVectorAt x (V i)
  A_inl : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  hSolutions2 : ∀ k, 𝓛.IsTangentVectorAt x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evaluationHom2 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def MatchedGenerated {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.IsTangentVectorAt x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, placeNorm w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def HasBoundedMatchedGenerators (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) ∧ 𝓛.MatchedGenerated x A ν Λ
end RationalPolynomialData

variable (a : ℕ) (G : ℕ → ℕ)

def TangentHeightAuxiliaryBound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : RationalPolynomialData σ r) (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Size2 g → 𝓛.FieldInequalityAt x V A → 𝓛.HasBoundedMatchedGenerators x A g Λ →
  (Q + 2) ^ G g * (𝓛.height2 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J → HasHeightGap x V (J / k) →
    HasBoundedRelation (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def AuxiliaryOrTangentAlternative (Y : ℕ → ℕ) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : RationalPolynomialData σ r) (g : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a → (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.Size2 g →
  𝓛.FieldInequalityAt x V A → Exceptional2 (Y g) (x ∘ .inl) ∨ (HasBoundedRelation (G g) (Y g * 𝓛.height2) fun i => x (.inl (𝓛.e i))) ∨
    𝓛.HasBoundedMatchedGenerators x A (G g) (Y g * 𝓛.height2)

end ArithmeticCore.V.FourPointHypotheses
