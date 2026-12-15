/- Reading edition
Defines expressions in the first two Witt coordinates, weighted polynomial relations,
local order conditions, and the algebraic statements needed for the explicit abc
construction.
-/

import P.Arithmetic.W.WittPeriodVanishingSetup

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Defs
variable (p : ℕ) [Fact p.Prime]
def teichmullerSumCoeffOne : MvPolynomial (Fin 2) (PrimeFieldClosure p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (PrimeFieldClosure p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
def wittDeterminant (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
def wittForm (B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * wittDeterminant x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
def IsBalancedHomogeneousPair (B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
def weightedProductSpan {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (PrimeFieldClosure p) (CombinationSystem p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (PrimeFieldClosure p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weightAtMost p _ _ 1 D ⊓ weightAtMost p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs

abbrev RelationIndex3 (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
abbrev Constraint (r : ℕ) : Type := Fin 2 ⊕ RelationIndex3 r × Fin 5
namespace RelationIndex3
variable {r : ℕ} (f : RelationIndex3 r)
def eventual_base_mem : Fin 3 := f.elim (·.1) id
def shift : Bool := f.elim (·.2.1) fun _ => false
def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
def lossWeight : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
def constraintVariable (i : Fin 5) : MvPolynomial (Constraint r) ℤ := X (.inr (f, i))
def selectedLinearForm : MvPolynomial (Constraint r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.eventual_base_mem
def snd : MvPolynomial (Constraint r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.eventual_base_mem
def scaleParameter : MvPolynomial (Constraint r) ℤ := if f.shift then f.constraintVariable 3 else 1
def top : MvPolynomial (Constraint r) ℤ := if f.shift then f.constraintVariable 3 * f.selectedLinearForm - f.constraintVariable 4 * f.snd else f.selectedLinearForm
def constraintPolynomial : MvPolynomial (Constraint r) ℤ :=
  (f.constraintVariable 2 * f.top) ^ f.e - f.constraintVariable 0 ^ f.k * (f.constraintVariable 1 * (f.scaleParameter * f.snd)) ^ f.e
def tripleForm : Fin 6 → MvPolynomial (Constraint r) ℤ := ![f.selectedLinearForm, f.snd, f.top, f.constraintVariable 0, f.constraintVariable 1, f.constraintVariable 2]
def formWeight : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.lossWeight 0, f.lossWeight 1, f.lossWeight 2]
def lead : MvPolynomial (Constraint r) ℤ := f.scaleParameter ^ 2 * f.constraintVariable 2 ^ f.e * f.top ^ (f.e - 1)
def leadWeight : ℕ := (if f.shift then 14 else 0) + f.e * f.lossWeight 2 + (f.e - 1) * f.formWeight 2
def leadOrder (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
structure OrderConditions (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  auxiliary_structure_of_components : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end RelationIndex3
def lossWeight (r : ℕ) : Constraint r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.lossWeight x.2
def degreeBound14 (r : ℕ) : ℕ := 8 * (r + 1) ^ 3

def SecondWittCoordinateFormulas : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (teichmullerSumCoeffOne p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (x y : WittVector p S),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (teichmullerSumCoeffOne p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
def HomogeneousPairExistence : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (c : PrimeFieldClosure p), c ≠ 0 ∧
  (∀ i, IsBalancedHomogeneousPair (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * teichmullerSumCoeffOne p) ∧
  B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
def NonvanishingInvariantWittForms : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (PrimeFieldClosure p),
  (∀ i v, IsBalancedHomogeneousPair (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (a b : WittVector p S) i v,
    wittForm (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = wittForm (B i 0) (A i 0) a b) ∧
  ∀ a b : ResidueClosureWittVectors p, IsUnit (a * b * (a + b)) → ∃ i, wittForm (B i 0) (A i 0) a b ≠ 0
def PowerExpansionFromWeightedSpan : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : CombinationSystem p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → frobeniusSymbol p 2 Λ * P ∈ weightAtMost p _ _ 1 D →
  frobeniusSymbol p 2 Λ * P ∈ weightedProductSpan p w g m o D E V ⊔ truncatedRelationSpace p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  InWeightedSpanModuloRelations p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
def WittFormWeightedSpanBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : RelationIndex3 r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)), p ≠ 2 → f.e < p → IsBalancedHomogeneousPair B A → (∀ v, f.OrderConditions (o v) (G v)) →
  wittForm B A (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 3 ∧
  frobeniusSymbol p 2 f.lead * wittForm B A (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (degreeBound14 r) ⊓
    (weightedProductSpan p (lossWeight r) f.tripleForm f.formWeight o (degreeBound14 r) (f.leadWeight + 5 / 2 + 1 / (2 * p))
      (fun v => f.leadOrder (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ truncatedRelationSpace p 2 (degreeBound14 r) RelationIndex3.constraintPolynomial)
def ConstraintPolynomialBounds : Prop := ∀ (r T k : ℕ) (f : RelationIndex3 r), 0 < T → 50 * T * degreeBound14 r ≤ k →
  (∀ l, 0 < lossWeight r l ∧ lossWeight r l ≤ k) ∧ (∃ D, BoundedWeightedHomogeneous k (lossWeight r) f.constraintPolynomial D) ∧
  BoundedWeightedHomogeneous k (lossWeight r) (f.lead ^ T) (T * f.leadWeight) ∧
  (∀ s, (f.tripleForm s).totalDegree ≤ 2 ∧ (f.tripleForm s).IsWeightedHomogeneous (lossWeight r) (f.formWeight s)) ∧
  ∀ ψ : Fin 6 → Fin (T * degreeBound14 r + 1),
    BoundedWeightedHomogeneous k (lossWeight r) (∏ s, f.tripleForm s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.formWeight s)

def HomogeneousPairsFromWittFormulas : Prop := SecondWittCoordinateFormulas → HomogeneousPairExistence
def InvariantFormsOfGrowthAndDivisibility : Prop := SecondWittCoordinateFormulas → HomogeneousPairExistence → NonvanishingInvariantWittForms
def SymbolBoundsImplication : Prop := SecondWittCoordinateFormulas → WittFormWeightedSpanBound

end ArithmeticCore.Flat.ExplicitAbc
