/- Reading edition
Defines extended variable and relation index types, augmented points and relations c·X −
Y·W, variable weights, the degree bound 8k², and a discriminant-based balance constant.
-/

import P.NumberFields.N.NumberFieldWittVanishingReductions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination

abbrev ExtendedVariable (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev ExtendedRelation (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def extendedPoint4 (z : ι → R) (U V : Fin s → R) : ExtendedVariable ι s → R := Sum.elim z (Sum.elim U V)

def extendedRelations4 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : ExtendedRelation κ s →
    MvPolynomial (ExtendedVariable ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def extendedStageVariable (u : ℕ → ι) (s : ℕ) : ℕ → ExtendedVariable ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def extendedWeight2 (τ : ι → ℝ) : ExtendedVariable ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def extendedDegreeBound2 (k : ℕ) : ℕ := 8 * k ^ 2

def balanceConstant (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)

def IsBalancedAt {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, balanceConstant F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * balanceConstant F * c

def reindexWittCoordinates (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    CoordPolynomial K (fun _ : ι => n) →ₐ[K] CoordPolynomial K (fun _ : ι' => n) :=
  rename fun v : CoordIndex (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : CoordIndex (fun _ : ι' => n))

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
