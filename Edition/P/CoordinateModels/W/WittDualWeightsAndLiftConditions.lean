/- Reading edition
Defines reciprocal coordinate weights, graded coefficient spaces and conditions relating
multiplicative Witt evaluations, bounded dual spaces and lifts with prescribed leading
terms.
-/

module
public import P.CoordinateModels.W.WeightedWittCoordinatePolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def slotLengths (dep : ι → ℕ) : CoordIndex dep → ℕ := fun β => β.1.2 + 1

def dualIndexWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def affineHeight2 (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def dualWeightLE (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | dualIndexWeight p ω a ≤ γ}
def dualWeightLT (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | dualIndexWeight p ω a < γ}
def dualWeightGE (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | γ ≤ dualIndexWeight p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : WittMultiIndex dep →₀ E) (ε : CoordinateFamily p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure IsWittRepresentation (t : WittMultiIndex dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : CoordinateFamily p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def gradedPiece (t : WittMultiIndex dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (slotDegree p I) ∧ x = t I}

variable (p K) in
def scaledGradedPiece (D : ℕ) (t : WittMultiIndex (slotLengths dep) →₀ E) (s : WittMultiIndex dep) : Submodule K E :=
  gradedPiece p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure WittDualityData [Fintype ι] (π : ∀ N : ℝ, CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N) (e : (ι →
    ℤ) → CoordPolynomial K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = dualWeightGE p dep K 1 N
  aeval_sum_eq_zero_iff_coeffs_eq_zero : ∀ z, constantCoeff (e z) = 1
  projMap2 : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((dualWeightLE p dep K (indicatorWeight2 T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      truncatedAnnihilator p dep K N (translatedWeightAbove dep K (integerWittPoint p K z) (indicatorWeight2 T) θ)
  eventually_low_gap_top : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (dualWeightGE p dep K τ γ).map (π N) = truncatedAnnihilator p dep K N (weightBelow p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : WittMultiIndex (slotLengths dep) →₀ E) (e : (ι → ℤ) → CoordPolynomial K dep)
    (ϱ : CoordPolynomial K dep →ₐ[K] E) (ν : CoordIndex dep → E) : Prop where
  center_mem : ∀ β, ν β ∈ scaledGradedPiece p K D t (Finsupp.single β 1)
  lead : ∀ a : WittMultiIndex dep, ∀ L : List (CoordIndex dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : WittMultiIndex dep | (∀ l, dualIndexWeight p (indicatorWeight2 {l}) s =
          dualIndexWeight p (indicatorWeight2 {l}) a) ∧ affineHeight2 p a < affineHeight2 p s},
          scaledGradedPiece p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ gradedPiece p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (integerWittPoint p K fun β : CoordIndex dep => z β.1.1) * J ∈
      gradedPiece p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : CoordIndex dep, ∃ J ∈ gradedPiece p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (integerWittPoint p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end AuxiliaryTheory.CoordinateModels.WittPolynomials
