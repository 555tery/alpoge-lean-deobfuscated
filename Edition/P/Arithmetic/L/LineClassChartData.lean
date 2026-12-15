/- Reading edition
Defines line selections with pivots and trace exponent indices, and chart data carrying
scaled class tables with validity conditions relating scales, pivot weights and a dual
pairing identity.
-/

module
public import P.Arithmetic.W.WeightedBasisAndChartTableData

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

def PluricanonicalIndex.four2 (g : ℕ) (hg : 2 ≤ g) : PluricanonicalIndex g := ⟨4, by simp only [Finset.mem_Icc]; omega⟩

abbrev WeightedBasisSetup.pivotBasisIndex (s : WeightedBasisSetup) (c : Fin (weightSpaceDimension s.σ.g 4)) : ExtendedBasisIndex s.σ.g :=
  .inl ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, c⟩

structure LineClassSelection (s : WeightedBasisSetup) (φ : Type) extends LineSelection s φ where
  pivot : Fin (weightSpaceDimension s.σ.g 4)
  line : φ → Fin (weightSpaceDimension s.σ.g 4) → s.LineIndex
  line_family_mem_cone : ∀ f l, line f l ∈ lines f
  to_exp_poly : φ → Fin (weightSpaceDimension s.σ.g 4) → ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount
  hIntIndicator : φ → Fin (weightSpaceDimension s.σ.g 4) → Fin (weightSpaceDimension s.σ.g 4) → ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount
  indicator_eq2 : ∀ f l c i, (hIntIndicator f l c i : ℕ) = to_exp_poly f l i + if i = s.pivotBasisIndex c then 1 else 0
  index : φ → Fin (weightSpaceDimension s.σ.g 4) → ℕ

structure LineClassChart (s : WeightedBasisSetup) (φ : Type) (R : Type) [CommRing R] where
  base : ChartBranchData s R
  classes : ScaledChartTables s φ R
  θ : φ → Fin (weightSpaceDimension s.σ.g 4) → R
  M : φ → Fin (weightSpaceDimension s.σ.g 4) → R

namespace LineClassChart

variable {s : WeightedBasisSetup} {φ R S : Type} [CommRing R] [CommRing S] (t : LineClassChart s φ R)

def filtrationRingMap (f : R →+* S) : LineClassChart s φ S where
  base := t.base.filtrationRingMap f
  classes := t.classes.filtrationRingMap f
  θ c i := f (t.θ c i)
  M c i := f (t.M c i)

structure Valid2 (c : LineClassSelection s φ) : Prop where
  base : t.base.Valid2
  classes : t.classes.Valid2 c.toLineSelection t.base
  scaleInrTrue : ∀ f, t.classes.scale f (.inr true) = 1
  thetaMulScale : ∀ f a, t.θ f a * t.classes.scale f (s.pivotBasisIndex a) = t.base.scale33 ^ (8 * c.ε f)
  weightRange : ∀ f (i : WeightedBasisIndex s.σ.g), 6 ≤ i.1.1 → i.1.1 ≤ 9 →
    t.classes.scale f (.inl i) = t.base.scale33 ^ (c.A * c.ε f)
  dual : ∀ f a, ∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.hIntIndicator f l a)).coeff (c.index f l) =
    if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.pivotBasisIndex a) else 0

def selectiveStack (c : LineClassSelection s φ) (f : φ) : Set R :=
  t.classes.selectiveStack c.toLineSelection t.base f ∪ Set.range (t.θ f) ∪ Set.range (t.M f)

def convolveMatrix (c : LineClassSelection s φ) (f : φ) : R := t.base.invU * t.base.scale33 ^ c.ε f

end LineClassChart

end ArithmeticCore.FrobeniusProjectiveFiltration
