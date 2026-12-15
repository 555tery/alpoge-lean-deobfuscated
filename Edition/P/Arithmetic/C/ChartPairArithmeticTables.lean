/- Reading edition
Defines chart pair selections, polynomial arithmetic data, and scaled tables with
compatibility conditions governing coordinate fractions, derivatives, branch differences,
and selected coefficients.
-/

module
public import P.Arithmetic.W.WeightedBasisAndChartTableData

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

def PluricanonicalIndex.fourfoldDegree (g : ℕ) (hg : 2 ≤ g) : PluricanonicalIndex g := ⟨4 * (8 * g - 8), by simp only [Finset.mem_Icc]; omega⟩

structure ChartPairSelection (s : WeightedBasisSetup) (ψ φ : Type) extends LineSelection s φ where
  pivot : Fin (weightSpaceDimension s.σ.g (4 * (8 * s.σ.g - 8)))
  first : ψ → s.σ.Γ
  second : ψ → s.σ.Γ
  power : ℕ
  power_pos : 0 < power
  vertices : φ → Set (IndexQuadruple (Fin s.β.r))
  root : Fin s.β.r
  pairModel_property : ∀ f, Difference.ShiftChainCondition (vertices f) Finset.univ root
  ne_of_mem : ∀ f, ∀ q ∈ vertices f, q.2.2.1 ≠ q.2.2.2
  vertexMemLines : ∀ f v, IsAdmissibleMarkedSet (vertices f) v → .inr v ∈ lines f
  raise : φ → Fin s.β.r → Fin s.β.r → ℕ
  lower : φ → Fin s.β.r → Fin s.β.r → ℕ

abbrev ChartPairSelection.pivotIndex2 {s : WeightedBasisSetup} {ψ φ : Type} (c : ChartPairSelection s ψ φ) : WeightedBasisIndex s.σ.g :=
  ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, c.pivot⟩

structure RationalEquationData (R : Type) [CommRing R] where
  num : R[X][Y]
  den : R[X][Y]
  leftPoly3 : R[X][Y]
  rightPoly3 : R[X][Y]
  n : R[X]
  poly8 : R[X]
  degree12 : ℕ
  a : R[X]
  χ : R[X][Y]
  lcInv : R

namespace RationalEquationData

variable {R S : Type} [CommRing R] [CommRing S] (P : RationalEquationData R)

def filtrationRingMap (f : R →+* S) : RationalEquationData S where
  num := P.num.map (mapRingHom f)
  den := P.den.map (mapRingHom f)
  leftPoly3 := P.leftPoly3.map (mapRingHom f)
  rightPoly3 := P.rightPoly3.map (mapRingHom f)
  n := P.n.map f
  poly8 := P.poly8.map f
  degree12 := P.degree12
  a := P.a.map f
  χ := P.χ.map (mapRingHom f)
  lcInv := f P.lcInv

def normalizedConstantCoeff : R[X] := C P.lcInv * P.χ.coeff 0

variable {s : WeightedBasisSetup} (b : ChartBranchData s R) (A B : s.σ.Γ) (e : ℕ)

structure Valid2 : Prop where
  fraction : b.equation2 A ∣ b.chartNumerator A (s.σ.s B 1) * P.den - b.chartNumerator A (s.σ.s B 0) * P.num
  nonzero : MulCoeffOne P.degree12 P.poly8 P.n
  polar : b.equation2 A ∣ derivative (b.equation2 A) ^ s.σ.chartDegree2 * P.leftPoly3 - C P.n
  wronskian : b.equation2 A ∣
    weightedCurveOperator (b.equation2 A) P.den P.num * P.rightPoly3 - C (P.n * P.normalizedConstantCoeff ^ e)
  equation3 : MonicOfDegree s.σ.chartDegree2 P.χ
  coeffDegreeBound : ∀ j, (P.χ.coeff j).natDegree ≤ (s.σ.chartDegree2 - j) * s.σ.chartDegree2
  eqn : b.equation2 A ∣ ∑ j ∈ Finset.range (s.σ.chartDegree2 + 1), C (P.χ.coeff j) *
    (b.chartNumerator A (s.σ.s B 0) * s.σ.homogenizedDerivative b.equation2 (b.chartNumerator A) B) ^ j *
      b.chartNumerator A (s.σ.s A 0) ^ (s.σ.chartDegree2 * (s.σ.chartDegree2 - j))
  chartCoeff2 : MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2) P.normalizedConstantCoeff
  hCoeffDvd2 : P.normalizedConstantCoeff ^ e ∣ 1 - P.a * P.n

def selectiveStack : Set R :=
  insert b.U (bivariateCoeffSet (b.equation2 A) ∪ bivariateCoeffSet P.num ∪ bivariateCoeffSet P.den ∪ bivariateCoeffSet P.leftPoly3 ∪
    bivariateCoeffSet P.rightPoly3 ∪ coeffRange P.n ∪ coeffRange P.a ∪ coeffRange (P.normalizedConstantCoeff ^ e) ∪
      ⋃ i, bivariateCoeffSet (b.chartNumerator A (s.basis i) %ₘ b.equation2 A))

end RationalEquationData

structure ChartPairTables (s : WeightedBasisSetup) (ψ φ : Type) (R : Type) [CommRing R] where
  base : ChartBranchData s R
  classes : ScaledChartTables s φ R
  pair : ψ → RationalEquationData R
  part : φ → Fin s.β.r → Fin s.β.r → R
  complement2 : φ → Fin s.β.r → Fin s.β.r → R

namespace ChartPairTables

variable {s : WeightedBasisSetup} {ψ φ R S : Type} [CommRing R] [CommRing S] (t : ChartPairTables s ψ φ R)

def filtrationRingMap (f : R →+* S) : ChartPairTables s ψ φ S where
  base := t.base.filtrationRingMap f
  classes := t.classes.filtrationRingMap f
  pair c := (t.pair c).filtrationRingMap f
  part c i j := f (t.part c i j)
  complement2 c i j := f (t.complement2 c i j)

variable (c : ChartPairSelection s ψ φ)

def small (f : φ) : R := if c.ε f = 0 then t.base.U else t.base.invU

def large (f : φ) : R := if c.ε f = 0 then t.base.invU else t.base.U

structure Valid2 : Prop where
  base : t.base.Valid2
  classes : t.classes.Valid2 c.toLineSelection t.base
  pair : ∀ f, (t.pair f).Valid2 t.base (c.first f) (c.second f) c.power
  reduce_unit_pivot_row : ∀ f, t.classes.scale f (.inl c.pivotIndex2) = t.base.q ^ (8 * (8 * s.σ.g - 8) * c.ε f)
  weightRange : ∀ f (i : WeightedBasisIndex s.σ.g), 4 * (8 * s.σ.g - 8) < i.1.1 →
    t.classes.scale f (.inl i) = t.base.scale33 ^ (c.A * c.ε f)
  part : ∀ f i j, i ≠ j → (t.base.value2 j - t.base.value2 i) * t.small c f ^ c.raise f i j =
    t.small c f ^ c.lower f i j * t.part f i j
  complement2 : ∀ f i j, i ≠ j → t.part f i j * t.complement2 f i j = t.small c f

def selectiveStack : ψ ⊕ φ → Set R
  | .inl f => (t.pair f).selectiveStack t.base (c.first f) c.power
  | .inr f => insert (t.small c f) (t.classes.selectiveStack c.toLineSelection t.base f ∪ t.base.ratio_const_of_sq_eq '' c.vertices f ∪
      Set.range (fun ij : Fin s.β.r × Fin s.β.r => t.part f ij.1 ij.2) ∪
      Set.range fun ij : Fin s.β.r × Fin s.β.r => t.complement2 f ij.1 ij.2)

def convolveMatrix : ψ ⊕ φ → R
  | .inl _ => t.base.invU
  | .inr f => t.large c f * t.base.scale33 ^ c.ε f

end ChartPairTables

end ArithmeticCore.FrobeniusProjectiveFiltration
