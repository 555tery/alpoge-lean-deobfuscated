/- Reading edition
Shows that ring maps preserve polynomial size bounds for trace tables, chart data, and
arithmetic certificates when the target uses the trivial size function.
-/

module
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R S : Type} [CommRing R] [CommRing S] {ν : RingSize2 R} {n : ℕ} {s : WeightedBasisSetup} {ψ φ : Type}

theorem EquationTraceTable.PolynomialSizeBound.map_trivial_size {κ : Type} {N : ℕ} {t : EquationTraceTable κ N R} (h : t.PolynomialSizeBound ν n) (f : R →+* S) :
    (t.filtrationRingMap f).PolynomialSizeBound (trivialSize S) n :=
  ⟨fun c => (trivialSize_bivariate_map_le ν f (t.χ c)).trans (h.eqn c),
    fun γ => (trivialSize_poly_map_le ν f (t.τ γ)).trans (h.trace γ)⟩

theorem ChartBranchData.PolynomialSizeBound.map_trivial_size {t : ChartBranchData s R} (h : t.PolynomialSizeBound ν n) (f : R →+* S) :
    (t.filtrationRingMap f).PolynomialSizeBound (trivialSize S) n :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun η => (trivialSize_bivariate_map_le ν f (t.numer3 η)).trans (h.numer3 η),
    fun η => (trivialSize_poly_map_le ν f (t.denom η)).trans (h.denom η),
    fun η => (trivialSize_poly_map_le ν f (t.numerator4 η)).trans (h.numerator4 η), h.degree12⟩

theorem ScaledChartTables.PolynomialSizeBound.map_trivial_size {t : ScaledChartTables s φ R} (h : t.PolynomialSizeBound ν n) (f : R →+* S) :
    (t.filtrationRingMap f).PolynomialSizeBound (trivialSize S) n :=
  ⟨fun _ _ => Nat.zero_le _, fun c η => (h.table c η).map_trivial_size f⟩

theorem RationalEquationData.PolynomialSizeBound.map_trivial_size {t : RationalEquationData R} (h : t.PolynomialSizeBound ν n) (f : R →+* S) :
    (t.filtrationRingMap f).PolynomialSizeBound (trivialSize S) n :=
  ⟨(trivialSize_bivariate_map_le ν f t.num).trans h.num, (trivialSize_bivariate_map_le ν f t.den).trans h.den,
    (trivialSize_bivariate_map_le ν f t.leftPoly3).trans h.leftPoly3,
    (trivialSize_bivariate_map_le ν f t.rightPoly3).trans h.rightPoly3,
    (trivialSize_poly_map_le ν f t.n).trans h.poly, (trivialSize_poly_map_le ν f t.poly8).trans h.poly8,
    h.degree12, (trivialSize_poly_map_le ν f t.a).trans h.inverse, (trivialSize_bivariate_map_le ν f t.χ).trans h.eqn,
    Nat.zero_le _⟩

theorem LineClassChart.PolynomialSizeBound.map_trivial_size {t : LineClassChart s φ R} (h : t.PolynomialSizeBound ν n) (f : R →+* S) :
    (t.filtrationRingMap f).PolynomialSizeBound (trivialSize S) n :=
  ⟨h.base.map_trivial_size f, h.classes.map_trivial_size f, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem ChartPairTables.PolynomialSizeBound.map_trivial_size {t : ChartPairTables s ψ φ R} (h : t.PolynomialSizeBound ν n) (f : R →+* S) :
    (t.filtrationRingMap f).PolynomialSizeBound (trivialSize S) n :=
  ⟨h.base.map_trivial_size f, h.classes.map_trivial_size f, fun c => (h.pair c).map_trivial_size f,
    fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
