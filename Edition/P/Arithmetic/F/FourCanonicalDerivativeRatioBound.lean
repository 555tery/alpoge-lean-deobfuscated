/- Reading edition
Expresses the ratio of derivatives of two chart coordinates as a bounded rational
expression in the coordinates of a four-canonical chart.
-/

module
public import P.Arithmetic.F.FourCanonicalChartTransitionBounds
public import P.Arithmetic.B.BoundedRationalExpressionClosure
public import P.Arithmetic.D.DerivativeOfBoundedRationalExpressions

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace Datum3

variable {g d c : ℕ} {X : Datum3 g d} {J : ℝ} {e : Fin (gridDimension g d) → X.K}
  {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : Good G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.IsHeightBoundedBasis J e)
  (hE : X.IsFourCanonicalChart e la E)
include hG hg hgb hd hc he hE

theorem IsFourCanonicalChart.has_bounded_derivative_ratio {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (gridDimension g d) → Fin (c' + 1)) :
    HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 100] b)
      (derivativeWrt X.F X.x (chartX (evalLinearTriple e la')) / derivativeWrt X.F X.x (chartX (evalLinearTriple e la))) := by
  have hSpecialized := hG.up (hE.lower_bound_projectiveStarNorm_hat_sq hG hg hgb hd hc he) (show i + 30 ≤ i + 74 by omega)
  exact hE.plane_model.bounded_expr_derivative hG hSpecialized (derivativeWrt X.F X.x)
    (hE.bounded_chart_x hG hg hgb hd hc he hc' la')

end Datum3

end ArithmeticCore.FrobeniusProjectiveFiltration
