/- Reading edition
Establishes degree and monicity properties of chart and branch polynomials and proves that
chart identities, independence certificates and branch conditions persist under ring
homomorphisms.
-/

module
public import P.Arithmetic.W.WeightedChartAndBranchEquations
public import P.Arithmetic.T.TotalDegreeAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {ι : Type} {σ : RectangleRepresentation} {R S : Type} [CommRing R] [CommRing S]

namespace RectangleRepresentation

theorem eight_le_chartDegree (σ : RectangleRepresentation) : 8 ≤ σ.chartDegree2 := by
  have := σ.two_le
  unfold chartDegree2
  omega

theorem equation_monic (x : σ.ChartParameterIndex → R) (c : σ.Γ) : (equation2 x c).Monic :=
  monic_bivariate_of_coeffs_monic _

theorem natDegree_equation [Nontrivial R] (x : σ.ChartParameterIndex → R) (c : σ.Γ) :
    (equation2 x c).natDegree = σ.chartDegree2 :=
  nat_degree_monic_bivariate_of_coeffs _

theorem totalDegreeLE_equation (x : σ.ChartParameterIndex → R) (c : σ.Γ) : TotalDegreeLE σ.chartDegree2 (equation2 x c) :=
  total_degree_le_monic_of_coeffs _

theorem totalDegreeLE_coordinateNumerator (x : σ.ChartParameterIndex → R) (c : σ.Γ) (s : σ.coefficientSpace) :
    TotalDegreeLE (σ.wt s * σ.chartDegree2 ^ 2) (chartNumerator x c s) :=
  total_degree_le_bivariate_of_coeffs _

theorem equation_map2 (f : R →+* S) (x : σ.ChartParameterIndex → R) (c : σ.Γ) :
    equation2 (fun l => f (x l)) c = (equation2 x c).map (mapRingHom f) :=
  monic_bivariate_of_coeffs_map f _

theorem coordinateNumerator_map (f : R →+* S) (x : σ.ChartParameterIndex → R) (c : σ.Γ) (s : σ.coefficientSpace) :
    chartNumerator (fun l => f (x l)) c s = (chartNumerator x c s).map (mapRingHom f) :=
  bivariate_of_coeffs_map f _

theorem chartHomogenization_map (f : R →+* S) (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) (d : ℕ) (q : R[X][Y]) :
    σ.evalHomogenizedNumerator (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) =
      (σ.evalHomogenizedNumerator N c d q).map (mapRingHom f) :=
  homogeneous_eval_map_coeffs f d q _ _ _

theorem homogenizedDerivative_map (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) :
    σ.homogenizedDerivative (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.homogenizedDerivative G N c).map (mapRingHom f) := by
  rw [homogenizedDerivative, homogenizedDerivative, derivative_map, chartHomogenization_map]

theorem chartTransitionOperator_map (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) :
    σ.chartTransitionOperator (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.chartTransitionOperator G N c).map (mapRingHom f) :=
  weightedCurveOperator_map f _ _ _

theorem equation_natural2 (j : σ.ChartParameterIndex → ι) (c : σ.Γ) : IsNaturalBivariatePolynomial fun _ _ x =>
    equation2 (fun l => x (j l)) c :=
  fun _ _ _ _ f x => equation_map2 f (fun l => x (j l)) c

theorem coordinateNumerator_natural2 (j : σ.ChartParameterIndex → ι) (c : σ.Γ) (s : σ.coefficientSpace) :
    IsNaturalBivariatePolynomial fun _ _ x => chartNumerator (fun l => x (j l)) c s :=
  fun _ _ _ _ f x => coordinateNumerator_map f (fun l => x (j l)) c s

theorem chartHomogenization_natural {E : BivariateExpression ι} {N : σ.coefficientSpace →
    BivariateExpression ι} (hN : ∀ s, IsNaturalBivariatePolynomial (N s))
    (hE : IsNaturalBivariatePolynomial E) (c : σ.Γ) (d : ℕ) : IsNaturalBivariatePolynomial fun R _ x =>
        σ.evalHomogenizedNumerator (fun s => N s R x) c d (E R x) :=
  IsNaturalBivariatePolynomial.homogeneousEval4 hE (hN _) (hN _) (hN _) d

theorem homogenizedDerivative_natural {G : σ.Γ → BivariateExpression ι} {N : σ.coefficientSpace →
    BivariateExpression ι} (hG : ∀ c, IsNaturalBivariatePolynomial (G c))
    (hN : ∀ s, IsNaturalBivariatePolynomial (N s)) (c : σ.Γ) :
    IsNaturalBivariatePolynomial fun R _ x => σ.homogenizedDerivative (fun c => G c R x) (fun s => N s R x) c :=
  chartHomogenization_natural hN (hG c).derivative2 c _

theorem chartTransitionOperator_natural {G : σ.Γ → BivariateExpression ι} {N : σ.coefficientSpace →
    BivariateExpression ι} (hG : ∀ c, IsNaturalBivariatePolynomial (G c))
    (hN : ∀ s, IsNaturalBivariatePolynomial (N s)) (c : σ.Γ) :
    IsNaturalBivariatePolynomial fun R _ x => σ.chartTransitionOperator (fun c => G c R x) (fun s => N s R x) c :=
  (hG _).weightedCurveOperator (hN _) (hN _)

theorem core_closed (j : σ.ChartParameterIndex → ι) : IsDefinedByPolynomialIdeal fun _ _ x => Core fun l => x (j l) := by
  have hG : ∀ c, IsNaturalBivariatePolynomial fun _ _ x => equation2 (fun l => x (j l)) c := equation_natural2 j
  have hN : ∀ s, IsNaturalBivariatePolynomial fun _ _ x => baseNumerator (fun l => x (j l)) s := fun s =>
      coordinateNumerator_natural2 j _ s
  have hm : ∀ c (R : Type) [CommRing R] (x : ι → R), (equation2 (fun l => x (j l)) c).Monic :=
    fun c _ _ _ => equation_monic _ c
  have mem_closure_int := homogenizedDerivative_natural hG hN
  have hwr := chartTransitionOperator_natural hG hN
  have irred := IsDefinedByPolynomialIdeal.forall' fun c => IsDefinedByPolynomialIdeal.coefficient_pairing (fun a q =>
      j (.irred c a q)) fun a =>
    ((hG c).weightedCurveOperator (hG c).derivative2 (IsNaturalBivariatePolynomial.bivariateMonomial _ a)).modByMonic2 (hG c) (hm c)
  have unit := IsDefinedByPolynomialIdeal.forall' fun c => IsDefinedByPolynomialIdeal.dvd_of_monic (hG c)
    (((coordinateNumerator_natural2 j c (σ.s c 0)).mul (IsNaturalBivariatePolynomial.bivariateOfCoeffs2 fun q => j (.unit c q))).sub2
      ((hG c).derivative2.pow (4 * σ.chartDegree2 + 1))) (hm c)
  have nonzero := IsDefinedByPolynomialIdeal.forall' fun c => IsDefinedByPolynomialIdeal.coefficient_pairing (α :=
      Unit) (fun _ q => j (.nonzero c q)) fun _ =>
    ((hN (σ.s c 0)).mul (mem_closure_int c)).modByMonic2 (hG σ.baseChart) (hm σ.baseChart)
  have hDividesDiff := IsDefinedByPolynomialIdeal.dvd_of_monic (hG σ.baseChart)
    ((hN (σ.s σ.baseChart 1)).sub2 (IsNaturalBivariatePolynomial.inner_variable.mul (hN (σ.s σ.baseChart 0)))) (hm σ.baseChart)
  have scaledFamily := IsDefinedByPolynomialIdeal.dvd_of_monic (hG σ.baseChart)
    ((hN (σ.s σ.baseChart 2)).sub2 (IsNaturalBivariatePolynomial.outer_variable.mul (hN (σ.s σ.baseChart 0)))) (hm σ.baseChart)
  have eqn := IsDefinedByPolynomialIdeal.forall' fun c =>
    IsDefinedByPolynomialIdeal.dvd_of_monic (hG σ.baseChart) (chartHomogenization_natural hN (hG c) c σ.chartDegree2) (hm σ.baseChart)
  have transition := IsDefinedByPolynomialIdeal.forall' fun c => IsDefinedByPolynomialIdeal.forall' fun s =>
      IsDefinedByPolynomialIdeal.dvd_of_monic (hG σ.baseChart)
    (((hN s).mul ((((hN (σ.s c 0)).pow (σ.chartDegree2 + 2)).mul ((mem_closure_int c).pow σ.chartDegree2)).pow (σ.wt s))).sub2
      ((chartHomogenization_natural hN (coordinateNumerator_natural2 j c s) c (σ.wt s * σ.chartDegree2 ^ 2)).mul
        (((hwr c).mul ((hG σ.baseChart).derivative2.pow (σ.chartDegree2 - 1))).pow (σ.wt s))))
    (hm σ.baseChart)
  have cover := IsDefinedByPolynomialIdeal.forall' fun b => IsDefinedByPolynomialIdeal.forall' fun i =>
      IsDefinedByPolynomialIdeal.dvd_of_monic (hG σ.baseChart)
    (((hN (σ.s (σ.base b) i)).pow (4 * σ.chartDegree2 + 1)).sub2 (IsNaturalBivariatePolynomial.sum2 Finset.univ fun b' _ =>
      (chartHomogenization_natural hN (IsNaturalBivariatePolynomial.bivariateOfCoeffs2 fun q => j (.cover b i b' q)) (σ.base b')
        (3 * σ.chartDegree2 + 1)).mul ((hN (σ.s (σ.base b') 0)).mul (mem_closure_int (σ.base b')))))
    (hm σ.baseChart)
  have inf := IsDefinedByPolynomialIdeal.dvd_of_monic (hG σ.baseChart) (((hN (σ.s (σ.base 1) 0)).pow 19).sub2
    (((hN (σ.inf 0)).mul ((hN (σ.s σ.baseChart 0)).pow 9)).add
      ((hN (σ.inf 1)).mul (((hN (σ.s σ.baseChart 0)).pow 8).mul
        ((hG σ.baseChart).derivative2.pow (4 * σ.chartDegree2)))))) (hm σ.baseChart)
  refine (irred.and6 (unit.and6 (nonzero.and6 (hDividesDiff.and6 (scaledFamily.and6 (eqn.and6 (transition.and6
    (cover.and6 inf)))))))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth⟩⟩

theorem independence_closed {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.coefficientSpace) (j : σ.ChartParameterIndex → ι)
    (l : α → BivariateCoeffIndex d → ι) : IsDefinedByPolynomialIdeal fun _ _ x => IsNumeratorRemainderDual (fun v =>
        x (j v)) f fun a q => x (l a q) :=
  IsDefinedByPolynomialIdeal.coefficient_pairing l fun a =>
    (coordinateNumerator_natural2 j _ (f a)).modByMonic2 (equation_natural2 j _) fun _ _ _ => equation_monic _ _

theorem Core.map {x : σ.ChartParameterIndex → R} (h : Core x) (f : R →+* S) : Core fun l => f (x l) :=
  (core_closed (ι := σ.ChartParameterIndex) id).map f h

theorem IsNumeratorRemainderDual.map {α : Type} [DecidableEq α] {d : ℕ} {x : σ.ChartParameterIndex → R} {e : α → σ.coefficientSpace}
    {L : α → BivariateCoeffIndex d → R} (h : IsNumeratorRemainderDual x e L) (f : R →+* S) :
    IsNumeratorRemainderDual (fun l => f (x l)) e fun a q => f (L a q) :=
  (independence_closed (ι := σ.ChartParameterIndex ⊕ α × BivariateCoeffIndex d) e Sum.inl fun a q => Sum.inr (a, q)).map f
    (x := Sum.elim x fun p => L p.1 p.2) h

end RectangleRepresentation

namespace BranchSetup

variable {β : BranchSetup σ}

private theorem degree_branch_lower_terms_lt (y : β.BranchParameterIndex → R) :
    (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
  simp only [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem branchPolynomial_monic (y : β.BranchParameterIndex → R) : (branchPolynomial y).Monic := by
  nontriviality R
  refine (monic_X_pow β.d).add_of_left ?_
  rw [degree_X_pow]
  exact degree_branch_lower_terms_lt y

theorem natDegree_branchPolynomial [Nontrivial R] (y : β.BranchParameterIndex → R) : (branchPolynomial y).natDegree = β.d := by
  rw [branchPolynomial, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_branch_lower_terms_lt y

theorem branchPolynomial_map (f : R →+* S) (y : β.BranchParameterIndex → R) :
    branchPolynomial (fun l => f (y l)) = (branchPolynomial y).map f := by
  simp only [branchPolynomial, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, map_monomial]

theorem branchPolynomial_natural (j : β.BranchParameterIndex → ι) : IsNaturalBivariatePolynomial fun _ _ x =>
    C (branchPolynomial fun l => x (j l)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, branchPolynomial_map]

private theorem branchPolynomial_sub_value_natural (j : β.BranchParameterIndex → ι) (i : Fin β.r) :
    IsNaturalBivariatePolynomial fun _ _ x => C (branchPolynomial (fun l => x (j l)) - C (branchValue (fun l => x (j l)) i)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_sub, branchPolynomial_map, Polynomial.map_C]
  rfl

private theorem branch_derivative_natural (j : β.BranchParameterIndex → ι) :
    IsNaturalBivariatePolynomial fun _ _ x => C (derivative (branchPolynomial fun l => x (j l))) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, branchPolynomial_map, derivative_map]

theorem branch_conditions_closed (j : σ.ChartParameterIndex → ι) (j' : β.BranchParameterIndex → ι) :
    IsDefinedByPolynomialIdeal fun _ _ x => BranchParameterConditions (fun l => x (j' l)) fun l => x (j l) := by
  have hG := RectangleRepresentation.equation_natural2 j σ.baseChart
  have hN : ∀ s, IsNaturalBivariatePolynomial fun _ _ x => RectangleRepresentation.baseNumerator (fun l =>
      x (j l)) s := fun s => RectangleRepresentation.coordinateNumerator_natural2 j _ s
  have hm : ∀ (R : Type) [CommRing R] (x : ι → R), (RectangleRepresentation.baseEquation fun l => x (j l)).Monic :=
    fun _ _ _ => RectangleRepresentation.equation_monic _ _
  have eta := IsDefinedByPolynomialIdeal.dvd_of_monic hG (((IsNaturalBivariatePolynomial.abelianProd Finset.univ fun i _ =>
      branchPolynomial_sub_value_natural j' i).mul
    ((hN (σ.s σ.baseChart 0)).pow β.m)).sub2
    ((hN β.eta).mul ((branch_derivative_natural j').mul (hG.derivative2.pow σ.chartDegree2)))) hm
  have factor := IsDefinedByPolynomialIdeal.forall' fun i => IsDefinedByPolynomialIdeal.forall' fun e =>
      IsDefinedByPolynomialIdeal.dvd_of_monic hG
    (((branchPolynomial_sub_value_natural j' i).mul (hN (β.bot i e))).sub2 ((hN (β.top i e)).mul ((hN β.eta).pow (e.val + 1)))) hm
  have hBezout4 := IsDefinedByPolynomialIdeal.forall' fun i => IsDefinedByPolynomialIdeal.dvd_of_monic hG (((hN
      (σ.s σ.baseChart 0)).pow β.M).sub2
    (((branchPolynomial_sub_value_natural j' i).mul (hN (β.mid2 i))).add (IsNaturalBivariatePolynomial.sum2 Finset.univ fun e _ =>
      (hN (β.inner2 i e)).mul ((hN (β.top i e)).mul (hN (β.bot i e)))))) hm
  have inverse : IsDefinedByPolynomialIdeal fun _ _ x => ∀ a b : Fin β.r, a ≠ b →
      (branchValue (fun l => x (j' l)) a - branchValue (fun l => x (j' l)) b) * x (j' (.inverse a b)) = 1 := by
    refine IsDefinedByPolynomialIdeal.forall' fun a => IsDefinedByPolynomialIdeal.forall' fun b => ?_
    by_cases hab : a = b
    · exact (IsDefinedByPolynomialIdeal.aeval_eq_aeval 0 0).congr fun _ _ _ => by simp [hab]
    · refine (IsDefinedByPolynomialIdeal.aeval_eq_aeval ((MvPolynomial.X (j' (.value a)) - MvPolynomial.X (j' (.value b))) *
        MvPolynomial.X (j' (.inverse a b))) 1).congr fun _ _ _ => ?_
      simp [hab, branchValue]
  refine (eta.and6 (factor.and6 (hBezout4.and6 inverse))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem BranchParameterConditions.map {x : σ.ChartParameterIndex → R} {y : β.BranchParameterIndex →
    R} (h : BranchParameterConditions y x) (f : R →+* S) :
    BranchParameterConditions (fun l => f (y l)) fun l => f (x l) :=
  (branch_conditions_closed (ι := σ.ChartParameterIndex ⊕ β.BranchParameterIndex) Sum.inl Sum.inr).map f (x := Sum.elim x y) h

end BranchSetup

end ArithmeticCore.FrobeniusProjectiveFiltration
