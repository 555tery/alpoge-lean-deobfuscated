/- Reading edition
Shows that a monic irreducible bivariate polynomial stays irreducible over the rational
function field and thus gives a plane model in a function field. It applies this to core
equations.
-/

module
public import P.Arithmetic.C.ChartAndBranchPolynomialNaturality
public import P.Arithmetic.W.WeightedOperatorIrreducibility
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k : Type} [Field k]

theorem irreducible_map_ratFunc {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    Irreducible (G.map (algebraMap k[X] (RatFunc k))) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h

theorem exists_plane_model_of_irreducible {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : hasGraphSizeBound k K) (ξ υ : K), IsPlaneModel ξ υ G := by
  set f := G.map (algebraMap k[X] (RatFunc k))
  have hf := irreducible_map_ratFunc hm h
  have : Fact (Irreducible f) := ⟨hf⟩
  set ξ : AdjoinRoot f := algebraMap (RatFunc k) (AdjoinRoot f) RatFunc.X
  set υ : AdjoinRoot f := AdjoinRoot.root f
  have hinj : Function.Injective (algebraMap (RatFunc k) (AdjoinRoot f)) :=
    RingHom.injective (algebraMap (RatFunc k) (AdjoinRoot f))
  have hT : Transcendental k ξ := (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hX : ∀ p : k[X], aeval ξ p = algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) := by
    intro p
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have hRealization : ∀ u : k[X][Y], aevalAeval ξ υ u = aeval υ (u.map (algebraMap k[X] (RatFunc k))) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C,
        aevalAeval_Y, hX]
  have h0 : aevalAeval ξ υ G = 0 := by rw [hRealization, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : adjoin k {ξ, υ} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hξ : ξ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have hUpsLe2 : υ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have mem_closure_int : ∀ p : k[X], algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) ∈
        adjoin k {ξ, υ} := by
      intro p
      rw [← hX]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hξ n)
    have hwAux7 : ∀ r : RatFunc k, algebraMap (RatFunc k) (AdjoinRoot f) r ∈ adjoin k {ξ, υ} := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact div_mem (mem_closure_int _) (mem_closure_int _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (hwAux7 a) (pow_mem hUpsLe2 n)
  have hP : IsPlaneModel ξ υ G := plane_model_of_irreducible hT hm h0 htop hf
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨⟨ξ, hT, hP.finite_dimensional⟩⟩, ξ, υ, hP⟩

theorem RectangleRepresentation.Core.irreducible {σ : RectangleRepresentation} {x : σ.ChartParameterIndex →
    k} (h : RectangleRepresentation.Core x) (hk : NonzeroNatCastsThrough k σ.chartDegree2)
    (c : σ.Γ) : Irreducible (RectangleRepresentation.equation2 x c) := by
  have hn := eight_le_chartDegree σ
  refine irreducible_of_weighted_kernel (equation_monic x c) (natDegree_equation x c) (by omega)
    (fun j => ((totalDegreeLE_equation x c).nat_degree_coeff_le_sub j).trans (Nat.sub_le _ _)) hk ?_
  intro u hY hNondeg2 hdvd
  obtain ⟨a, rfl⟩ := exists_rectangular_monomial_expansion hY hNondeg2
  rw [weightedCurveOperator_sum_smul] at hdvd
  rw [(h.irred c).coeff_eq_zero_of_dvd_sum_smul (equation_monic x c) hdvd]
  simp

theorem RectangleRepresentation.Core.exists_specialized_equation_model {σ : RectangleRepresentation} {x :
    σ.ChartParameterIndex → k} (h : RectangleRepresentation.Core x) (hk : NonzeroNatCastsThrough k σ.chartDegree2) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : hasGraphSizeBound k K) (ξ υ : K),
      IsPlaneModel ξ υ (RectangleRepresentation.baseEquation x) :=
  exists_plane_model_of_irreducible (RectangleRepresentation.equation_monic x _) (h.irreducible hk _)

end ArithmeticCore.FrobeniusProjectiveFiltration
