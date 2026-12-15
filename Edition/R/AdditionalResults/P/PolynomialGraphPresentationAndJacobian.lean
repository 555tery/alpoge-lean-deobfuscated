/- Reading edition
Presents a polynomial algebra over another polynomial ring using graph relations and
computes its Jacobian as a signed determinant of selected partial derivatives.
-/

import Mathlib

universe u

namespace SchemeGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

def PolynomialGraphAlgebra (_f : τ → MvPolynomial σ R) : Type u := MvPolynomial σ R

instance instCommRingPolynomialGraphAlgebra (f : τ → MvPolynomial σ R) : CommRing (PolynomialGraphAlgebra f) :=
  inferInstanceAs (CommRing (MvPolynomial σ R))

instance instAlgebraBasePolynomialGraph (f : τ → MvPolynomial σ R) : Algebra R (PolynomialGraphAlgebra f) :=
  inferInstanceAs (Algebra R (MvPolynomial σ R))

def polynomialGraphEquiv (f : τ → MvPolynomial σ R) : MvPolynomial σ R ≃ₐ[R] PolynomialGraphAlgebra f :=
  AlgEquiv.refl

def polynomialGraphHom (f : τ → MvPolynomial σ R) : MvPolynomial τ R →ₐ[R] PolynomialGraphAlgebra f :=
  (polynomialGraphEquiv f).toAlgHom.comp (MvPolynomial.aeval f)

instance instAlgebraPolynomialGraph (f : τ → MvPolynomial σ R) :
    Algebra (MvPolynomial τ R) (PolynomialGraphAlgebra f) :=
  (polynomialGraphHom f).toRingHom.toAlgebra

theorem polynomialGraph_algebraMap_apply (f : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    algebraMap (MvPolynomial τ R) (PolynomialGraphAlgebra f) p = polynomialGraphEquiv f (MvPolynomial.aeval f p) :=
  rfl

private theorem polynomialGraph_algebraMap_tower (f : τ → MvPolynomial σ R) (r : R) :
    algebraMap R (PolynomialGraphAlgebra f) r
      = algebraMap (MvPolynomial τ R) (PolynomialGraphAlgebra f) (algebraMap R (MvPolynomial τ R) r) := by
  rw [polynomialGraph_algebraMap_apply, AlgHom.commutes, AlgEquiv.commutes]

instance instScalarTowerPolynomialGraph (f : τ → MvPolynomial σ R) :
    IsScalarTower R (MvPolynomial τ R) (PolynomialGraphAlgebra f) :=
  IsScalarTower.of_algebraMap_eq (polynomialGraph_algebraMap_tower f)

def graphRelation (f : τ → MvPolynomial σ R) (i : τ) : MvPolynomial σ (MvPolynomial τ R) :=
  MvPolynomial.C (MvPolynomial.X i)
    - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f i)

abbrev substIdeal (f : τ → MvPolynomial σ R) : Ideal (MvPolynomial σ (MvPolynomial τ R)) :=
  Ideal.span (Set.range (graphRelation f))

def graphEval (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →ₐ[MvPolynomial τ R] PolynomialGraphAlgebra f :=
  MvPolynomial.aeval (fun i : σ => polynomialGraphEquiv f (MvPolynomial.X i))

theorem graphEval_X (f : τ → MvPolynomial σ R) (i : σ) :
    graphEval f (MvPolynomial.X i) = polynomialGraphEquiv f (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

private theorem graphEval_C (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    graphEval f (MvPolynomial.C a) = polynomialGraphEquiv f (MvPolynomial.aeval f a) := by
  have h : graphEval f (MvPolynomial.C a)
      = algebraMap (MvPolynomial τ R) (PolynomialGraphAlgebra f) a := by
    simp [graphEval]
  rw [h, polynomialGraph_algebraMap_apply]

private theorem graphEval_map_C (f : τ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    graphEval f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)
      = polynomialGraphEquiv f p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, graphEval_C, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, hp, graphEval_X]

theorem graphEval_relation (f : τ → MvPolynomial σ R) (i : τ) :
    graphEval f (graphRelation f i) = 0 := by
  simp only [graphRelation, map_sub, graphEval_C, graphEval_map_C, MvPolynomial.aeval_X, sub_self]

theorem graphEval_surjective (f : τ → MvPolynomial σ R) :
    Function.Surjective (graphEval f) := by
  intro x
  refine ⟨MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((polynomialGraphEquiv f).symm x), ?_⟩
  rw [graphEval_map_C, AlgEquiv.apply_symm_apply]

private theorem graphEval_section (f : τ → MvPolynomial σ R) (x : PolynomialGraphAlgebra f) :
    graphEval f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((polynomialGraphEquiv f).symm x)) = x := by
  rw [graphEval_map_C, AlgEquiv.apply_symm_apply]

private def graphEvalRingHom (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.aeval f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom)
    MvPolynomial.X

private theorem graphEvalRingHom_C (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    graphEvalRingHom f (MvPolynomial.C a) = MvPolynomial.aeval f a := by
  simp [graphEvalRingHom]

private theorem graphEvalRingHom_X (f : τ → MvPolynomial σ R) (i : σ) :
    graphEvalRingHom f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [graphEvalRingHom]

private theorem graphEval_eq_equiv_ringHom (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    graphEval f p = polynomialGraphEquiv f (graphEvalRingHom f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [graphEval_C, graphEvalRingHom_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, graphEval_X, graphEvalRingHom_X]

private theorem constant_sub_eval_mem_graphIdeal (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    MvPolynomial.C a - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      (MvPolynomial.aeval f a) ∈ substIdeal f := by
  induction a using MvPolynomial.induction_on with
  | C r =>
      have key : (MvPolynomial.C (MvPolynomial.C r : MvPolynomial τ R) :
            MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (MvPolynomial.C r : MvPolynomial τ R)) = 0 := by
        simp [MvPolynomial.algebraMap_eq]
      rw [key]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have key : (MvPolynomial.C (p + q) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p + q))
          = (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f p))
            + (MvPolynomial.C q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
      have hrel : graphRelation f j ∈ substIdeal f := Ideal.subset_span ⟨j, rfl⟩
      have key : (MvPolynomial.C (p * MvPolynomial.X j) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p * MvPolynomial.X j))
          = MvPolynomial.C p * graphRelation f j
            + (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (MvPolynomial.aeval f p))
              * MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f j) := by
        simp only [graphRelation, map_mul, MvPolynomial.aeval_X]
        ring
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hrel) (Ideal.mul_mem_right _ _ hp)

private theorem sub_graphEval_mem_graphIdeal (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphEvalRingHom f p)
      ∈ substIdeal f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [graphEvalRingHom_C]
      exact constant_sub_eval_mem_graphIdeal f a
  | add p q hp hq =>
      have key : p + q
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphEvalRingHom f (p + q))
          = (p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphEvalRingHom f p))
            + (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (graphEvalRingHom f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X q i hq =>
      have key : q * MvPolynomial.X i
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (graphEvalRingHom f (q * MvPolynomial.X i))
          = (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphEvalRingHom f q))
            * MvPolynomial.X i := by
        simp only [map_mul, graphEvalRingHom_X, MvPolynomial.map_X]
        ring
      rw [key]
      exact Ideal.mul_mem_right _ _ hq

def graphGenerators (f : τ → MvPolynomial σ R) :
    Algebra.Generators (MvPolynomial τ R) (PolynomialGraphAlgebra f) σ where
  val := fun i => polynomialGraphEquiv f (MvPolynomial.X i)
  σ' := fun x =>
    MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((polynomialGraphEquiv f).symm x)
  aeval_val_σ' := graphEval_section f

private theorem mem_graphGenerators_ker_iff (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p ∈ (graphGenerators f).ker ↔ graphEval f p = 0 := Iff.rfl

private theorem span_graphRelation_eq_ker (f : τ → MvPolynomial σ R) :
    Ideal.span (Set.range (graphRelation f)) = (graphGenerators f).ker := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    exact (mem_graphGenerators_ker_iff f _).2 (graphEval_relation f i)
  · intro p hp
    have hp' : graphEval f p = 0 := (mem_graphGenerators_ker_iff f p).1 hp
    have h0 : graphEvalRingHom f p = 0 := by
      have h1 := graphEval_eq_equiv_ringHom f p
      rw [hp'] at h1
      have h2 : polynomialGraphEquiv f (graphEvalRingHom f p) = polynomialGraphEquiv f 0 := by
        rw [← h1, map_zero]
      exact (polynomialGraphEquiv f).injective h2
    have hmem := sub_graphEval_mem_graphIdeal f p
    rwa [h0, map_zero, sub_zero] at hmem

def graphPresentation (f : τ → MvPolynomial σ R) :
    Algebra.Presentation (MvPolynomial τ R) (PolynomialGraphAlgebra f) σ τ where
  toGenerators := graphGenerators f
  relation := graphRelation f
  span_range_relation_eq_ker := span_graphRelation_eq_ker f

def graphPreSubmersivePresentation (f : τ → MvPolynomial σ R) (v : τ → σ)
    (hWitness : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (PolynomialGraphAlgebra f) σ τ where
  toPresentation := graphPresentation f
  map := v
  map_inj := hWitness

@[simp] theorem graphPreSubmersive_relation (f : τ → MvPolynomial σ R) (v : τ → σ)
    (hWitness : Function.Injective v) :
    (graphPreSubmersivePresentation f v hWitness).relation = graphRelation f :=
  rfl

@[simp] theorem graphPreSubmersive_map (f : τ → MvPolynomial σ R) (v : τ → σ)
    (hWitness : Function.Injective v) :
    (graphPreSubmersivePresentation f v hWitness).map = v :=
  rfl

def columnMinor2 (f : τ → MvPolynomial σ R) (v : τ → σ) : Matrix τ τ (MvPolynomial σ R) :=
  Matrix.of fun i j => MvPolynomial.pderiv (v i) (f j)

theorem selectedJacobianMatrix_apply (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    columnMinor2 f v i j = MvPolynomial.pderiv (v i) (f j) :=
  rfl

theorem graph_jacobiMatrix_eq_neg_map [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    (graphPreSubmersivePresentation f v hWitness).jacobiMatrix
      = -((columnMinor2 f v).map
          (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)) := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp only [graphPreSubmersive_relation, graphPreSubmersive_map,
    graphRelation, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, zero_sub,
    Matrix.neg_apply, Matrix.map_apply, selectedJacobianMatrix_apply]

theorem graph_jacobian_eq_signed_det [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    (graphPreSubmersivePresentation f v hWitness).jacobian
      = (-1 : PolynomialGraphAlgebra f) ^ Fintype.card τ * polynomialGraphEquiv f (columnMinor2 f v).det := by
  have hMapEq12 : ((columnMinor2 f v).map
      (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)).det
      = MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (columnMinor2 f v).det :=
    (RingHom.map_det (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R))
      (columnMinor2 f v)).symm
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    graph_jacobiMatrix_eq_neg_map, Matrix.det_neg, hMapEq12, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  exact graphEval_map_C f _

theorem isUnit_graph_jacobian_iff [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hWitness : Function.Injective v) :
    IsUnit (graphPreSubmersivePresentation f v hWitness).jacobian ↔ IsUnit (columnMinor2 f v).det := by
  rw [graph_jacobian_eq_signed_det]
  constructor
  · intro h
    have h2 := (isUnit_of_mul_isUnit_right h).map (polynomialGraphEquiv f).symm
    simpa using h2
  · intro h
    exact (isUnit_one.neg.pow (Fintype.card τ)).mul (h.map (polynomialGraphEquiv f))

end

end SchemeGeometry
