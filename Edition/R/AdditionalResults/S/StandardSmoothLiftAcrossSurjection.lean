/- Reading edition
Lifts a standard smooth algebra across a surjective base ring map by lifting its
relations, inverting the Jacobian and constructing an explicit base change equivalence.
-/

import Mathlib

open scoped TensorProduct

namespace SchemeGeometry
namespace StandardSmoothLift

universe u

section Data

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

noncomputable def liftedRelation (j : σ) : MvPolynomial ι S :=
  Function.surjInv (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

theorem map_lifted_relation (j : σ) :
    MvPolynomial.map (algebraMap S R) (liftedRelation hsurj P j) = P.relation j :=
  Function.surjInv_eq (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

abbrev LiftedQuotient : Type u :=
  MvPolynomial ι S ⧸ Ideal.span (Set.range (liftedRelation hsurj P))

private theorem aeval_quotient_vars_surjective :
    Function.Surjective
      ⇑(MvPolynomial.aeval (fun i : ι =>
          Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] LiftedQuotient hsurj P) := by
  have hAevalEq : (MvPolynomial.aeval (fun i : ι =>
      Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] LiftedQuotient hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftedRelation hsurj P))) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  have h : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (fun i : ι =>
        Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] LiftedQuotient hsurj P) q =
      Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) q := by
    intro q
    rw [hAevalEq]
    rfl
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, h q⟩

noncomputable def liftedGenerators : Algebra.Generators S (LiftedQuotient hsurj P) ι where
  val i := Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) (MvPolynomial.X i)
  σ' := Function.surjInv (aeval_quotient_vars_surjective hsurj P)
  aeval_val_σ' := Function.surjInv_eq (aeval_quotient_vars_surjective hsurj P)

private theorem span_lifted_relations_eq_ker :
    Ideal.span (Set.range (liftedRelation hsurj P)) = (liftedGenerators hsurj P).ker := by
  have hValEq43 : (liftedGenerators hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P)))
        (MvPolynomial.X i) := rfl
  have h : (MvPolynomial.aeval (liftedGenerators hsurj P).val :
        MvPolynomial ι S →ₐ[S] LiftedQuotient hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftedRelation hsurj P))) :=
    MvPolynomial.algHom_ext fun i => by
      simp [hValEq43]
  have hq : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (liftedGenerators hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) q :=
    fun q => DFunLike.congr_fun h q
  refine Ideal.ext fun q => ?_
  have hmem : q ∈ (liftedGenerators hsurj P).ker ↔
      (MvPolynomial.aeval (liftedGenerators hsurj P).val) q = 0 := Iff.rfl
  rw [hmem, hq q, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def liftedPresentation : Algebra.Presentation S (LiftedQuotient hsurj P) ι σ where
  toGenerators := liftedGenerators hsurj P
  relation := liftedRelation hsurj P
  span_range_relation_eq_ker := span_lifted_relations_eq_ker hsurj P

noncomputable def liftedPreSubmersivePresentation :
    Algebra.PreSubmersivePresentation S (LiftedQuotient hsurj P) ι σ where
  toPresentation := liftedPresentation hsurj P
  map := P.map
  map_inj := P.map_inj

@[simp] theorem lifted_presentation_relation (j : σ) :
    (liftedPreSubmersivePresentation hsurj P).relation j = liftedRelation hsurj P j := rfl

@[simp] theorem lifted_presentation_map :
    (liftedPreSubmersivePresentation hsurj P).map = P.map := rfl

abbrev JacobianLocalization2 : Type u := Localization.Away (liftedPreSubmersivePresentation hsurj P).jacobian

private theorem localized_jacobian_is_unit :
    IsUnit (Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := JacobianLocalization2 hsurj P)
        (liftedPreSubmersivePresentation hsurj P).jacobian) (liftedPreSubmersivePresentation hsurj P)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (IsLocalization.Away.algebraMap_isUnit (S := JacobianLocalization2 hsurj P)
      (liftedPreSubmersivePresentation hsurj P).jacobian).mul
    (Algebra.SubmersivePresentation.localizationAway (S := JacobianLocalization2 hsurj P)
      (liftedPreSubmersivePresentation hsurj P).jacobian).jacobian_isUnit

noncomputable def liftedSubmersivePresentation :
    Algebra.SubmersivePresentation S (JacobianLocalization2 hsurj P) (Unit ⊕ ι) (Unit ⊕ σ) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := JacobianLocalization2 hsurj P)
        (liftedPreSubmersivePresentation hsurj P).jacobian) (liftedPreSubmersivePresentation hsurj P)
  jacobian_isUnit := localized_jacobian_is_unit hsurj P

theorem jacobian_localization_standard_smooth [Finite ι] :
    Algebra.IsStandardSmooth S (JacobianLocalization2 hsurj P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance, ⟨liftedSubmersivePresentation hsurj P⟩⟩

noncomputable def baseChangeEval :
    MvPolynomial ι R →ₐ[R] R ⊗[S] JacobianLocalization2 hsurj P :=
  MvPolynomial.aeval fun i : ι =>
    (1 : R) ⊗ₜ[S] (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P)
      (Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) (MvPolynomial.X i)))

private theorem base_change_eval_map (f : MvPolynomial ι S) :
    baseChangeEval hsurj P (MvPolynomial.map (algebraMap S R) f) =
      (1 : R) ⊗ₜ[S] (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P)
        (Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) f)) := by
  induction f using MvPolynomial.induction_on
  next a =>
    have hI : Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P)))
        (MvPolynomial.C a) = algebraMap S (LiftedQuotient hsurj P) a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftedRelation hsurj P)))).commutes a
    have hL : baseChangeEval hsurj P (MvPolynomial.map (algebraMap S R) (MvPolynomial.C a))
        = algebraMap S (R ⊗[S] JacobianLocalization2 hsurj P) a := by
      rw [MvPolynomial.map_C]
      simp only [baseChangeEval, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply S R (R ⊗[S] JacobianLocalization2 hsurj P) a]
    rw [hL, hI, ← IsScalarTower.algebraMap_apply S (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P) a,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  next p q hp hq =>
    simp [hp, hq, TensorProduct.tmul_add]
  next p i hp =>
    have hX : baseChangeEval hsurj P (MvPolynomial.X i)
        = (1 : R) ⊗ₜ[S] (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P)
            (Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P)))
              (MvPolynomial.X i))) := by
      simp [baseChangeEval]
    simp [hp, hX, Algebra.TensorProduct.tmul_mul_tmul]

private theorem base_change_eval_relation (j : σ) :
    baseChangeEval hsurj P (P.relation j) = 0 := by
  have hz : Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P)))
      (liftedRelation hsurj P j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h := base_change_eval_map hsurj P (liftedRelation hsurj P j)
  rw [map_lifted_relation hsurj P j, hz] at h
  simpa using h

private theorem base_change_eval_eq_zero_of_aeval (q : MvPolynomial ι R)
    (hq : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q = 0) :
    baseChangeEval hsurj P q = 0 := by
  have hmem : q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (baseChangeEval hsurj P : MvPolynomial ι R →+* R ⊗[S] JacobianLocalization2 hsurj P) := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom]
    exact base_change_eval_relation hsurj P j
  simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hsub hmem

private theorem base_change_eval_section_one :
    baseChangeEval hsurj P (P.σ' 1) = 1 := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (1 : B) - 1) = 0 := by
    rw [map_sub, map_one, P.aeval_val_σ' 1, sub_self]
  have hA : P.σ' (1 : B) - 1 ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (baseChangeEval hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact base_change_eval_relation hsurj P j
  have h0 : baseChangeEval hsurj P (P.σ' (1 : B) - 1) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_one] at h0
  linear_combination h0

private theorem base_change_eval_section_mul (x y : B) :
    baseChangeEval hsurj P (P.σ' (x * y)) =
      baseChangeEval hsurj P (P.σ' x) * baseChangeEval hsurj P (P.σ' y) := by
  have hAevalZero22 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' (x * y) - P.σ' x * P.σ' y) = 0 := by
    simp [P.aeval_val_σ']
  have h := base_change_eval_eq_zero_of_aeval hsurj P _ hAevalZero22
  rw [map_sub, map_mul] at h
  linear_combination h

private theorem base_change_eval_section_zero :
    baseChangeEval hsurj P (P.σ' 0) = 0 := by
  have hrel : ∀ j : σ, baseChangeEval hsurj P (P.relation j) = 0 := by
    intro j
    have hq : Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P)))
        (liftedRelation hsurj P j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [← map_lifted_relation hsurj P j, base_change_eval_map]
    simp [hq]
  have h0 : (MvPolynomial.aeval P.val) (P.σ' (0 : B)) = 0 := P.aeval_val_σ' 0
  have hmem : P.σ' (0 : B) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h0
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (baseChangeEval hsurj P).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr (hrel j))
  exact RingHom.mem_ker.mp (hsub hmem)

private theorem base_change_eval_section_add (x y : B) :
    baseChangeEval hsurj P (P.σ' (x + y)) =
      baseChangeEval hsurj P (P.σ' x) + baseChangeEval hsurj P (P.σ' y) := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 := by
    rw [map_sub, map_add, P.aeval_val_σ' (x + y), P.aeval_val_σ' x, P.aeval_val_σ' y, sub_self]
  have hA : P.σ' (x + y) - (P.σ' x + P.σ' y) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (baseChangeEval hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact base_change_eval_relation hsurj P j
  have h0 : baseChangeEval hsurj P (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_add] at h0
  linear_combination h0

private theorem base_change_eval_section_algebra_map (r : R) :
    baseChangeEval hsurj P (P.σ' (algebraMap R B r)) =
      algebraMap R (R ⊗[S] JacobianLocalization2 hsurj P) r := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 := by
    rw [map_sub, P.aeval_val_σ' (algebraMap R B r), MvPolynomial.aeval_C, sub_self]
  have hA : P.σ' (algebraMap R B r) - MvPolynomial.C r ∈
      Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (baseChangeEval hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact base_change_eval_relation hsurj P j
  have h0 : baseChangeEval hsurj P (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  have hC : baseChangeEval hsurj P (MvPolynomial.C r) =
      algebraMap R (R ⊗[S] JacobianLocalization2 hsurj P) r := by
    have hCommutes := (baseChangeEval hsurj P).commutes r
    rwa [MvPolynomial.algebraMap_eq] at hCommutes
  rw [map_sub, hC] at h0
  linear_combination h0

noncomputable def toBaseChange5 : B →ₐ[R] R ⊗[S] JacobianLocalization2 hsurj P where
  toFun b := baseChangeEval hsurj P (P.σ' b)
  map_one' := base_change_eval_section_one hsurj P
  map_mul' := base_change_eval_section_mul hsurj P
  map_zero' := base_change_eval_section_zero hsurj P
  map_add' := base_change_eval_section_add hsurj P
  commutes' := base_change_eval_section_algebra_map hsurj P

theorem to_base_change_aeval (q : MvPolynomial ι R) :
    toBaseChange5 hsurj P (MvPolynomial.aeval P.val q) = baseChangeEval hsurj P q := by
  have hAevalZero22 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q) - q) = 0 := by
    rw [map_sub, P.aeval_val_σ', sub_self]
  have h := base_change_eval_eq_zero_of_aeval hsurj P _ hAevalZero22
  rw [map_sub] at h
  have hf : toBaseChange5 hsurj P ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)
      = baseChangeEval hsurj P
          (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)) := rfl
  rw [hf]
  linear_combination h

section Tower

variable [Algebra S B] [IsScalarTower S R B]

theorem aeval_eq_zero_of_mem_lifted_span (q : MvPolynomial ι S)
    (hq : q ∈ Ideal.span (Set.range (liftedRelation hsurj P))) :
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q = 0 := by
  have hsub : Ideal.span (Set.range (liftedRelation hsurj P)) ≤
      RingHom.ker (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val] at hmem
    have h0 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) (P.relation j) = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmem
    have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
        (MvPolynomial.map (algebraMap S R) (liftedRelation hsurj P j)) =
          (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) (liftedRelation hsurj P j) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [map_lifted_relation hsurj P j] at h1
    have h2 : (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
        (liftedRelation hsurj P j) = 0 := by
      rw [← h1]
      exact h0
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h2
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hsub hq

noncomputable def quotientToOriginal : LiftedQuotient hsurj P →ₐ[S] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (liftedRelation hsurj P)))
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
    (aeval_eq_zero_of_mem_lifted_span hsurj P)

@[simp] theorem quotient_to_original_mk (q : MvPolynomial ι S) :
    quotientToOriginal hsurj P
        (Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) q) =
      (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q := rfl

private theorem quotient_to_original_jacobian_is_unit :
    IsUnit ((quotientToOriginal hsurj P).toRingHom (liftedPreSubmersivePresentation hsurj P).jacobian) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hValEq43 : (liftedPreSubmersivePresentation hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P)))
        (MvPolynomial.X i) := rfl
  have hAevalAll : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (liftedPreSubmersivePresentation hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) q := by
    have h : (MvPolynomial.aeval (liftedPreSubmersivePresentation hsurj P).val :
          MvPolynomial ι S →ₐ[S] LiftedQuotient hsurj P) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (liftedRelation hsurj P))) :=
      MvPolynomial.algHom_ext fun i => by simp [hValEq43]
    exact fun q => DFunLike.congr_fun h q
  have hJacMap : ∀ a b : σ,
      MvPolynomial.map (algebraMap S R) ((liftedPreSubmersivePresentation hsurj P).jacobiMatrix a b)
        = P.jacobiMatrix a b := by
    intro a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, lifted_presentation_map,
      lifted_presentation_relation, ← MvPolynomial.pderiv_map, map_lifted_relation]
  have h1 : (liftedPreSubmersivePresentation hsurj P).jacobiMatrix.map
      (MvPolynomial.map (algebraMap S R)) = P.jacobiMatrix := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact hJacMap a b
  have hDetMap : MvPolynomial.map (algebraMap S R)
      ((liftedPreSubmersivePresentation hsurj P).jacobiMatrix.det) = P.jacobiMatrix.det := by
    calc MvPolynomial.map (algebraMap S R) ((liftedPreSubmersivePresentation hsurj P).jacobiMatrix.det)
        = ((liftedPreSubmersivePresentation hsurj P).jacobiMatrix.map
            (MvPolynomial.map (algebraMap S R))).det := RingHom.map_det ..
      _ = P.jacobiMatrix.det := by rw [h1]
  have hJacEq : (liftedPreSubmersivePresentation hsurj P).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P)))
        ((liftedPreSubmersivePresentation hsurj P).jacobiMatrix.det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact hAevalAll _
  have hJacP : P.jacobian =
      (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) P.jacobiMatrix.det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply]
  have h2 : IsUnit (quotientToOriginal hsurj P ((liftedPreSubmersivePresentation hsurj P).jacobian)) := by
    have hJacImage : quotientToOriginal hsurj P ((liftedPreSubmersivePresentation hsurj P).jacobian) = P.jacobian := by
      rw [hJacEq, quotient_to_original_mk, hJacP, ← hDetMap]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [← IsScalarTower.algebraMap_eq S R B]
    rw [hJacImage]
    exact P.jacobian_isUnit
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h2

private theorem localization_lift_algebra_map (s : S) :
    ((IsLocalization.Away.lift (liftedPreSubmersivePresentation hsurj P).jacobian
        (quotient_to_original_jacobian_is_unit hsurj P) : JacobianLocalization2 hsurj P →+* B))
      (algebraMap S (JacobianLocalization2 hsurj P) s) = algebraMap S B s := by
  have h : ∀ x : LiftedQuotient hsurj P,
      ((IsLocalization.Away.lift (liftedPreSubmersivePresentation hsurj P).jacobian
          (quotient_to_original_jacobian_is_unit hsurj P) : JacobianLocalization2 hsurj P →+* B))
        (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P) x) =
        (quotientToOriginal hsurj P).toRingHom x := by
    intro x
    exact IsLocalization.lift_eq ..
  rw [IsScalarTower.algebraMap_apply S (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P) s, h]
  exact (quotientToOriginal hsurj P).commutes s

noncomputable def chartLift2 : JacobianLocalization2 hsurj P →ₐ[S] B :=
  { (IsLocalization.Away.lift (liftedPreSubmersivePresentation hsurj P).jacobian
      (quotient_to_original_jacobian_is_unit hsurj P) : JacobianLocalization2 hsurj P →+* B) with
    commutes' := localization_lift_algebra_map hsurj P }

theorem chart_lift_algebra_map (x : LiftedQuotient hsurj P) :
    chartLift2 hsurj P (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P) x) =
      quotientToOriginal hsurj P x := by
  have h : chartLift2 hsurj P (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P) x) =
      (IsLocalization.Away.lift (liftedPreSubmersivePresentation hsurj P).jacobian
        (quotient_to_original_jacobian_is_unit hsurj P) : JacobianLocalization2 hsurj P →+* B)
        (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P) x) := rfl
  rw [h]
  simp only [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem chart_lift_surjective : Function.Surjective (chartLift2 hsurj P) := by
  intro b
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (algebraMap S R) hsurj (P.σ' b)
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P)
    (Ideal.Quotient.mk (Ideal.span (Set.range (liftedRelation hsurj P))) p), ?_⟩
  rw [chart_lift_algebra_map, quotient_to_original_mk, ← h1, hp]
  exact P.aeval_val_σ' b

noncomputable def baseChangeOrderHom : (R ⊗[S] JacobianLocalization2 hsurj P) →ₐ[R] B :=
  Algebra.TensorProduct.lift (Algebra.ofId R B) (chartLift2 hsurj P)
    (fun _ _ => Commute.all _ _)

private theorem to_base_change_quotient_to_original (q : LiftedQuotient hsurj P) :
    toBaseChange5 hsurj P (quotientToOriginal hsurj P q) =
      (1 : R) ⊗ₜ[S] (algebraMap (LiftedQuotient hsurj P) (JacobianLocalization2 hsurj P) q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [quotient_to_original_mk, ← h1, to_base_change_aeval]
  exact base_change_eval_map hsurj P p

private theorem to_base_change_chart_lift (x : JacobianLocalization2 hsurj P) :
    toBaseChange5 hsurj P (chartLift2 hsurj P x) = (1 : R) ⊗ₜ[S] x := by
  have key : (toBaseChange5 hsurj P).toRingHom.comp (chartLift2 hsurj P).toRingHom =
      (Algebra.TensorProduct.includeRight :
        JacobianLocalization2 hsurj P →ₐ[S] R ⊗[S] JacobianLocalization2 hsurj P).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (liftedPreSubmersivePresentation hsurj P).jacobian) ?_
    refine RingHom.ext fun q => ?_
    have h := to_base_change_quotient_to_original hsurj P q
    rw [← chart_lift_algebra_map hsurj P q] at h
    exact h
  exact DFunLike.congr_fun key x

theorem base_change_hom_bijective : Function.Bijective (baseChangeOrderHom hsurj P) := by
  constructor
  · have hleft : Function.LeftInverse (toBaseChange5 hsurj P) (baseChangeOrderHom hsurj P) := by
      intro t
      refine TensorProduct.induction_on
        (motive := fun t => toBaseChange5 hsurj P (baseChangeOrderHom hsurj P t) = t) t ?_ ?_ ?_
      · simp
      · intro r x
        have h1 : baseChangeOrderHom hsurj P (r ⊗ₜ[S] x)
            = algebraMap R B r * chartLift2 hsurj P x := by
          simp only [baseChangeOrderHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        have h2 : toBaseChange5 hsurj P (algebraMap R B r)
            = r ⊗ₜ[S] (1 : JacobianLocalization2 hsurj P) := (toBaseChange5 hsurj P).commutes r
        rw [h1, map_mul, h2, to_base_change_chart_lift,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro a b ha hb
        rw [map_add, map_add, ha, hb]
    exact hleft.injective
  · intro b
    obtain ⟨x, hx⟩ := chart_lift_surjective hsurj P b
    refine ⟨(1 : R) ⊗ₜ[S] x, ?_⟩
    rw [← hx]
    simp only [baseChangeOrderHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

noncomputable def baseChangeEquiv : (R ⊗[S] JacobianLocalization2 hsurj P) ≃ₐ[R] B :=
  AlgEquiv.ofBijective (baseChangeOrderHom hsurj P) (base_change_hom_bijective hsurj P)

theorem base_change_equiv_one_tmul (b' : JacobianLocalization2 hsurj P) :
    baseChangeEquiv hsurj P (1 ⊗ₜ[S] b') = chartLift2 hsurj P b' := by
  have h : baseChangeEquiv hsurj P (1 ⊗ₜ[S] b')
      = (Algebra.ofId R B) (1 : R) * chartLift2 hsurj P b' := rfl
  rw [h, map_one, one_mul]

end Tower

end Data

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem exists_standard_smooth_lift [Algebra.IsStandardSmooth R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmooth S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Finite ι := hσ
  have : Finite σ := hι
  exact ⟨JacobianLocalization2 hsurj P, inferInstance, inferInstance, chartLift2 hsurj P,
    jacobian_localization_standard_smooth hsurj P, chart_lift_surjective hsurj P,
    baseChangeEquiv hsurj P, base_change_equiv_one_tmul hsurj P⟩

end Statement

end StandardSmoothLift
end SchemeGeometry
