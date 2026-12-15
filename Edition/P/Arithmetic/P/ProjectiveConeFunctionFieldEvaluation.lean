/- Reading edition
Constructs a projective cone from a normalized four-coordinate tuple and embeds its
function field into the coefficient field by evaluating coordinate ratios.
-/

module
public import P.Arithmetic.D.DualDerivationsAndDifferentialWedges

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2.ConeFunctionField
open MvPolynomial ArithmeticCore.V.SchemeSetting2

variable {K : Type} [Field K] [CharZero K]

def coneSubstitution (a : Fin 4 → K) : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 1) K :=
  (aeval fun i => C (a i) * X 0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) K).toRingHom

theorem cone_substitution_apply (a : Fin 4 → K) (p : MvPolynomial (Fin 4) ℚ) :
    coneSubstitution a p = aeval (fun i => C (a i) * X 0 : Fin 4 → MvPolynomial (Fin 1) K) p := rfl

theorem cone_substitution_homogeneous_zero (a : Fin 4 → K) {p : MvPolynomial (Fin 4) ℚ} (hp : coneSubstitution a p = 0)
    (d : ℕ) : coneSubstitution a (homogeneousComponent d p) = 0 := by
  have hh : ∀ j, coneSubstitution a (homogeneousComponent j p) ∈ homogeneousSubmodule (Fin 1) K j := fun j => by
    rw [mem_homogeneousSubmodule, cone_substitution_apply]
    simpa using (homogeneousComponent_isHomogeneous j p).aeval _ fun i => isHomogeneous_C_mul_X (a i) 0
  have h := congrArg (homogeneousComponent d) hp
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_zero] at h
  rw [Finset.sum_eq_single d (fun j _ hj => by simp [homogeneousComponent_of_mem (hh j), Ne.symm hj])
    (fun hd => by
      rw [homogeneousComponent_eq_zero d p (by simp only [Finset.mem_range, not_lt] at hd; omega), map_zero,
        map_zero]), homogeneousComponent_of_mem (hh d)] at h
  simpa using h

def cone2 (a : Fin 4 → K) (h0 : a 0 = 1) : ImportedProjVariety ℚ where
  M := 3
  ideal := RingHom.ker (coneSubstitution a)
  isPrime := RingHom.ker_isPrime _
  homogeneous p hp d := cone_substitution_homogeneous_zero a hp d
  relevant := ⟨0, fun h => by
    rw [RingHom.mem_ker, cone_substitution_apply, aeval_X] at h
    rw [h0, C_1, one_mul] at h
    exact X_ne_zero 0 h⟩

def constantEmbedding3 : K →+* FractionRing (MvPolynomial (Fin 1) K) :=
  (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp C

omit [CharZero K] in
theorem constant_embedding_injective : Function.Injective (constantEmbedding3 (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (C_injective _ _)

def coneFractionEmbedding (a : Fin 4 → K) (h0 : a 0 = 1) : (cone2 a h0).FracField2 →+* FractionRing (MvPolynomial (Fin 1) K) :=
  IsFractionRing.lift (A := MvPolynomial (Fin ((cone2 a h0).M + 1)) ℚ ⧸ (cone2 a h0).ideal)
    (g := (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp
      (RingHom.kerLift (coneSubstitution a)))
    ((IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (RingHom.kerLift_injective _))

theorem cone_fraction_embedding_coord (a : Fin 4 → K) (h0 : a 0 = 1) (i : Fin 4) :
    coneFractionEmbedding a h0 ((cone2 a h0).coord2 i) = constantEmbedding3 (a i) *
      algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) := by
  unfold coneFractionEmbedding ImportedProjVariety.coord2
  rw [IsFractionRing.lift_algebraMap]
  show algebraMap (MvPolynomial (Fin 1) K) _
    (RingHom.kerLift (coneSubstitution a) (Ideal.Quotient.mk (RingHom.ker (coneSubstitution a)) (X i))) = _
  rw [RingHom.kerLift_mk, cone_substitution_apply, aeval_X, map_mul]
  rfl

theorem cone_fraction_embedding_coord_ratio (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) :
    coneFractionEmbedding a h0 ((cone2 a h0).coord2 i / (cone2 a h0).coord2 j) = constantEmbedding3 (a i / a j) := by
  have hX : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 :=
    fun h => X_ne_zero (R := K) 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_div₀, cone_fraction_embedding_coord, cone_fraction_embedding_coord, mul_div_mul_right _ _ hX, map_div₀]

theorem exists_constant_of_function_field (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone2 a h0).functionField2) : ∃ k, constantEmbedding3 k = coneFractionEmbedding a h0 z := by
  let F : IntermediateField ℚ (cone2 a h0).FracField2 := ((constantEmbedding3 (K := K)).fieldRange.comap (coneFractionEmbedding a h0)).toIntermediateField
    fun q => ⟨algebraMap ℚ K q, by rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩
  have hF : (cone2 a h0).functionField2 ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, -, rfl⟩
    exact ⟨a i / a j, (cone_fraction_embedding_coord_ratio a h0 i j).symm⟩)
  exact hF z.2

def functionFieldValue (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone2 a h0).functionField2) : K := (exists_constant_of_function_field a h0 z).choose

theorem function_field_value_spec (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone2 a h0).functionField2) :
    constantEmbedding3 (functionFieldValue a h0 z) = coneFractionEmbedding a h0 z := (exists_constant_of_function_field a h0 z).choose_spec

def functionFieldEmbedding (a : Fin 4 → K) (h0 : a 0 = 1) : (cone2 a h0).functionField2 →+* K where
  toFun := functionFieldValue a h0
  map_one' := constant_embedding_injective (by
    rw [function_field_value_spec, RingHom.map_one constantEmbedding3, OneMemClass.coe_one, RingHom.map_one (coneFractionEmbedding a h0)])
  map_mul' x y := constant_embedding_injective (by
    rw [function_field_value_spec, RingHom.map_mul constantEmbedding3, function_field_value_spec, function_field_value_spec, MulMemClass.coe_mul,
      RingHom.map_mul (coneFractionEmbedding a h0)])
  map_zero' := constant_embedding_injective (by
    rw [function_field_value_spec, RingHom.map_zero constantEmbedding3, ZeroMemClass.coe_zero, RingHom.map_zero (coneFractionEmbedding a h0)])
  map_add' x y := constant_embedding_injective (by
    rw [function_field_value_spec, RingHom.map_add constantEmbedding3, function_field_value_spec, function_field_value_spec, AddMemClass.coe_add,
      RingHom.map_add (coneFractionEmbedding a h0)])

theorem constant_embedding_function_field_map (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone2 a h0).functionField2) :
    constantEmbedding3 (functionFieldEmbedding a h0 z) = coneFractionEmbedding a h0 z := function_field_value_spec a h0 z

theorem function_field_embedding_coord_ratio (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) (h : (cone2 a h0).coord2 i / (cone2 a h0).coord2 j ∈ (cone2 a h0).functionField2) :
    functionFieldEmbedding a h0 ⟨(cone2 a h0).coord2 i / (cone2 a h0).coord2 j, h⟩ = a i / a j :=
  constant_embedding_injective (by rw [constant_embedding_function_field_map, ← cone_fraction_embedding_coord_ratio])

end ArithmeticCore.Deduction2.RationalValues2.ConeFunctionField
