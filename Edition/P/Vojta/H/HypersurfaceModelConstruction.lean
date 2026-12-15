/- Reading edition
Constructs a model for a prime homogeneous polynomial using scaled coordinate ratios, an
embedding of the coefficient field, and derivations dual to the middle coordinates.
-/

module
public import P.Vojta.L.LogFormChartsAndHeightApplications
public import P.Vojta.H.HypersurfaceCoordinateEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts.HypersurfaceModel
open MvPolynomial Module StatementData

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K) in
def scalar_descends : ℕ → K
  | 0 => 1
  | k + 1 => if h : k < finrank ℚ K then finBasis ℚ K ⟨k, h⟩ else 1

theorem basis_scalar_ne_zero (k : ℕ) : scalar_descends K k ≠ 0 := by
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    simp only [scalar_descends]
    split_ifs
    · exact (finBasis ℚ K).ne_zero _
    · exact one_ne_zero

variable (K n) in
def top : ℕ := finrank ℚ K * (n + 2) + (n + 1)

def mapVector (n b : ℕ) : Fin (n + 2) := ⟨b % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem coord_index_mul_add (j : Fin (n + 2)) (k : ℕ) : mapVector n (k * (n + 2) + j) = j :=
  Fin.ext (show (k * (n + 2) + (j : ℕ)) % (n + 2) = j by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])

theorem mul_add_div_block_size (j : Fin (n + 2)) (k : ℕ) : (k * (n + 2) + j) / (n + 2) = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem generator_index_lt_top_add_one {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : k * (n + 2) + j < top K n + 1 :=
  calc k * (n + 2) + j < k * (n + 2) + (n + 2) := Nat.add_lt_add_left j.isLt _
    _ ≤ finrank ℚ K * (n + 2) + (n + 2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
    _ = top K n + 1 := by unfold top; ring

section Field

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def gen (b : ℕ) : HypersurfaceFractionField F := scalarToFractionField F (scalar_descends K (b / (n + 2))) * coordinateRatio3 F (mapVector n b)

theorem gen_mul_add (j : Fin (n + 2)) (k : ℕ) : gen F (k * (n + 2) + j) = scalarToFractionField F (scalar_descends K k) * coordinateRatio3 F j := by
  rw [gen, mul_add_div_block_size, coord_index_mul_add]

def generatedSubfield : Subfield (HypersurfaceFractionField F) := Subfield.closure (Set.range fun b : Fin (top K n + 1) => gen F b)

instance : CharZero (generatedSubfield F) := (generatedSubfield F).subtype.charZero

theorem scalar_mul_coordinate_ratio_mem {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : scalarToFractionField F (scalar_descends K k) * coordinateRatio3 F j ∈ generatedSubfield F := by
  rw [← gen_mul_add]
  exact Subfield.subset_closure ⟨⟨_, generator_index_lt_top_add_one hk j⟩, rfl⟩

theorem coordinate_ratio_mem_generated_subfield (i : Fin (n + 2)) : coordinateRatio3 F i ∈ generatedSubfield F := by
  simpa [scalar_descends] using scalar_mul_coordinate_ratio_mem F (Nat.zero_le _) i

theorem constant_mem_generated_field (hc : ∀ i, weightLevelSet F i ≠ 0) (c : K) : scalarToFractionField F c ∈ generatedSubfield F := by
  have hb : ∀ k : Fin (finrank ℚ K), scalarToFractionField F (finBasis ℚ K k) ∈ generatedSubfield F := fun k => by
    have h := scalar_mul_coordinate_ratio_mem F (Nat.succ_le_of_lt k.isLt) 0
    simpa [scalar_descends, k.isLt, coordinateRatio3, div_self (hc 0)] using h
  rw [← (finBasis ℚ K).sum_repr c, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb k)

def coordinateRatioInSubfield (i : Fin (n + 2)) : generatedSubfield F := ⟨coordinateRatio3 F i, coordinate_ratio_mem_generated_subfield F i⟩

def constantEmbedding2 (hc : ∀ i, weightLevelSet F i ≠ 0) : K →+* generatedSubfield F := (scalarToFractionField F).codRestrict (generatedSubfield F) (constant_mem_generated_field F hc)

def modelGenerator2 (b : Fin (top K n + 1)) : generatedSubfield F := ⟨gen F b, Subfield.subset_closure ⟨b, rfl⟩⟩

variable (hc : ∀ i, weightLevelSet F i ≠ 0)
include hc

theorem generator_eq_scalar_mul_coord (b : Fin (top K n + 1)) : modelGenerator2 F b = constantEmbedding2 F hc (scalar_descends K (b / (n + 2))) * coordinateRatioInSubfield F (mapVector n b) := rfl

theorem generator_mul_add {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) :
    modelGenerator2 F ⟨k * (n + 2) + j, generator_index_lt_top_add_one hk j⟩ = constantEmbedding2 F hc (scalar_descends K k) * coordinateRatioInSubfield F j :=
  Subtype.ext (gen_mul_add F j k)

theorem normalized_coord_zero : coordinateRatioInSubfield F 0 = 1 := Subtype.ext (div_self (hc 0))

theorem normalized_coord_ne_zero (i : Fin (n + 2)) : coordinateRatioInSubfield F i ≠ 0 := fun h =>
  div_ne_zero (hc i) (hc 0) (congrArg Subtype.val h)

theorem generator_zero_eq_one : modelGenerator2 F 0 = 1 := by
  have h := generator_mul_add F hc (Nat.zero_le (finrank ℚ K)) 0
  simp only [zero_mul, Fin.val_zero, add_zero, normalized_coord_zero F hc, mul_one] at h
  rw [show (0 : Fin (top K n + 1)) = ⟨0, _⟩ from rfl, h]
  simp [scalar_descends]

theorem generator_ne_zero (b : Fin (top K n + 1)) : modelGenerator2 F b ≠ 0 := by
  rw [generator_eq_scalar_mul_coord F hc]
  exact mul_ne_zero ((map_ne_zero _).2 (basis_scalar_ne_zero _)) (normalized_coord_ne_zero F hc _)

omit hc in
theorem closure_range_generator_eq_top : Subfield.closure (Set.range (modelGenerator2 F)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (y : HypersurfaceFractionField F) ∈ (Subfield.closure (Set.range (modelGenerator2 F))).map (generatedSubfield F).subtype := by
    rw [RingHom.map_field_closure, ← Set.range_comp]
    exact y.2
  obtain ⟨y', hy', h⟩ := Subfield.mem_map.1 hy
  rwa [show y' = y from Subtype.ext h] at hy'

theorem constant_mem_adjoin_ratios (b : Fin (top K n + 1)) (c : K) :
    constantEmbedding2 F hc c ∈ Algebra.adjoin ℚ (Set.range fun i => modelGenerator2 F i / modelGenerator2 F b) := by
  have hγ : scalar_descends K (b / (n + 2)) ≠ 0 := basis_scalar_ne_zero _
  have hmem : ∀ k : Fin (finrank ℚ K), constantEmbedding2 F hc (finBasis ℚ K k) / constantEmbedding2 F hc (scalar_descends K (b / (n + 2))) ∈
      Algebra.adjoin ℚ (Set.range fun i => modelGenerator2 F i / modelGenerator2 F b) := fun k => by
    refine Algebra.subset_adjoin ⟨⟨_, generator_index_lt_top_add_one (k := (k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt) (mapVector n b)⟩, ?_⟩
    simp only
    rw [generator_mul_add F hc (Nat.succ_le_of_lt k.isLt), generator_eq_scalar_mul_coord F hc b, mul_div_mul_right _ _ (normalized_coord_ne_zero F hc _)]
    simp [scalar_descends, k.isLt]
  have key : constantEmbedding2 F hc c = ∑ k, (finBasis ℚ K).repr (c * scalar_descends K (b / (n + 2))) k •
      (constantEmbedding2 F hc (finBasis ℚ K k) / constantEmbedding2 F hc (scalar_descends K (b / (n + 2)))) := by
    rw [show ∑ k, (finBasis ℚ K).repr (c * scalar_descends K (b / (n + 2))) k •
        (constantEmbedding2 F hc (finBasis ℚ K k) / constantEmbedding2 F hc (scalar_descends K (b / (n + 2)))) =
        constantEmbedding2 F hc (∑ k, (finBasis ℚ K).repr (c * scalar_descends K (b / (n + 2))) k • finBasis ℚ K k) /
          constantEmbedding2 F hc (scalar_descends K (b / (n + 2))) by
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [map_rat_smul, smul_div_assoc],
      (finBasis ℚ K).sum_repr, map_mul, mul_div_assoc, div_self ((map_ne_zero _).2 hγ), mul_one]
  rw [key]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem k) _

theorem coe_eval_normalized_coords (p : MvPolynomial (Fin (n + 2)) K) :
    ((eval₂ (constantEmbedding2 F hc) (coordinateRatioInSubfield F) p : generatedSubfield F) : HypersurfaceFractionField F) = eval₂ (scalarToFractionField F) (coordinateRatio3 F) p := by
  rw [show ((eval₂ (constantEmbedding2 F hc) (coordinateRatioInSubfield F) p : generatedSubfield F) : HypersurfaceFractionField F) = (generatedSubfield F).subtype (eval₂ (constantEmbedding2 F hc) (coordinateRatioInSubfield F) p) from rfl,
    eval₂_comp_left]
  congr 1

theorem eval_normalized_eq_zero_iff_dvd {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K} (hp : p.IsHomogeneous d) :
    eval₂ (constantEmbedding2 F hc) (coordinateRatioInSubfield F) p = 0 ↔ F ∣ p := by
  rw [← eval_ratios_eq_zero_iff_dvd F (hc 0) hp, ← coe_eval_normalized_coords F hc, ZeroMemClass.coe_eq_zero]

theorem eval_middle_coords_injective (hl : pderiv (Fin.last _) F ≠ 0) :
    Function.Injective (eval₂Hom (constantEmbedding2 F hc) (coordinateRatioInSubfield F ∘ mid)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : eval₂ (constantEmbedding2 F hc) (coordinateRatioInSubfield F) (homogenizeMiddle p) = 0 := by
    rw [eval2_homogenization _ _ (normalized_coord_zero F hc)]
    exact hp
  have h2 := eq_zero_of_dvd_and_last_absent hl (last_not_mem_homogenization_vars p)
    ((eval_normalized_eq_zero_iff_dvd F hc (is_homogeneous_homogenize_middle p)).1 h1)
  rw [← aeval_dehomogenizing_coords_homogenize p, h2, map_zero]

theorem last_coord_is_root {N : ℕ} (hF : F.IsHomogeneous N) :
    Polynomial.eval₂ (eval₂Hom (constantEmbedding2 F hc) (coordinateRatioInSubfield F ∘ mid)) (coordinateRatioInSubfield F (Fin.last _)) (aeval (lastVariableSubstitution K n) F) = 0 := by
  rw [eval2_last_variable_substitution]
  have h1 : (eval₂Hom (constantEmbedding2 F hc) (coordinateRatioInSubfield F ∘ mid)).comp C = constantEmbedding2 F hc := RingHom.ext fun c => by simp
  have h2 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom (constantEmbedding2 F hc) (coordinateRatioInSubfield F ∘ mid) (X j)) (coordinateRatioInSubfield F (Fin.last _))) :
      Fin (n + 2) → generatedSubfield F) = coordinateRatioInSubfield F := by
    conv_rhs => rw [← cons_snoc_middle_eq (coordinateRatioInSubfield F)]
    simp [normalized_coord_zero F hc, mid]
  rw [h1, h2]
  exact (eval_normalized_eq_zero_iff_dvd F hc hF).2 dvd_rfl

end Field

theorem adjoin_eq_top_of_subfield_closure {E : Type} [Field E] {_ : Algebra ℚ E} {s : Set E}
    (h : Subfield.closure s = ⊤) : IntermediateField.adjoin ℚ s = ⊤ :=
  eq_top_iff.2 fun y _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ s).toSubfield)).2
    (IntermediateField.subset_adjoin ℚ s) (h ▸ Subfield.mem_top y)

section Lemmas8

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def ModelField : Type := generatedSubfield F

instance : Field (ModelField F) := inferInstanceAs (Field (generatedSubfield F))

instance : CharZero (ModelField F) := inferInstanceAs (CharZero (generatedSubfield F))

def modelCoordinate (i : Fin (n + 2)) : ModelField F := coordinateRatioInSubfield F i

def modelGenerator (b : Fin (top K n + 1)) : ModelField F := modelGenerator2 F b

def modelEmbedding (hc : ∀ i, weightLevelSet F i ≠ 0) : K →+* ModelField F := constantEmbedding2 F hc

theorem model_generators_closure_eq_top : Subfield.closure (Set.range (modelGenerator F)) = ⊤ := closure_range_generator_eq_top F

theorem sum_smul_derivation_apply {ι : Type} [Fintype ι] (g : ι → ModelField F) (D : ι → Derivation ℚ (ModelField F) (ModelField F))
    (y : ModelField F) : (∑ j, g j • D j) y = ∑ j, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, g j • D j), map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

variable (hc : ∀ i, weightLevelSet F i ≠ 0)
include hc

theorem model_coord_zero_eq_one : modelCoordinate F 0 = 1 := normalized_coord_zero F hc

theorem model_generator_eq_scalar_mul_coord (b : Fin (top K n + 1)) : modelGenerator F b = modelEmbedding F hc (scalar_descends K (b / (n + 2))) * modelCoordinate F (mapVector n b) := rfl

theorem derivation_model_constant_eq_zero (d : Derivation ℚ (ModelField F) (ModelField F)) (c : K) : d (modelEmbedding F hc c) = 0 := by
  have hy : IsIntegral ℚ (modelEmbedding F hc c) := (Algebra.IsIntegral.isIntegral c).map (modelEmbedding F hc).toRatAlgHom
  have hsep : (minpoly ℚ (modelEmbedding F hc c)).Separable := (minpoly.irreducible hy).separable
  have h0 := d.map_aeval (minpoly ℚ (modelEmbedding F hc c)) (modelEmbedding F hc c)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ _))

theorem exists_derivation_basis_dual_to_middle {N : ℕ} (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (hl : pderiv (Fin.last _) F ≠ 0) :
    ∃ shiftDerivation : Basis (Fin n) (ModelField F) (Derivation ℚ (ModelField F) (ModelField F)),
      ∀ i j : Fin n, shiftDerivation j (modelCoordinate F (mid i)) = if i = j then 1 else 0 := by
  letI : Algebra K (ModelField F) := (modelEmbedding F hc).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) (ModelField F) := (eval₂Hom (modelEmbedding F hc) (modelCoordinate F ∘ mid)).toAlgebra
  have hMapEq12 : ∀ p, algebraMap (MvPolynomial (Fin n) K) (ModelField F) p = eval₂ (modelEmbedding F hc) (modelCoordinate F ∘ mid) p :=
    fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) (ModelField F) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hMapEq12, MvPolynomial.algebraMap_eq, eval₂_C]
    rfl
  haveI : IsScalarTower ℚ K (ModelField F) := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (ModelField F)), eq_ratCast (algebraMap ℚ K), RingHom.algebraMap_toAlgebra,
      map_ratCast]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (ModelField F)) := eval_middle_coords_injective F hc hl
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) (ModelField F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin n) K)) (ModelField F) := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (ModelField F) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : CharZero (FractionRing (MvPolynomial (Fin n) K)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) K)) (ModelField F)).charZero
  have hQ : ∀ p, algebraMap (FractionRing (MvPolynomial (Fin n) K)) (ModelField F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p) = eval₂ (modelEmbedding F hc) (modelCoordinate F ∘ mid) p := fun p =>
    (IsScalarTower.algebraMap_apply _ (FractionRing (MvPolynomial (Fin n) K)) (ModelField F) p).symm
  have hι : ∀ c, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (modelEmbedding F hc c) := fun c => by
    rw [show modelEmbedding F hc c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) (ModelField F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c)) by rw [hQ, eval₂_C]]
    exact isIntegral_algebraMap
  have hz : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (modelCoordinate F i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [model_coord_zero_eq_one F hc]
      exact isIntegral_one
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last]
        have halg : IsAlgebraic (MvPolynomial (Fin n) K) (modelCoordinate F (Fin.last _)) :=
          ⟨_, dehomogenized_polynomial_ne_zero hF hF0, by rw [Polynomial.aeval_def]; exact last_coord_is_root F hc hF⟩
        exact (halg.extendScalars (IsFractionRing.injective _ _)).isIntegral
      · rw [Fin.succ_castSucc, show modelCoordinate F j.succ.castSucc = algebraMap (FractionRing (MvPolynomial (Fin n) K))
          (ModelField F) (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X j)) by rw [hQ, eval₂_X]; rfl]
        exact isIntegral_algebraMap
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) K)) (ModelField F) := ⟨fun y => by
    have hS : ∀ x ∈ Set.range (modelGenerator F), IsIntegral (FractionRing (MvPolynomial (Fin n) K)) x := by
      rintro _ ⟨b, rfl⟩
      rw [model_generator_eq_scalar_mul_coord F hc]
      exact (hι _).mul (hz _)
    have hy : y ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K)) (Set.range (modelGenerator F)) :=
      (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K))
        (Set.range (modelGenerator F))).toSubfield)).2 (IntermediateField.subset_adjoin _ _)
        (model_generators_closure_eq_top F ▸ Subfield.mem_top y)
    exact ((IntermediateField.isAlgebraic_adjoin hS).isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.val _)⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) K)) (ModelField F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (ModelField F) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (ModelField F)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial (Fin n) K) (ModelField F)
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis K (Fin n))
  have hBetaT2 : ∀ j, b j = KaehlerDifferential.D K (ModelField F) (modelCoordinate F (mid j)) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, hMapEq12,
      eval₂_X]
    rfl
  let D : Fin n → Derivation ℚ (ModelField F) (ModelField F) := fun i =>
    Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D K (ModelField F)))
  have hD : ∀ i j, D j (modelCoordinate F (mid i)) = if i = j then 1 else 0 := fun i j => by
    change b.coord j (KaehlerDifferential.D K (ModelField F) (modelCoordinate F (mid i))) = _
    rw [← hBetaT2, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent (ModelField F) D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ (ModelField F) (ModelField F) => d (modelCoordinate F (mid i))) hg
    simpa [sum_smul_derivation_apply, hD] using h
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span (ModelField F) (Set.range D) := by
    intro d _
    have hd' : ∀ i, (d - ∑ j, d (modelCoordinate F (mid j)) • D j) (modelCoordinate F (mid i)) = 0 := fun i => by
      simp [sum_smul_derivation_apply, hD]
    let d' : Derivation ℚ (ModelField F) (ModelField F) := d - ∑ j, d (modelCoordinate F (mid j)) • D j
    let hDerivXi : Derivation K (ModelField F) (ModelField F) := Derivation.mk'
      { toFun := d'
        map_add' := fun a a' => map_add d' a a'
        map_smul' := fun c y => by
          change d' (algebraMap K (ModelField F) c * y) = algebraMap K (ModelField F) c * d' y
          rw [Derivation.leibniz, RingHom.algebraMap_toAlgebra, derivation_model_constant_eq_zero F hc, smul_zero, add_zero,
            smul_eq_mul] }
      (fun a a' => d'.leibniz a a')
    have hK : hDerivXi.liftKaehlerDifferential = 0 := b.ext fun j => by
      rw [hBetaT2, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      exact hd' j
    have h0 : d - ∑ j, d (modelCoordinate F (mid j)) • D j = 0 := Derivation.ext fun y => by
      have h := LinearMap.congr_fun hK (KaehlerDifferential.D K (ModelField F) y)
      rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
      exact h
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_eq_span_variable_pow, fun i j => by rw [Basis.mk_apply]; exact hD i j⟩

def pair2 (shiftDerivation : Basis (Fin n) (ModelField F) (Derivation ℚ (ModelField F) (ModelField F))) : Pair where
  K := ModelField F
  M := top K n
  x := modelGenerator F
  x_zero := generator_zero_eq_one F hc
  x_ne := generator_ne_zero F hc
  auxProof := adjoin_eq_top_of_subfield_closure (model_generators_closure_eq_top F)
  n := n
  shiftDerivation := shiftDerivation
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def transportModel (shiftDerivation : Basis (Fin n) (ModelField F) (Derivation ℚ (ModelField F) (ModelField F)))
    (hDelta29 : ∀ i j : Fin n, shiftDerivation j (modelCoordinate F (mid i)) = if i = j then 1 else 0) : ImportedModel (pair2 F hc shiftDerivation) F where
  ι := modelEmbedding F hc
  z := modelCoordinate F
  z_zero := model_coord_zero_eq_one F hc
  e := fun b => mapVector n b
  γ := fun b => scalar_descends K (b / (n + 2))
  aeval_sum_eq_zero_iff_coeffs_eq_zero := Fin.ext (by simp [mapVector])
  hXOneOrVar := model_generator_eq_scalar_mul_coord F hc
  jet_block_map_eq_top := fun i => ⟨⟨i, (by simpa using generator_index_lt_top_add_one (K := K) (n := n) (Nat.zero_le _) i : (i : ℕ) < top K n + 1)⟩,
    Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  algebra_map_mem_gen_of_primitive_element := fun b c => constant_mem_adjoin_ratios F hc b c
  empty := fun _ => rfl
  generic2 := fun _ _ hp => eval_normalized_eq_zero_iff_dvd F hc hp
  dual := hDelta29

end Lemmas8

end ArithmeticCore.V.importedCharts.HypersurfaceModel

namespace ArithmeticCore.V.importedCharts
open HypersurfaceModel MvPolynomial

theorem exists_prime_hypersurface_model : HypersurfaceModelExistence := by
  intro K _ _ n N F hN hF hP hl
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hc : ∀ i, weightLevelSet F i ≠ 0 := quotient_coord_ne_zero F hN hF hP.ne_zero
  obtain ⟨shiftDerivation, hDelta29⟩ := exists_derivation_basis_dual_to_middle F hc hF hP.ne_zero hl
  refine ⟨pair2 F hc shiftDerivation, rfl, ?_⟩
  have hcast : ∀ h : n + 2 = n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [show (Fin.cast h : Fin (n + 2) → Fin (n + 2)) = id from funext fun i => Fin.ext rfl, rename_id]
    rfl
  show Nonempty (ImportedModel (pair2 F hc shiftDerivation) (rename (Fin.cast (rfl : n + 2 = n + 2)) F))
  rw [hcast]
  exact ⟨transportModel F hc shiftDerivation hDelta29⟩

end ArithmeticCore.V.importedCharts
