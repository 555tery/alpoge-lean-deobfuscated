/- Reading edition
Evaluates homogeneous fractions in the ambient field and proves that localization in
degree zero at each coordinate is isomorphic to the corresponding affine chart ring.
-/

import P.Hyperbolicity.G.GradedProjectiveCoordinateAlgebra

noncomputable section

open DirectSum HomogeneousLocalization ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.ProjectiveModelCharts

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K)

lemma isUnit_value_of_power {f : GradedCoordinateAlgebra Y} (h0 : value2 Y f ≠ 0) (s : Submonoid.powers f) :
    IsUnit ((value2 Y).toRingHom s) := by
  obtain ⟨_, n, rfl⟩ := s
  simpa using ((IsUnit.mk0 _ h0).pow n)

def awayToField2 {f : GradedCoordinateAlgebra Y} (h0 : value2 Y f ≠ 0) : Away (gradedPiece2 Y) f →+* K :=
  (IsLocalization.lift (M := Submonoid.powers f) (S := Localization.Away f)
    (isUnit_value_of_power Y h0)).comp (algebraMap (Away (gradedPiece2 Y) f) (Localization.Away f))

lemma away_value_mk {f : GradedCoordinateAlgebra Y} {m : ℕ} (hf : f ∈ gradedPiece2 Y m) (h0 : value2 Y f ≠ 0) (n : ℕ) (a : GradedCoordinateAlgebra Y)
    (ha : a ∈ gradedPiece2 Y (n • m)) :
    awayToField2 Y h0 (Away.mk (gradedPiece2 Y) hf n a ha) = value2 Y a / value2 Y f ^ n := by
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have e : (algebraMap (Away (gradedPiece2 Y) f) (Localization.Away f)) (Away.mk (gradedPiece2 Y) hf n a ha) =
      IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := Localization.Away f) (isUnit_value_of_power Y h0) a
    (awayToField2 Y h0 (Away.mk (gradedPiece2 Y) hf n a ha)) ⟨f ^ n, n, rfl⟩).mp
      (by rw [awayToField2, RingHom.comp_apply, e])
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h
  rw [h, mul_comm]

lemma injective_univariate {f : GradedCoordinateAlgebra Y} {m : ℕ} (hf : f ∈ gradedPiece2 Y m) (h0 : value2 Y f ≠ 0) :
    Function.Injective (awayToField2 Y h0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gradedPiece2 Y) hf y
  rw [away_value_mk, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)] at hy
  have : a = 0 := eq_zero_of_homogeneous_value_zero Y ha hy
  subst this
  ext
  simp [Localization.mk_zero]

lemma away_value_comp_awayMap {f g x : GradedCoordinateAlgebra Y} {m m' : ℕ} (hf : f ∈ gradedPiece2 Y m) (hg : g ∈ gradedPiece2 Y m')
    (hx : x = f * g) (h0 : value2 Y f ≠ 0) (hx0 : value2 Y x ≠ 0) :
    (awayToField2 Y hx0).comp (awayMap (gradedPiece2 Y) hg hx) = awayToField2 Y h0 := by
  have hg0 : value2 Y g ≠ 0 := by
    rw [hx, map_mul] at hx0
    exact right_ne_zero_of_mul hx0
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gradedPiece2 Y) hf y
  rw [RingHom.comp_apply, awayMap_mk, away_value_mk, away_value_mk, hx]
  simp only [map_mul, map_pow]
  field_simp
  ring

lemma div_mem_chart (b : Fin (Y.M + 1)) {v : K} (hWitness : v ∈ coordinateSpan Y) : v / Y.x b ∈ Y.chart2 b := by
  induction hWitness using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ h c

lemma div_pow_mem_chart (b : Fin (Y.M + 1)) {n : ℕ} {v : K} (hWitness : v ∈ coordinateSpan Y ^ n) :
    v / Y.x b ^ n ∈ Y.chart2 b := by
  induction hWitness using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add _ _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | mem_mul w hw i v _ h =>
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (div_mem_chart Y b hw) h

lemma value_coord_ne_zero (b : Fin (Y.M + 1)) : value2 Y (coord2 Y b) ≠ 0 := by
  rw [value_coord]
  exact Y.x_ne b

abbrev chartRingHom (b : Fin (Y.M + 1)) : Away (gradedPiece2 Y) (coord2 Y b) →+* K :=
  awayToField2 Y (value_coord_ne_zero Y b)

lemma chart_value_mem_chart (b : Fin (Y.M + 1)) (y : Away (gradedPiece2 Y) (coord2 Y b)) :
    chartRingHom Y b y ∈ Y.chart2 b := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gradedPiece2 Y) (coord_mem_gradedPiece_one Y b) y
  rw [away_value_mk, value_coord]
  obtain ⟨v, rfl⟩ := exists_direct_sum_of_of_mem Y (show a ∈ gradedPiece2 Y n by simpa using ha)
  rw [value_direct_sum_of]
  exact div_pow_mem_chart Y b v.2

lemma chart_value_coord_ratio (b i : Fin (Y.M + 1)) :
    chartRingHom Y b (Away.mk (gradedPiece2 Y) (coord_mem_gradedPiece_one Y b) 1 (coord2 Y i) (by simpa using coord_mem_gradedPiece_one Y i)) =
      Y.x i / Y.x b := by
  rw [away_value_mk, value_coord, value_coord, pow_one]

lemma exists_chart_value_eq (b : Fin (Y.M + 1)) {z : K} (hz : z ∈ Y.chart2 b) :
    ∃ y, chartRingHom Y b y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, chart_value_coord_ratio Y b i⟩
  | algebraMap r =>
    have hr : algebraMap k (GradedCoordinateAlgebra Y) r ∈ gradedPiece2 Y (0 • 1) := by
      rw [DirectSum.algebraMap_apply, zero_smul]
      exact direct_sum_of_mem_component Y 0 _
    refine ⟨Away.mk (gradedPiece2 Y) (coord_mem_gradedPiece_one Y b) 0 _ hr, ?_⟩
    rw [away_value_mk, AlgHom.commutes, pow_zero, div_one]
  | add _ _ _ _ h1 h2 =>
    obtain ⟨leftPreimage, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨leftPreimage + y2, map_add _ _ _⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨leftPreimage, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨leftPreimage * y2, map_mul _ _ _⟩

def awayEquivChart (b : Fin (Y.M + 1)) : Away (gradedPiece2 Y) (coord2 Y b) ≃+* Y.chart2 b :=
  RingEquiv.ofBijective ((chartRingHom Y b).codRestrict (Y.chart2 b) (chart_value_mem_chart Y b))
    ⟨fun _ _ h => injective_univariate Y (coord_mem_gradedPiece_one Y b) _ (congrArg Subtype.val h),
      fun z => (exists_chart_value_eq Y b z.2).imp fun _ h => Subtype.ext h⟩

@[simp] lemma coe_chartEquiv_apply (b : Fin (Y.M + 1)) (y : Away (gradedPiece2 Y) (coord2 Y b)) :
    (awayEquivChart Y b y : K) = chartRingHom Y b y := rfl

end ArithmeticCore.Hyperbolic2.ProjectiveModelCharts
