/- Reading edition
Proves finite coefficient descent and compatibility of validity with ring maps for scaled
chart tables and line class charts, including invertibility of the distinguished factor.
-/

module
public import P.Arithmetic.C.ChartBranchDataFunctoriality
public import P.Arithmetic.L.LineClassChartData

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {R S : Type} [CommRing R] [CommRing S] {φ : Type}

namespace ScaledChartTables

variable (t : ScaledChartTables s φ R) (c : LineSelection s φ) (b : ChartBranchData s R)

theorem map_map3 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.filtrationRingMap f).filtrationRingMap g = t.filtrationRingMap (g.comp f) := by
  cases t
  simp only [filtrationRingMap, EquationTraceTable.map_map2, RingHom.comp_apply]

theorem constraint_coeffs_finite (i : φ) : (t.selectiveStack c b i).Finite := by
  exact (Set.Finite.biUnion (Set.toFinite _) fun η _ => (t.table i η).constraintCoeffs_finite).insert _

theorem constraint_coeffs_map (f : R →+* S) (i : φ) : (t.filtrationRingMap f).selectiveStack c (b.filtrationRingMap f) i =
    f '' t.selectiveStack c b i := by
  simp only [selectiveStack, filtrationRingMap, ChartBranchData.filtrationRingMap,
      EquationTraceTable.constraintCoeffs_map2, Set.image_insert_eq, Set.image_iUnion₂,
    map_pow]

theorem exists_finite_subring_data [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : ScaledChartTables s φ A, t'.filtrationRingMap A.subtype = t := by
  refine ⟨(⋃ i, ⋃ η, (t.table i η).constraintCoeffs) ∪ ⋃ i, Set.range (t.scale i),
    (Set.finite_iUnion fun i => Set.finite_iUnion fun η => (t.table i η).constraintCoeffs_finite).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  choose table' hTableSpec using fun i η => EquationTraceTable.exists_lift_of_coeffs_subset2 (A := A) (t := t.table i η)
    fun x hx => hA (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
  refine ⟨⟨fun i j => ⟨t.scale i j, hA (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩, table'⟩, ?_⟩
  cases t
  simp only [filtrationRingMap, hTableSpec, Subring.coe_subtype]

variable {t c b}

theorem Valid2.map (hb : b.Valid2) (h : t.Valid2 c b) (f : R →+* S) :
    (t.filtrationRingMap f).Valid2 c (b.filtrationRingMap f) := by
  intro i η hη
  have := (h i η hη).map (s.line_degree_pos η) (ChartBranchData.line_data_generator_change_conditions hb.branch _ η) f
  rw [← ChartBranchData.line_data_map] at this
  exact this

theorem Valid2.of_jointly_injective_maps {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : JointlyDetectsZero f) (hb : b.Valid2)
    (h : ∀ o, (t.filtrationRingMap (f o)).Valid2 c (b.filtrationRingMap (f o))) : t.Valid2 c b := by
  intro i η hη
  refine EquationTraceTable.TableCompatibility.of_jointly_injective_maps hf (s.line_degree_pos η)
      (ChartBranchData.line_data_generator_change_conditions hb.branch _ η) fun o => ?_
  rw [← ChartBranchData.line_data_map]
  exact h o i η hη

end ScaledChartTables

namespace LineClassChart

variable (t : LineClassChart s φ R) (c : LineClassSelection s φ)

theorem map_map3 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.filtrationRingMap f).filtrationRingMap g = t.filtrationRingMap (g.comp f) := by
  cases t
  simp only [filtrationRingMap, ChartBranchData.map_map3, ScaledChartTables.map_map3, RingHom.comp_apply]

theorem constraint_coeffs_finite (i : φ) : (t.selectiveStack c i).Finite := by
  exact ((t.classes.constraint_coeffs_finite c.toLineSelection t.base i).union (Set.finite_range _)).union (Set.finite_range _)

theorem constraint_coeffs_map (f : R →+* S) (i : φ) : (t.filtrationRingMap f).selectiveStack c i = f '' t.selectiveStack c i := by
  simp only [selectiveStack, Set.image_union, ← Set.range_comp]
  rw [show (t.filtrationRingMap f).classes = t.classes.filtrationRingMap f from rfl, show (t.filtrationRingMap f).base =
      t.base.filtrationRingMap f from rfl,
    ScaledChartTables.constraint_coeffs_map]
  rfl

theorem distinguished_factor_map (f : R →+* S) (i : φ) : (t.filtrationRingMap f).convolveMatrix c i = f (t.convolveMatrix c i) := by
  simp only [convolveMatrix, filtrationRingMap, ChartBranchData.filtrationRingMap, map_mul, map_pow]

theorem exists_finite_subring_data [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : LineClassChart s φ A, t'.filtrationRingMap A.subtype = t := by
  obtain ⟨AlgebraicIntegers, hFamilyAux, hb⟩ := t.base.exists_finite_subring_data
  obtain ⟨transport2, hZc, hc⟩ := t.classes.exists_finite_subring_data
  refine ⟨AlgebraicIntegers ∪ transport2 ∪ (⋃ i, Set.range (t.θ i)) ∪ ⋃ i, Set.range (t.M i),
    ((hFamilyAux.union hZc).union (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨c', hc'⟩ := hc A fun x hx => hA (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨⟨b', c', fun i j => ⟨t.θ i j, hA (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩)))⟩,
    fun i j => ⟨t.M i j, hA (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩⟩, ?_⟩
  cases t
  simp only [filtrationRingMap, hb', hc', Subring.coe_subtype]

variable {t c}

theorem Valid2.distinguished_factor_is_unit (h : t.Valid2 c) (i : φ) : IsUnit (t.convolveMatrix c i) := by
  exact (IsUnit.of_mul_eq_one_right _ h.base.mulInvU).mul ((IsUnit.of_mul_eq_one_right _ h.base.mulInvQ).pow _)

theorem Valid2.map (h : t.Valid2 c) (f : R →+* S) : (t.filtrationRingMap f).Valid2 c := by
  refine ⟨h.base.map f, h.classes.map h.base f, fun i => ?_, fun i a => ?_, fun i j hj hj' => ?_, fun i a => ?_⟩
  · simp only [filtrationRingMap, ScaledChartTables.filtrationRingMap, h.scaleInrTrue, map_one]
  · simp only [filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap,
      ← map_mul, ← map_pow, h.thetaMulScale]
  · simp only [filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap,
      ← map_pow, h.weightRange i j hj hj']
  · have := congrArg f (h.dual i a)
    simp only [map_sum, map_mul, map_pow, apply_ite f, map_zero] at this
    simpa only [filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap,
        EquationTraceTable.filtrationRingMap, coeff_map] using this

theorem Valid2.of_jointly_injective_maps {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : JointlyDetectsZero f) (h : ∀ o, (t.filtrationRingMap (f o)).Valid2 c) : t.Valid2 c := by
  have hb : t.base.Valid2 := ChartBranchData.Valid2.of_jointly_injective_maps hf fun o => (h o).base
  refine ⟨hb, ScaledChartTables.Valid2.of_jointly_injective_maps hf hb fun o => (h o).classes, fun i => hf.eq fun o => ?_,
    fun i a => hf.eq fun o => ?_, fun i j hj hj' => hf.eq fun o => ?_, fun i a => hf.eq fun o => ?_⟩
  · have := (h o).scaleInrTrue i
    simp only [filtrationRingMap, ScaledChartTables.filtrationRingMap] at this
    rw [this, map_one]
  · have := (h o).thetaMulScale i a
    simp only [filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap, ← map_mul, ← map_pow] at this
    exact this
  · have := (h o).weightRange i j hj hj'
    simp only [filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap, ← map_pow] at this
    exact this
  · have := (h o).dual i a
    simp only [filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap,
        EquationTraceTable.filtrationRingMap, coeff_map] at this
    simp only [map_sum, map_mul, map_pow, apply_ite (f o), map_zero]
    exact this

end LineClassChart

end ArithmeticCore.FrobeniusProjectiveFiltration
