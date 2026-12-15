/- Reading edition
Constructs a projective model of the split torus, identifies its points with tuples of
units and proves its logarithmic forms are spanning and closed.
-/

module
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace SplitTorus
variable {k : Type} [Field k] {t : ℕ}

def unitIndex (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).succ

def inverseIndex (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).succ

theorem index_cases (l : Fin (t + t + 1)) : l = 0 ∨ (∃ i, l = unitIndex i) ∨ ∃ i, l = inverseIndex i := by
  induction l using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.addCases with
    | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem unit_index_ne_zero (i : Fin t) : unitIndex i ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem inverse_index_ne_zero (i : Fin t) : inverseIndex i ≠ 0 := Fin.succ_ne_zero _

theorem ext_by_coordinate_blocks {α : Type} {f g : Fin (t + t + 1) → α} (h0 : f 0 = g 0) (hu : ∀ i, f (unitIndex i) = g (unitIndex i))
    (hWitness : ∀ i, f (inverseIndex i) = g (inverseIndex i)) : f = g := by
  funext l
  rcases index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h0, hu i, hWitness i]

def torusCoords {L : Type} [Field L] (w : Fin t → Lˣ) : Fin (t + t + 1) → L :=
  Fin.cons 1 (Fin.append (fun i => (w i : L)) fun i => ((w i)⁻¹ : Lˣ))

section coords
variable {L : Type} [Field L] (w : Fin t → Lˣ)
@[simp] theorem restrict_coordinates_zero : torusCoords w 0 = 1 := rfl
@[simp] theorem restrict_coordinates_unit_index (i : Fin t) : torusCoords w (unitIndex i) = w i := by
  simp [torusCoords, unitIndex]
@[simp] theorem restrict_coordinates_inverse_index (i : Fin t) : torusCoords w (inverseIndex i) = ((w i : L))⁻¹ := by
  simp only [torusCoords, inverseIndex, Fin.cons_succ, Fin.append_right, Units.val_inv_eq_inv_val]
end coords

def swap : Fin (t + t + 1) → Fin (t + t + 1) :=
  Fin.cons (0 : Fin (t + t + 1)) (Fin.append (fun i => inverseIndex i) fun i => unitIndex i : Fin (t + t) → Fin (t + t + 1))

@[simp] theorem swap_zero : swap (0 : Fin (t + t + 1)) = 0 := rfl
@[simp] theorem swap_unit_index (i : Fin t) : swap (unitIndex i) = inverseIndex i := by simp [swap, unitIndex]
@[simp] theorem swap_inverse_index (i : Fin t) : swap (inverseIndex i) = unitIndex i := by
  simp only [swap, inverseIndex, Fin.cons_succ, Fin.append_right]

variable (k t)

def equations : Fin t → MvPolynomial (Fin (t + t + 1)) k :=
  fun i => X (unitIndex i) * X (inverseIndex i) - X 0 ^ 2

theorem equations_homogeneous : Homogeneous2 (equations k t) := fun _ =>
  ⟨2, ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)⟩

def boundaryIndices (b : Fin (t + t + 1)) : Finset (Fin (t + t + 1)) := if b = 0 then ∅ else Finset.univ

def coeff (a : Fin t) (b l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1)) k :=
  if l = unitIndex a then (if b = 0 then X (inverseIndex a) else X b) else if l = 0 then -X b else 0

variable {k t}

theorem boundary_indices_empty_iff {b : Fin (t + t + 1)} : boundaryIndices t b = ∅ ↔ b = 0 := by
  unfold boundaryIndices
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => absurd h' Finset.univ_nonempty.ne_empty, fun h' => absurd h' h⟩

theorem interior_iff_zero_coord_ne_zero {L : Type} [Field L] {x : Fin (t + t + 1) → L} : Interior2 (boundaryIndices t) x ↔ x 0 ≠ 0 := by
  refine ⟨fun ⟨o, ho, h⟩ => ?_, fun h => ⟨0, boundary_indices_empty_iff.2 rfl, h⟩⟩
  rwa [boundary_indices_empty_iff.1 ho] at h

section values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (t + t + 1) → L}

theorem aeval_equations (i : Fin t) :
    aeval x (equations k t i) = x (unitIndex i) * x (inverseIndex i) - x 0 ^ 2 := by
  simp [equations]

theorem coord_ne_zero_of_equations (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (l : Fin (t + t + 1)) : x l ≠ 0 := by
  rcases index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h0
  · intro h
    have := hx i
    rw [aeval_equations, h, zero_mul, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    have := hx i
    rw [aeval_equations, h, mul_zero, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem log_value_eq_ratio_sub_ratio (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (a : Fin t) (b : Fin (t + t + 1))
    (hb : x b ≠ 0) (y : Fin (t + t + 1) → L) :
    logValue2 1 (coeff k t a b) (boundaryIndices t b) b x y = y (unitIndex a) / x (unitIndex a) - y 0 / x 0 := by
  have hu := coord_ne_zero_of_equations hx h0 (unitIndex a)
  have he := hx a
  rw [aeval_equations] at he
  have hu0 : (0 : Fin (t + t + 1)) ≠ unitIndex a := (unit_index_ne_zero a).symm
  unfold logValue2
  rw [Fintype.sum_eq_add (unitIndex a) 0 (unit_index_ne_zero a) fun l hl => by simp [coeff, hl.1, hl.2]]
  by_cases hNonneg6 : b = 0
  · subst hNonneg6
    simp only [coeff, if_true, boundaryIndices, Finset.notMem_empty, if_false, hu0, aeval_X, map_neg]
    have hWitness : x (inverseIndex a) = x 0 ^ 2 / x (unitIndex a) := by
      rw [eq_div_iff hu]
      linear_combination he
    rw [hWitness]
    field_simp
    ring
  · simp only [coeff, hNonneg6, hu0, if_true, if_false, boundaryIndices, Finset.mem_univ, aeval_X, map_neg]
    field_simp
    ring

end values

variable (k t) in
abbrev forms2 : importedLogForms (equations k t) where
  M := 1
  g := t
  c := coeff k t
  Λ := boundaryIndices t
  homogeneous a b l := by
    unfold coeff
    split_ifs
    exacts [isHomogeneous_X k _, isHomogeneous_X k _, (isHomogeneous_X k _).neg, isHomogeneous_zero _ _ _]
  unit _ _ _ x hx hi _ _ l _ := coord_ne_zero_of_equations hx (interior_iff_zero_coord_ne_zero.1 hi) l
  linearRelation2 _ _ _ x hx hi a b hb := by
    have h0 := interior_iff_zero_coord_ne_zero.1 hi
    rw [log_value_eq_ratio_sub_ratio hx h0 a b hb, div_self (coord_ne_zero_of_equations hx h0 _), div_self h0, sub_self]
  glue _ _ _ x y hxy hi a b b' hb hb' := by
    have hx : ∀ i, aeval x (equations k t i) = 0 := fun i => (hxy.2 i).1
    have h0 := interior_iff_zero_coord_ne_zero.1 hi
    rw [log_value_eq_ratio_sub_ratio hx h0 a b hb, log_value_eq_ratio_sub_ratio hx h0 a b' hb']


section points
variable {L : Type} [Field L] [Algebra k L]

theorem aeval_equations_restrict_coords (w : Fin t → Lˣ) (i : Fin t) : aeval (torusCoords w) (equations k t i) = 0 := by
  simp [aeval_equations]

theorem exists_units_of_normalized_coords {x : Fin (t + t + 1) → L} (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 = 1) :
    ∃ w : Fin t → Lˣ, x = torusCoords w := by
  have hNonzero := coord_ne_zero_of_equations hx (by rw [h0]; exact one_ne_zero)
  refine ⟨fun i => Units.mk0 _ (hNonzero (unitIndex i)), ext_by_coordinate_blocks (by simp [h0]) (fun i => by simp) fun i => ?_⟩
  have := hx i
  rw [aeval_equations, h0, one_pow, sub_eq_zero] at this
  rw [restrict_coordinates_inverse_index, Units.val_mk0]
  exact eq_inv_of_mul_eq_one_right this

theorem restrict_coordinates_injective : Function.Injective (torusCoords (t := t) (L := L)) := fun w w' h =>
  funext fun i => Units.ext (by simpa using congrFun h (unitIndex i))

theorem in_chart_iff {o : Fin (t + t + 1)} {x : Fin (t + t + 1) → L} :
    (forms2 k t).InChart2 o x ↔ o = 0 ∧ x 0 = 1 ∧ ∀ i, aeval x (equations k t i) = 0 := by
  refine ⟨fun ⟨ho, h1, h2⟩ => ?_, ?_⟩
  · obtain rfl := boundary_indices_empty_iff.1 ho
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨boundary_indices_empty_iff.2 rfl, h1, h2⟩

variable (k) in
theorem exists_point_of_units (w : Fin t → Lˣ) : ∃ P : (forms2 k t).RationalPoint2 L, P.Has2 (torusCoords w) :=
  importedLogForms.RationalPoint2.exists_point_of_equations (equations_homogeneous k t) (aeval_equations_restrict_coords w) (interior_iff_zero_coord_ne_zero.2 (by simp))

variable (k) in
def toRationalPoint2 (w : Fin t → Lˣ) : (forms2 k t).RationalPoint2 L := (exists_point_of_units k w).choose

variable (k) in
theorem to_points_has_coords (w : Fin t → Lˣ) : (toRationalPoint2 k w).Has2 (torusCoords w) := (exists_point_of_units k w).choose_spec

theorem normalized_coords_eq {P : (forms2 k t).RationalPoint2 L} {w : Fin t → Lˣ} {x : Fin (t + t + 1) → L}
    (hw : P.Has2 (torusCoords w)) (hx : P.Has2 x) (h0 : x 0 = 1) : x = torusCoords w := by
  obtain ⟨c, -, rfl⟩ := hw.exists_finite_approx_smul hx
  have hc : c = 1 := by simpa using h0
  simp [hc]

variable (k) in
theorem to_points_bijective : Function.Bijective (toRationalPoint2 k (t := t) (L := L)) := by
  refine ⟨fun w w' h => ?_, fun P => ?_⟩
  · have h' : (toRationalPoint2 k w).Has2 (torusCoords w') := by rw [h]; exact to_points_has_coords k w'
    exact (restrict_coordinates_injective (normalized_coords_eq (to_points_has_coords                      k w) h' (by simp))).symm
  · obtain ⟨o, x, hx, hP⟩ := importedLogForms.RationalPoint2.exists_normalized_rep (equations_homogeneous k t) P
    obtain ⟨rfl, h0, he⟩ := in_chart_iff.1 hx
    obtain ⟨w, rfl⟩ := exists_units_of_normalized_coords he h0
    exact ⟨w, (to_points_has_coords k w).ext hP⟩

variable (k L) in
def pointsEquivAdditiveUnits : (forms2 k t).RationalPoint2 L ≃ Additive (Fin t → Lˣ) :=
  (Equiv.ofBijective _ (to_points_bijective k)).symm.trans Additive.ofMul

theorem change_point_equiv_symm_of_mul (w : Fin t → Lˣ) : (pointsEquivAdditiveUnits k L).symm (.ofMul w) = toRationalPoint2 k w := rfl

theorem has_coords_change_point_equiv (P : (forms2 k t).RationalPoint2 L) : P.Has2 (torusCoords (Additive.toMul (pointsEquivAdditiveUnits k L P))) := by
  have h := to_points_has_coords k (Additive.toMul (pointsEquivAdditiveUnits k L P))
  rwa [← change_point_equiv_symm_of_mul, ofMul_toMul, Equiv.symm_apply_apply] at h

theorem change_point_equiv_eq_iff {P : (forms2 k t).RationalPoint2 L} {w : Fin t → Lˣ} :
    pointsEquivAdditiveUnits k L P = .ofMul w ↔ P.Has2 (torusCoords w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using has_coords_change_point_equiv P
  · rw [Equiv.apply_eq_iff_eq_symm_apply, change_point_equiv_symm_of_mul]
    exact ((to_points_has_coords k w).ext h).symm

variable (k L) in
def pointAddCommGroup : AddCommGroup ((forms2 k t).RationalPoint2 L) := (pointsEquivAdditiveUnits k L).addCommGroup

theorem mul_swapped_coords_eq_div (w w' : Fin t → Lˣ) : (fun l => torusCoords w l * torusCoords w' (swap l)) = torusCoords (w / w') :=
  ext_by_coordinate_blocks (by simp) (fun i => by simp [div_eq_mul_inv]) fun i => by simp [div_eq_mul_inv, mul_comm]

theorem value_torus_coords_eq_log_derivative (w : Fin t → Lˣ) (a : Fin t) (D : Derivation k L L) :
    (forms2 k t).value2 a 0 (torusCoords w) D = (w a : L)⁻¹ * D (w a) := by
  have hu0 : (0 : Fin (t + t + 1)) ≠ unitIndex a := (unit_index_ne_zero a).symm
  show ∑ l, aeval (torusCoords w) (coeff k t a 0 l) * D (torusCoords w l) = _
  rw [Fintype.sum_eq_add (unitIndex a) 0 (unit_index_ne_zero a) fun l hl => by simp [coeff, hl.1, hl.2]]
  simp [coeff, hu0]

theorem log_derivative_div (D : Derivation k L L) {p q : L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q)⁻¹ * D (p / q) = p⁻¹ * D p - q⁻¹ * D q := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end points

variable (k t) in
def divisionLaw (_ : Fin 1) (l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1) ⊕ Fin (t + t + 1)) k :=
  X (Sum.inl l) * X (Sum.inr (swap l))

variable (k t) in
def groupLaw : (forms2 k t).importedGroupLaw where
  group L _ _ := pointAddCommGroup k L
  n := 1
  law := divisionLaw k t
  complete L _ _ P Q x y hP hQ := by
    refine ⟨0, 0, ?_⟩
    simp only [divisionLaw, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, swap_zero]
    exact mul_ne_zero (interior_iff_zero_coord_ne_zero.1 hP.has_open_chart) (interior_iff_zero_coord_ne_zero.1 hQ.has_open_chart)
  sound L _ _ P Q x y hP hQ j _ _ := by
    obtain ⟨c, hc, rfl⟩ := (has_coords_change_point_equiv P).exists_finite_approx_smul hP
    obtain ⟨d, hd, rfl⟩ := (has_coords_change_point_equiv Q).exists_finite_approx_smul hQ
    have h : (fun l => aeval (Sum.elim (c • torusCoords (Additive.toMul (pointsEquivAdditiveUnits k L P)))
        (d • torusCoords (Additive.toMul (pointsEquivAdditiveUnits k L Q)))) (divisionLaw k t j l)) =
        (c * d) • torusCoords (Additive.toMul (pointsEquivAdditiveUnits k L P) / Additive.toMul (pointsEquivAdditiveUnits k L Q)) := by
      rw [← mul_swapped_coords_eq_div]
      funext l
      simp only [divisionLaw, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (to_points_has_coords k _).smul (mul_ne_zero hc hd)
  invariant L _ _ P Q x y z o o' chartIdx hP hQ hz hx hy hInput5 a D := by
    obtain ⟨rfl, hx0, -⟩ := in_chart_iff.1 hx
    obtain ⟨rfl, hy0, -⟩ := in_chart_iff.1 hy
    obtain ⟨rfl, hZero, -⟩ := in_chart_iff.1 hInput5
    have hR : ((pointAddCommGroup k L).sub P Q).Has2
        (torusCoords (Additive.toMul (pointsEquivAdditiveUnits k L P) / Additive.toMul (pointsEquivAdditiveUnits k L Q))) := to_points_has_coords k _
    rw [normalized_coords_eq (has_coords_change_point_equiv P) hP hx0, normalized_coords_eq (has_coords_change_point_equiv Q) hQ hy0,
      normalized_coords_eq hR hz hZero]
    rw [value_torus_coords_eq_log_derivative, value_torus_coords_eq_log_derivative, value_torus_coords_eq_log_derivative]
    simp only [Pi.div_apply, Units.val_div_eq_div_val]
    exact log_derivative_div D (Units.ne_zero _) (Units.ne_zero _)

theorem forms_spanning : (forms2 k t).Spanning2 := by
  intro L _ _ o x hx D hD l
  obtain ⟨rfl, h0, he⟩ := in_chart_iff.1 hx
  obtain ⟨w, rfl⟩ := exists_units_of_normalized_coords he h0
  have hu : ∀ i, D (w i : L) = 0 := fun i => by
    have h := hD i
    rw [value_torus_coords_eq_log_derivative] at h
    simpa using h
  rcases index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [hu]
  · simp [Derivation.leibniz_inv, hu]

theorem forms_closed : (forms2 k t).Closed2 := by
  intro L _ _ o x hx a D D'
  obtain ⟨rfl, h0, he⟩ := in_chart_iff.1 hx
  obtain ⟨w, rfl⟩ := exists_units_of_normalized_coords he h0
  simp only [value_torus_coords_eq_log_derivative, Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

end SplitTorus

open SplitTorus in
theorem exists_group_law_and_units_equiv (k : Type) [Field k] (t : ℕ) :
    ∃ G : (forms2 k t).importedGroupLaw, (forms2 k t).Spanning2 ∧ (forms2 k t).Closed2 ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.RationalPoint2 L ≃+ Additive (Fin t → Lˣ),
        ∀ P w, e P = .ofMul w ↔ P.Has2 (torusCoords w) := by
  refine ⟨groupLaw k t, forms_spanning, forms_closed, fun L _ _ => ⟨{ pointsEquivAdditiveUnits k L with map_add' := ?_ },
    fun P w => change_point_equiv_eq_iff⟩⟩
  intro P Q
  exact (pointsEquivAdditiveUnits k L).apply_symm_apply _

end ArithmeticResults.LogCotangent2
