/- Reading edition
Compare the public definitions with their counterparts in the proof library for Bogomolov
Miyaoka Yau.
-/

import Statements.BogomolovMiyaokaYau
import P.SurfaceInequalities.C.ComputableBmyCurveBounds
import P.SurfaceInequalities.R.RationalCurveModelExistence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace ParshinBridge

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

theorem eq_forms_on : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn = @ArithmeticCore.SmoothCurveData.formsOn2 := rfl
theorem eq_constants : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants = @ArithmeticCore.SmoothCurveData.constants2 := rfl
theorem eq_local_ring : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing = @ArithmeticCore.SmoothCurveData.localRing2 := rfl
theorem eq_power : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power = @ArithmeticCore.SmoothCurveData.power2 := rfl
theorem eq_pluriforms_on : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.pluriformsOn = @ArithmeticCore.SmoothCurveData.pluriformsOn2 := rfl
theorem eq_has_value : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.HasValue = @ArithmeticCore.SmoothCurveData.HasComplexValue := rfl
theorem eq_jacobian_with : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith = @ArithmeticCore.SmoothCurveData.jacobianDet2 := rfl
theorem eq_is_dualising : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising = @ArithmeticCore.SmoothCurveData.IsDualising2 := rfl
theorem eq_is_nodal : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal = @ArithmeticCore.SmoothCurveData.IsNodal2 := rfl
theorem eq_plane_ring : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing = @ArithmeticCore.SmoothCurveData.PlaneCurveRing := rfl
theorem eq_is_chart : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsAffineChart := rfl
theorem eq_wedge_index : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeIndex = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.wedgeIndex2 := rfl
theorem eq_node_ring : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.nodeRing := rfl
theorem eq_is_node : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsNode = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsNode2 := rfl
theorem eq_is_thick : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsThick = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsThick2 := rfl
theorem eq_node : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Node = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.Node2 := rfl
theorem eq_local : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Local = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.LocalData := rfl
theorem eq_rho : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.genusBound3 := rfl
theorem eq_node_sum : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nodeSum = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.nodeSum2 := rfl

variable {F : Type} [Field F]

def up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : ArithmeticCore.SmoothCurveData F :=
  @ArithmeticCore.SmoothCurveData.mk F _ C.X C.hom C.smooth C.proper C.integral

def down (C : ArithmeticCore.SmoothCurveData F) : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F :=
  @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem up_down (C : ArithmeticCore.SmoothCurveData F) : up (down C) = C := rfl
theorem down_up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : down (up C) = C := rfl

theorem forall_smooth_curve_iff {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : ArithmeticCore.SmoothCurveData F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∀ C, p C) ↔ ∀ C, q C :=
  ⟨fun H C => (h (down C)).mp (H (down C)), fun H C => (h C).mpr (H (up C))⟩

theorem exists_smooth_curve_iff {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : ArithmeticCore.SmoothCurveData F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∃ C, p C) ↔ ∃ C, q C :=
  ⟨fun ⟨C, H⟩ => ⟨_, (h C).mp H⟩, fun ⟨C, H⟩ => ⟨down C, (h _).mpr H⟩⟩

section
variable (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F)

theorem eq_forms : C.forms = (up C).forms2 := rfl
theorem eq_genus : C.genus = (up C).genus2 := rfl
theorem eq_pluriforms : C.pluriforms = (up C).pluriforms2 := rfl
theorem eq_mass : C.mass = (up C).mass2 := rfl
theorem eq_restrict : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.genericPointMap2 F _ (up C) := rfl
theorem eq_is_generator : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsLocalDifferentialGenerator2 F _ (up C) := rfl
theorem curve_integral_definition_eq : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.curve_coordinates_integral_over_x F _ (up C) := rfl
theorem eq_wedge_norm : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.wedgeNorm2 F _ (up C) := rfl
theorem eq_global_sections : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalSections F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.integralDifferentialLattice F _ (up C) := rfl
theorem eq_base_change {E : Type} [Field E] [Algebra F E] (C' : BogomolovMiyaokaYau.Arithmetic.SmoothCurve E) :
    @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsBaseChange F _ C E _ _ C' = @ArithmeticCore.SmoothCurveData.IsBaseChange2 F _ (up C) E _ _ (up C') := rfl

theorem eq_is_model : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsAdaptedModel F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem eq_is_frame : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsFrame F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsFrame2 F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem eq_is_stable : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable F _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsStable2 F _ (up C) := by
  funext
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.IsStable2
  rewrite [eq_is_model C]
  rfl

variable [NumberField F]

theorem eq_det_degree : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.detDegree F _ _ C = @ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.detDegree2 F _ _ (up C) := rfl

theorem eq_nu : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu C = ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.minNodeCount (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.minNodeCount
  rewrite [eq_is_model C]
  rfl

theorem eq_tau : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau C = ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.localNodeContribution (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.localNodeContribution
  rewrite [eq_is_model C]
  rfl

end

theorem bounds_with_iff (g d : ℕ) (ε A : ℝ) : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.BoundsWith2 g d ε A := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.BoundsWith2 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.ForAllCurveBaseChanges
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => forall_smooth_curve_iff fun C => forall_smooth_curve_iff fun C' => ?_
  try beta_reduce
  rewrite [eq_is_stable C', eq_is_frame C', eq_det_degree C', eq_nu C, eq_tau C, eq_genus C, eq_node_sum]
  exact Iff.rfl

theorem computable_bounds_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.ComputableBmyBound := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.ComputableBmyBound
  refine exists_congr fun A => and_congr Iff.rfl ?_
  exact forall₄_congr fun g d n ε => imp_congr Iff.rfl (imp_congr Iff.rfl (bounds_with_iff g d ε _))

theorem section_identities_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.SectionIdentities2 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.SectionIdentities2 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.ForModels2
  refine forall₃_congr fun E _ _ => forall_smooth_curve_iff fun C => ?_
  try beta_reduce
  rewrite [eq_is_model C]
  exact Iff.rfl

theorem degree_identities_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FrameDegreeProperties := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FrameDegreeProperties BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.ForModels2
  refine forall₃_congr fun E _ _ => forall_smooth_curve_iff fun C => ?_
  try beta_reduce
  rewrite [eq_is_model C, eq_is_frame C, eq_det_degree C, eq_wedge_norm C, curve_integral_definition_eq C, eq_mass C]
  exact Iff.rfl

theorem node_identities_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.NodeIdentities2 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.NodeIdentities2
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => forall_smooth_curve_iff fun C => ?_
  try beta_reduce
  rewrite [eq_is_model C]
  exact Iff.rfl

theorem rank_eq_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.RankEq2 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.RankEq2 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.ForAllCurveBaseChanges
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => forall_smooth_curve_iff fun C => forall_smooth_curve_iff fun C' => ?_
  try beta_reduce
  rewrite [eq_is_model C', eq_genus C]
  exact Iff.rfl

theorem fibre_identities_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FibreIdentities2 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FibreIdentities2
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => forall_smooth_curve_iff fun C => ?_
  try beta_reduce
  rewrite [eq_is_model C]
  exact Iff.rfl

theorem global_model_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ↔ ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.GlobalModel2 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.GlobalModel2
  refine exists_smooth_curve_iff fun C => ?_
  try beta_reduce
  rewrite [eq_is_stable C, eq_genus C]
  exact Iff.rfl

theorem iff : BogomolovMiyaokaYau.Statement ↔
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.ComputableBmyBound ∧
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.SectionIdentities2 ∧
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FrameDegreeProperties ∧
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.NodeIdentities2 ∧
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.RankEq2 ∧
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FibreIdentities2 ∧
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.GlobalModel2 :=
  and_congr computable_bounds_iff <|
  and_congr section_identities_iff <|
  and_congr degree_identities_iff <|
  and_congr node_identities_iff <|
  and_congr rank_eq_iff <|
  and_congr fibre_identities_iff <|
  global_model_iff

end ParshinBridge

end
