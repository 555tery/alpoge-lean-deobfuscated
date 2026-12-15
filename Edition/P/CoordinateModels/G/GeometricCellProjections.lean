/- Reading edition
Identifies measurable cell projections with indicator operators, computes their
complementary ranges, and expresses projections of finite intersections as products.
-/

module

public import P.CoordinateModels.G.GaussianIntervalGradingAndLift
public import P.CoordinateModels.C.CommutingProductsOverGradings

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open AuxiliaryTheory.PrimeCoordinates

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteRankModel.{0}
    (PrimeFieldClosure2 p)} {κ : ℝ}

namespace GeometricPoint2
variable (X : GeometricPoint2 p Ω j κ) {E : Set (logT B)}

theorem cell_proj_idempotent (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.cell_projection_spec.2.1 E E hE hE, Set.inter_self]

theorem endoRange_cell_proj (hE : MeasurableSet E) : endoRange (X.e E) = X.C.cell E := X.cell_projection_spec.2.2.2.1 E hE

theorem endoRange_one_sub_cell_proj (hE : MeasurableSet E) : endoRange (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.cell_projection_spec.1, ← Set.union_compl_self E, X.cell_projection_spec.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.endoRange_cell_proj hE.compl]

theorem commute_cell_proj_of_stab (hE : MeasurableSet E) {φ : Compatibility Ω} (h : Stab φ (X.C.cell E)) (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commute_of_stab_compl_ranges (X.cell_proj_idempotent hE) (X.endoRange_cell_proj hE ▸ h) (X.endoRange_one_sub_cell_proj hE ▸ h')

theorem cell_proj_eq_indicator_operator (hE : MeasurableSet E) : X.e E = funCalc X.C (E.indicator 1) := by
  have hIndicatorCell : ∀ F : Set (logT B), MeasurableSet F → endoRange (funCalc X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [endoRange_funCalc (.indicator3 hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - funCalc X.C (E.indicator 1) = funCalc X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← funCalc_add (.indicator3 hE.compl) (.indicator3 hE), Set.indicator_compl_add_self, funCalc_one]
  refine SubmoduleModel.projector_eq_of_ranges_eq (X.cell_proj_idempotent hE) ?_ ((X.endoRange_cell_proj hE).trans
      (hIndicatorCell E hE).symm) ?_
  · rw [← funCalc_mul (.indicator3 hE) (.indicator3 hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.endoRange_one_sub_cell_proj hE).trans (hIndicatorCell _ hE.compl).symm

theorem cell_proj_list_inter {σ : Type} {F : σ → Set (logT B)} (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.cell_projection_spec.1
  | cons β l ih =>
    have measurable_coe_real : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.cell_projection_spec.2.1 _ _ (hF β) measurable_coe_real]
    exact congrArg _ (Set.ext fun ω => by simp)

theorem first_coord_measurable_memLp (β : B) : IsL2Measurable X.C fun ω => (ω β).1 where
  measurable_coe_real := by fun_prop
  mem := by
    rw [X.law, coordinateFamily]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))

theorem weight_cell_proj_of_coord_steps {N : B → GradingRep Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (down2 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).down2.step a) (D : ℕ) (k : B → ℤ) :
    X.e (grading_rep (p := p) D k) = orderedProd fun β => (N β).prob p D (k β) := by
  have line : ∀ i, MeasurableSet {a | scaledFloor p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have measurable_coe_real : ∀ β, MeasurableSet {ω : logT B | scaledFloor p D (ω β).1 = k β} := fun β =>
      (X.first_coord_measurable_memLp β).measurable_coe_real (line _)
  have one : ∀ β, (N β).prob p D (k β) = X.e {ω | scaledFloor p D (ω β).1 = k β} := fun β => by
    rw [← ofL2_eq (X.first_coord_measurable_memLp β) (up β) (down2 β), GradingRep.prob,
        ofL2_calc _ (.indicator3 (line _)), X.cell_proj_eq_indicator_operator (measurable_coe_real β)]
    rfl
  simp only [one]
  rw [orderedProd, ← X.cell_proj_list_inter measurable_coe_real]
  exact congrArg _ (Set.ext fun ω => by simp [grading_rep, scaledFloor])
end GeometricPoint2

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
