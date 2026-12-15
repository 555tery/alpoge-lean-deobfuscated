/- Reading edition
Constructs universal length-two Witt evaluations and lifted curve realizations, then
proves nonvanishing of a basis pairing under explicit weight and characteristic bounds.
-/

module
public import P.Arithmetic.C.ChartBranchRealizationAndFrameValues
public import P.Arithmetic.W.WittRealizationEvaluationFiltration
public import P.Arithmetic.C.ChartBranchDataFunctoriality
public import P.Arithmetic.L.LiftedChartBranchFunctionalFormula
public import P.Arithmetic.P.PluricanonicalProductSpanning

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def WittPoint.truncatedRealization (x : WittPoint p A) : A →+* WittTwo p (PrimeCoordinates.PrimeFieldClosure p) := trunc.comp x

theorem WittPoint.firstCoeff_comp_truncatedRealization (x : WittPoint p A) : firstCoeff.comp x.truncatedRealization = x.residueMap8 := by
  ext a
  simp [WittPoint.truncatedRealization, WittPoint.residueMap8, WittVector.constantCoeff_apply]

theorem exists_universal_wittTwo_eval (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    ∃ g : A →+* WittTwo p (RealizationFunctionRing p A), (∀ a, firstCoeff (g a) = residueEvaluation p a) ∧
      (∀ a, secondCoeff (g a) = firstWittCoeffFn p a) ∧
      ∀ x : WittPoint p A, (mapLattice (Pi.evalRingHom (fun _ => PrimeCoordinates.PrimeFieldClosure p) x)).comp g = x.truncatedRealization := by
  let ev : WittPoint p A → WittTwo p (RealizationFunctionRing p A) →+* WittTwo p (PrimeCoordinates.PrimeFieldClosure p) :=
    fun x => mapLattice (Pi.evalRingHom (fun _ => PrimeCoordinates.PrimeFieldClosure p) x)
  have key : ∀ u v : WittTwo p (RealizationFunctionRing p A), (∀ x, ev x u = ev x v) → u = v := by
    intro u v h
    refine ext_coeffs (funext fun x => ?_) (funext fun x => ?_)
    · simpa [ev] using congrArg firstCoeff (h x)
    · simpa [ev] using congrArg secondCoeff (h x)
  let f : A → WittTwo p (RealizationFunctionRing p A) := fun a => ofCoeffs (residueEvaluation p a) (firstWittCoeffFn p a)
  have hf : ∀ x a, ev x (f a) = trunc (x a) := fun x a =>
    ext_coeffs (by simp [ev, f]) (by simp [ev, f, firstWittCoeffFn])
  refine ⟨{ toFun := f
            map_one' := key _ _ fun x => by rw [hf, map_one, map_one, map_one]
            map_mul' := fun a b => key _ _ fun x => by rw [hf, map_mul, map_mul, map_mul, hf, hf]
            map_zero' := key _ _ fun x => by rw [hf, map_zero, map_zero, map_zero]
            map_add' := fun a b => key _ _ fun x => by rw [hf, map_add, map_add, map_add, hf, hf] },
    fun a => by simp [f], fun a => by simp [f], fun x => RingHom.ext fun a => hf x a⟩

structure WittChartRealization (b : ChartBranchData s A) (x : WittPoint p A) : Type 1 where
  saturated_of_lift_base : RectangleRealization (b.filtrationRingMap x.residueMap8).core
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra (WittTwo p (PrimeCoordinates.PrimeFieldClosure p)) B]
  M : WittCurveModel p (PrimeCoordinates.PrimeFieldClosure p) saturated_of_lift_base.K B
  z : B
  base_val_eq_origin : M.base_proof = saturated_of_lift_base.ξ
  decomp_eq_reduce : M.red z = saturated_of_lift_base.υ
  representation3 : RectangleRepresentation.LiftedChartData (b.filtrationRingMap x.truncatedRealization).core M z
  family : RegularLiftFamily M (RectangleRepresentation.evaluatedSection (b.filtrationRingMap x.truncatedRealization).core M.coord z)

attribute [instance] WittChartRealization.commRing WittChartRealization.algebra

variable {b : ChartBranchData s A} {x : WittPoint p A}

private theorem reduce_truncated_core (x : WittPoint p A) :
    RectangleRepresentation.firstCoeffs (b.filtrationRingMap x.truncatedRealization).core = (b.filtrationRingMap x.residueMap8).core :=
  funext fun l => RingHom.congr_fun x.firstCoeff_comp_truncatedRealization (b.core l)

theorem ChartBranchData.Valid2.exists_witt_chart_realization (hb : b.Valid2) (hp : s.σ.chartDegree2 < p) (x : WittPoint p A) :
    Nonempty (WittChartRealization b x) := by
  obtain ⟨C⟩ := (hb.map x.residueMap8).core.exists_compatible_realization2 (nonzero_nat_casts_of_lt_char (PrimeCoordinates.PrimeFieldClosure p) hp)
  have hA : RectangleRepresentation.RealizesPlaneAtlas (RectangleRepresentation.firstCoeffs (b.filtrationRingMap x.truncatedRealization).core) C.ξ C.υ := by
    rw [reduce_truncated_core]
    exact C.realizes_atlas_of_plane_model
  obtain ⟨B, _, _, M, z, hbase, hReductionBound, hw⟩ := (hb.map x.truncatedRealization).core.exists_lifted_chart_data hA
  obtain ⟨F⟩ := hw.nonempty_of_separating_chart_cover
  exact ⟨{ saturated_of_lift_base := C, B := B, M := M, z := z, base_val_eq_origin := hbase, decomp_eq_reduce := hReductionBound, representation3 := hw, family := F }⟩

namespace WittChartRealization

variable (C : WittChartRealization b x)

abbrev indexedComponent (i : WeightedBasisIndex s.σ.g) : C.saturated_of_lift_base.K := (b.filtrationRingMap x.residueMap8).basisValue C.saturated_of_lift_base i

def basisPairing (i j : WeightedBasisIndex s.σ.g) (m : ℕ) : PrimeCoordinates.PrimeFieldClosure p := C.family.liftFunctional (C.indexedComponent i ^ m * C.indexedComponent j)

theorem basis_product_mem_pluricanonical {i j : WeightedBasisIndex s.σ.g} {m : ℕ} (h : i.1.1 * m + j.1.1 = p + 1) :
    C.indexedComponent i ^ m * C.indexedComponent j ∈ pluricanonicalSpace (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ (p + 1) := by
  have hm := prod_mul_mem_pluricanonical_space (k := PrimeCoordinates.PrimeFieldClosure p) (f := fun _ : Fin m => C.indexedComponent i)
    (fun _ => (b.filtrationRingMap x.residueMap8).basisValue_mem_pluricanonical C.saturated_of_lift_base i) ((b.filtrationRingMap x.residueMap8).basisValue_mem_pluricanonical C.saturated_of_lift_base j)
  rwa [Fin.prod_const, h] at hm

omit C in
theorem reduced_core_eq : RectangleRepresentation.firstCoeffs (b.filtrationRingMap x.truncatedRealization).core = (b.filtrationRingMap x.residueMap8).core :=
  reduce_truncated_core x

omit C in
theorem reduced_branch_eq : RectangleRepresentation.firstCoeffs (b.filtrationRingMap x.truncatedRealization).branch = (b.filtrationRingMap x.residueMap8).branch :=
  funext fun l => RingHom.congr_fun x.firstCoeff_comp_truncatedRealization (b.branch l)

theorem exists_basisPairing_ne_zero (hb : b.Valid2) (i : WeightedBasisIndex s.σ.g) (w : PluricanonicalIndex s.σ.g) {m : ℕ}
    (hp : i.1.1 * (m + 1) + 2 ≤ p) (h : i.1.1 * m + w.1 = p + 1) : ∃ a, C.basisPairing i ⟨w, a⟩ m ≠ 0 := by
  have hb' := hb.map x.residueMap8
  have hx := C.representation3.is_separating_parameter2
  have he := (b.filtrationRingMap x.residueMap8).basisValue_mem_pluricanonical C.saturated_of_lift_base i
  have hη := hb'.pluricanonical_le_span_basisValues C.saturated_of_lift_base w
  rw [← C.base_val_eq_origin] at he hη
  exact (C.family.coordinate_values_differential_bound hx C.representation3.point_condition_of_chart_cover).exists_spanning_residueSum_ne_zero hx
    ((b.filtrationRingMap x.residueMap8).two_le_genus C.saturated_of_lift_base) hp h he (hb'.basisValue_ne_zero C.saturated_of_lift_base i) hη

end WittChartRealization

end ArithmeticCore.FrobeniusProjectiveFiltration
