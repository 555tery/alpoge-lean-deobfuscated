/- Reading edition
Constructs a projective group functor in refined homogeneous coordinates and characterizes
each new chart by invertibility of its defining polynomial on the original chart.
-/

module
public import P.Consequences.H.HomogeneousImageChartRelations
public import P.Consequences.P.PrincipalOpenProjectiveChartLocus

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace HomogeneousChartCover
variable (F : HomogeneousChartCover ρ)

theorem exists_refined_coords_iff_isUnit {T : ProjectiveGroupFunctor ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.CoordinateFamily R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.FieldInequalityAt T P c z) ↔ ∃ x, T.FieldInequalityAt P (F.chart2 c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : Homogeneous2 ρ) (T : ProjectiveGroupFunctor ρ) (hT : ∀ j, T.degreeBound30 j) : ProjectiveGroupFunctor F.indexedChartEquation where
  CoordinateFamily := T.CoordinateFamily
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  degreeBound30 _ := True
  FieldInequalityAt P c z := F.FieldInequalityAt T P c z
  pointLift h := ⟨h.1, F.relations_vanish_on_chart hρ h⟩
  chartOf2 _ := trivial
  exists_point_of_chart_solution _ hc hz := F.exists_point_of_chart_solution hT hc hz
  ext := by
    rintro R _ _ P Q c z ⟨hc, x, u, hx, hz⟩ ⟨-, y, v, hy, hz'⟩
    rw [F.recover_chart_coords hx hc hz] at hx
    rw [F.recover_chart_coords hy hc hz'] at hy
    exact T.ext hx hy
  compatible3 := by
    rintro R _ _ P i j z y ⟨-, x, u, hx, hz⟩ ⟨hyi, x', v, hx', hy⟩
    have hxx := T.compatible3 hx hx'
    have hWitness : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, aeval_smul_of_isHomogeneous5 (F.phi_homogeneous d),
      aeval_smul_of_isHomogeneous5 (F.phi_homogeneous i)]
    linear_combination (-(u * x (F.chart2 i) ^ F.D * aeval x' (F.Φ d))) * hWitness
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have hFactorEval : aeval x (F.Φ i) = x (F.chart2 i) * aeval x (F.deflatedFiber i) := by rw [F.eq_mul, map_mul, aeval_X]
    have hWitness : (w * u * aeval x (F.deflatedFiber i)) * x (F.chart2 i) = 1 := by rw [← hw, hz i, hFactorEval]; ring
    have hP := T.smul (hT (F.chart2 i)) hx hWitness
    have h1 : (x (F.chart2 i) * (w * u * aeval x (F.deflatedFiber i))) ^ F.D = 1 := by rw [mul_comm, hWitness, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.chart2 i) ^ F.D, hP, fun d => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hz d, aeval_smul_of_isHomogeneous5 (F.phi_homogeneous d)]
    linear_combination (-(w * u * aeval x (F.Φ d))) * h1
  mapsTo3 := by
    rintro R S _ _ _ _ f P c z ⟨hc, x, u, hx, hz⟩
    refine ⟨by show f (z c) = 1; rw [hc, map_one], fun l => f (x l), f u, T.mapsTo3 f hx, fun d => ?_⟩
    show f (z d) = _
    rw [hz d, map_mul, ← AlgHom.comp_apply, comp_aeval]
  cover := by
    intro L _ _ P
    obtain ⟨j, x, hx⟩ := T.cover P
    obtain ⟨hxj, hRhoX⟩ := T.pointLift hx
    obtain ⟨d, rfl, hNonzero⟩ := F.cover L j x hxj hRhoX
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ hNonzero, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.exists_ideal_unit_chart_evaluation P (F.chart2 c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.exists_refined_coords_iff_isUnit.trans (hI S f)⟩

end HomogeneousChartCover
end ArithmeticResults.LogCotangent2
