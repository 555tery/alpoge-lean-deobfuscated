/- Reading edition
Characterizes nonzero extension coordinates over fields and recovers normalized base
coordinates and torus units from solutions with a nonzero diagonal coordinate.
-/

module
public import P.Consequences.T.TorusExtensionHomogeneousEquations
public import P.Consequences.D.DualNumberEvaluationAndPointEquivalence

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace TorusExtension

def coord2 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) : Fin (ambientDimension r t + 1) :=
  (index r t).symm (b, l, ε)

@[simp] theorem index_coord (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    index r t (coord2 r t b l ε) = (b, l, ε) :=
  Equiv.apply_symm_apply _ _

theorem coord_inj {r t : ℕ} {b l b' l' : Fin (r + 1)} {ε ε' : Option (Fin t × Bool)}
    (h : coord2 r t b l ε = coord2 r t b' l' ε') : b = b' ∧ l = l' ∧ ε = ε' := by
  have h' := congrArg (index r t) h
  simp only [index_coord, Prod.mk.injEq] at h'
  exact h'

variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} {E : TorusExtension T t}

namespace ChartData
variable (D : E.ChartData)

@[simp] theorem restrict_coordinates_coord (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.liftedCoords3 b x u (coord2 r t b'' l ε) = x l * aeval x (D.H b b'' ε) * torusFactor u ε := by
  simp [liftedCoords3]

theorem aeval_H_ne_zero_of_coord_ne_zero (hT : ∀ j, T.degreeBound30 j) {L : Type} [Field L] [Algebra k L] {b₀ b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (hb : ξ b ≠ 0)
    (ε : Option (Fin t × Bool)) : aeval ξ (D.H b₀ b ε) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := T.exists_point_of_chart_solution (hT b₀) h1 h0
  have hQ' : T.FieldInequalityAt Q b ((ξ b)⁻¹ • ξ) := T.smul (hT b) hQ (inv_mul_cancel₀ hb)
  have hp : E.proj (D.sec b₀ L ⟨ξ, T.pointLift hQ⟩ - D.sec b L ⟨(ξ b)⁻¹ • ξ, T.pointLift hQ'⟩) = 0 := by
    rw [map_sub, T.ext (D.sectionBound b₀ L _) hQ, T.ext (D.sectionBound b L _) hQ', sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 hp
  have h := D.chartCompatibility b₀ b L Q ξ _ hQ hQ' (Additive.toMul s) hs.symm b ε
  rw [h, D.chartRestriction b L Q _ hQ' ε, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hb) (is_unit_torus_factor _ ε).ne_zero

theorem restrict_coordinates_ne_zero_iff (hT : ∀ j, T.degreeBound30 j) {L : Type} [Field L] [Algebra k L] {b₀ : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (u : Fin t → Lˣ) (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (b l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) : D.liftedCoords3 b₀ ξ u (coord2 r t b l ε) ≠ 0 ↔ ξ b ≠ 0 ∧ ξ l ≠ 0 := by
  rw [restrict_coordinates_coord]
  constructor
  · intro h
    refine ⟨fun hb => h ?_, fun hl => h (by rw [hl, zero_mul, zero_mul])⟩
    obtain ⟨Q, hQ⟩ := T.exists_point_of_chart_solution (hT b₀) h1 h0
    rw [D.chartVanishing b₀ b L Q ξ hQ hb ε, mul_zero, zero_mul]
  · rintro ⟨hb, hl⟩
    exact mul_ne_zero (mul_ne_zero hl (D.aeval_H_ne_zero_of_coord_ne_zero hT h1 h0 hb ε)) (is_unit_torus_factor _ ε).ne_zero

variable {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (ambientDimension r t + 1)) k}

theorem exists_coordinate_realization (hHomog25 : Homogeneous2 ρ') (hC : D.LiftSurjective ρ') {L : Type} [Field L] [Algebra k L]
    {x : Fin (ambientDimension r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (coord2 r t b₀ b₀ none) ≠ 0) :
    ∃ (ξ : Fin (r + 1) → L) (u : Fin t → Lˣ), ξ b₀ = 1 ∧ (∀ i, aeval ξ (ρ i) = 0) ∧
      (x (coord2 r t b₀ b₀ none))⁻¹ • x = D.liftedCoords3 b₀ ξ u := by
  refine hC L b₀ _ (show (x (coord2 r t b₀ b₀ none))⁻¹ * x (coord2 r t b₀ b₀ none) = 1 from inv_mul_cancel₀ hb₀)
    fun i => ?_
  obtain ⟨d, hd⟩ := hHomog25 i
  rw [CotangentRealizationReduction.aeval_smul_of_homogeneous hd, hx i, mul_zero]

end ChartData
end TorusExtension
end ArithmeticResults.LogCotangent2
