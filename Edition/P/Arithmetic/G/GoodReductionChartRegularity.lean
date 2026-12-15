/- Reading edition
Defines a monic plane chart with a separating coordinate and proves that good reduction
gives integrality and regularity for coordinates and polynomial evaluations.
-/

module
public import P.Arithmetic.R.RegularWittLiftsAndLocalFunctions
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p]

structure SeparatingPlaneChart (M : WittCurveModel p k K A) (E : α → A) where
  x : A
  y : A
  s : A
  G : (WittTwo p k)[X][Y]
  Q : α → (WittTwo p k)[X][Y]
  N : ℕ
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  section_mem_point_ring : s ∈ Submodule.span (WittTwo p k) (Set.range E)
  mulMemSpan : x * s ∈ Submodule.span (WittTwo p k) (Set.range E)
  redNeZero : M.red s ≠ 0
  pluricanonical_coordinate_identity : ∀ a, E a * aevalAeval x y (derivative G) ^ N = aevalAeval x y (Q a) * s
  heightBound22 : IntermediateField.adjoin k {M.red x, M.red y} = ⊤
  is_separating_parameter2 : IsSeparatingElement k (M.red x)

namespace SeparatingPlaneChart
variable {M : WittCurveModel p k K A} {E : α → A} (c : SeparatingPlaneChart M E) {P : Place2 k K}

def Good (P : Place2 k K) : Prop := IsRegularChartAt (M.red c.x) (M.red c.y) (reduceCoeffs2 c.G) P

omit [CharP K p] in
theorem aeval_aeval_reduce_coeffs_eq_zero : aevalAeval (M.red c.x) (M.red c.y) (reduceCoeffs2 c.G) = 0 := by
  rw [← M.red_aevalAeval, c.aeval_eq_zero, map_zero]

omit [CharP K p] in
private theorem aeval_aeval_mem_of_coeffs_mem {S : Subring A} (hl : ∀ l, algebraMap (WittTwo p k) A l ∈ S) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (Q : (WittTwo p k)[X][Y]) : aevalAeval x y Q ∈ S := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine S.mul_mem ?_ (S.pow_mem hy _)
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial m l =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      exact S.mul_mem (hl l) (S.pow_mem hx _)

variable {c}

omit [CharP K p] in
theorem Good.reduced_y_le_one (h : c.Good P) : P.1 (M.red c.y) ≤ 1 :=
  valuation_root_le_one_of_monic P (reduce_coeffs_monic c.monic) c.aeval_aeval_reduce_coeffs_eq_zero h.1

omit [CharP K p] in
theorem Good.exists_max_section_matching_scale (h : c.Good P) :
    ∃ b, M.IsMaximalCoordinate E P b ∧ P.1 (M.red (E b)) = P.1 (M.red c.s) := by
  have hle : ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red c.s) := by
    intro a
    have e := congrArg (fun u => P.1 (M.red u)) (c.pluricanonical_coordinate_identity a)
    simp only [map_mul, map_pow, M.red_aevalAeval, reduce_coeffs_derivative] at e
    rw [h.2, one_pow, mul_one] at e
    rw [e]
    exact mul_le_of_le_one_left' (valuation_aevalAeval_le_one P h.1 h.reduced_y_le_one _)
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.redNeZero
  have hex : ∃ b, P.1 (M.red c.s) ≤ P.1 (M.red (E b)) := by
    by_contra imported_bound_spec
    simp only [not_exists, not_le] at imported_bound_spec
    have key : ∀ u ∈ Submodule.span (WittTwo p k) (Set.range E), P.1 (M.red u) < P.1 (M.red c.s) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact imported_bound_spec a
      | zero => rw [map_zero, map_zero]; exact zero_lt_iff.2 hs0
      | add u w _ _ hu hw => rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hw)
      | smul l u _ hu =>
        rw [Algebra.smul_def, map_mul, map_mul, M.red_algebraMap]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_constant_le_one P _)) hu
    exact lt_irrefl _ (key _ c.section_mem_point_ring)
  obtain ⟨b, hb⟩ := hex
  have heq := le_antisymm (hle b) hb
  refine ⟨b, ⟨fun h0 => hs0 ?_, fun a => (hle a).trans heq.ge⟩, heq⟩
  rw [← heq, h0, map_zero]

theorem Good.lift_y_le_one_of_lift_x_le_one (h : c.Good P) {φ : M.Lift} (hφ : P.1 (φ.secondCoordinate c.x) ≤ 1) : P.1 (φ.secondCoordinate c.y) ≤ 1 := by
  have hx : φ.hom c.x ∈ coeffSubring p P.1.integer :=
    mem_coeffSubring_iff.2 ⟨by rw [φ.homRed]; exact h.1, hφ⟩
  have hF : ∀ i j, ((mapWittCoeffs (algebraMap k K) c.G).coeff i).coeff j ∈ coeffSubring p P.1.integer := by
    intro i j
    simp only [mapWittCoeffs, coeff_map, coe_mapRingHom]
    exact map_mem_coeffSubring (fun a => valuation_constant_le_one P a) _
  have hQ : ∀ i, ((mapWittCoeffs (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).coeff i ∈
      coeffSubring p P.1.integer := by
    intro i
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hF i j) (Subring.pow_mem _ hx _)
  have hRealization : ∀ H : (WittTwo p k)[X][Y], ((mapWittCoeffs (algebraMap k K) H).map (evalRingHom (φ.hom c.x))).eval
      (φ.hom c.y) = φ.hom (aevalAeval c.x c.y H) := fun H => by
    rw [map_evalRingHom_eval, φ.hom_aevalAeval]
  have h0 : ((mapWittCoeffs (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).eval (φ.hom c.y) = 0 := by
    rw [hRealization, c.aeval_eq_zero, map_zero]
  have hy0 : firstCoeff (φ.hom c.y) ∈ P.1.integer := by
    rw [φ.homRed]; exact h.reduced_y_le_one
  have hd : firstCoeff ((derivative ((mapWittCoeffs (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x)))).eval
      (φ.hom c.y)) = aevalAeval (M.red c.x) (M.red c.y) (derivative (reduceCoeffs2 c.G)) := by
    rw [derivative_map, ← map_witt_coeffs_derivative, hRealization, φ.homRed, M.red_aevalAeval, reduce_coeffs_derivative]
  have h2 : P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (reduceCoeffs2 c.G))) = 1 := h.2
  have hNonzero : aevalAeval (M.red c.x) (M.red c.y) (derivative (reduceCoeffs2 c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hc : (aevalAeval (M.red c.x) (M.red c.y) (derivative (reduceCoeffs2 c.G)))⁻¹ ∈ P.1.integer := by
    change P.1 _ ≤ 1
    rw [map_inv₀, h2, inv_one]
  have hmem := root_mem_of_derivative_unit hQ h0 hy0 hc (by rw [hd]; exact inv_mul_cancel₀ hNonzero)
  exact (mem_coeffSubring_iff.1 hmem).2

omit [CharP K p] in
private theorem Good.lift_aeval_aeval_mem_witt_integers (h : c.Good P) {φ : M.Lift} (hφ : P.1 (φ.secondCoordinate c.x) ≤ 1)
    (hy : P.1 (φ.secondCoordinate c.y) ≤ 1) (Q : (WittTwo p k)[X][Y]) :
    φ.hom (aevalAeval c.x c.y Q) ∈ coeffSubring p P.1.integer :=
  aeval_aeval_mem_of_coeffs_mem (S := (coeffSubring p P.1.integer).comap φ.hom)
    (fun l => by
      rw [Subring.mem_comap, φ.homAlgebraMap]
      exact map_mem_coeffSubring (fun a => valuation_constant_le_one P a) l)
    (mem_coeffSubring_iff.2 ⟨by rw [φ.homRed]; exact h.1, hφ⟩)
    (mem_coeffSubring_iff.2 ⟨by rw [φ.homRed]; exact h.reduced_y_le_one, hy⟩) Q

theorem Good.regular_of_lift_x_le_one (h : c.Good P) {φ : M.Lift} (hφ : P.1 (φ.secondCoordinate c.x) ≤ 1) : M.IsLocallyBoundedLift E P φ := by
  have hm := h.lift_aeval_aeval_mem_witt_integers hφ (h.lift_y_le_one_of_lift_x_le_one hφ)
  have hsu : IsUnit c.s := M.isUnitOfRedNeZero _ c.redNeZero
  have hg1 : P.1 (M.red (aevalAeval c.x c.y (derivative c.G))) = 1 := by
    rw [M.red_aevalAeval, reduce_coeffs_derivative]; exact h.2
  have hg0 : M.red (aevalAeval c.x c.y (derivative c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  have hgu := M.isUnitOfRedNeZero _ hg0
  have hgi : φ.hom (Ring.inverse (aevalAeval c.x c.y (derivative c.G))) ∈ coeffSubring p P.1.integer := by
    refine inv_mem_of_firstCoeff_mem (hm (derivative c.G)) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hgu, map_one]
    · rw [φ.homRed, M.red_ring_inverse]
      change P.1 _ ≤ 1
      rw [map_inv₀, hg1, inv_one]
  have hr : ∀ a, φ.hom (E a * Ring.inverse c.s) ∈ coeffSubring p P.1.integer := by
    intro a
    have e2 : aevalAeval c.x c.y (derivative c.G) ^ c.N * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N
        = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ hgu, one_pow]
    have e3 := Ring.mul_inverse_cancel _ hsu
    have e : E a * Ring.inverse c.s =
        aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N := by
      linear_combination (Ring.inverse c.s * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) *
        c.pluricanonical_coordinate_identity a - (E a * Ring.inverse c.s) * e2 +
        (aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) * e3
    rw [e, map_mul, map_pow]
    exact Subring.mul_mem _ (hm _) (Subring.pow_mem _ hgi _)
  obtain ⟨b, hb, hbs⟩ := h.exists_max_section_matching_scale
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.redNeZero
  have hw1 : P.1 (M.red (E b * Ring.inverse c.s)) = 1 := by
    rw [map_mul, M.red_ring_inverse, map_mul, map_inv₀, hbs, mul_inv_cancel₀ hs0]
  have hw0 : M.red (E b * Ring.inverse c.s) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hwu := M.isUnitOfRedNeZero _ hw0
  have hwi : φ.hom (Ring.inverse (E b * Ring.inverse c.s)) ∈ coeffSubring p P.1.integer := by
    refine inv_mem_of_firstCoeff_mem (hr b) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hwu, map_one]
    · rw [φ.homRed, M.red_ring_inverse]
      change P.1 _ ≤ 1
      rw [map_inv₀, hw1, inv_one]
  have hbu := M.isUnitOfRedNeZero _ hb.1
  refine WittCurveModel.regular_of_one_maximal_coordinate hb fun a => ?_
  have hEvalSingle := Ring.mul_inverse_cancel _ hwu
  have hIdentity5 := Ring.mul_inverse_cancel _ hbu
  have e : E a * Ring.inverse (E b) = E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s) := by
    linear_combination (-(E a * Ring.inverse (E b))) * hEvalSingle +
      (E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s)) * hIdentity5
  rw [e]
  have hmem := Subring.mul_mem _ (hr a) hwi
  rw [← map_mul] at hmem
  exact (mem_coeffSubring_iff.1 hmem).2

theorem Good.x_mem_regular_subalgebra (h : c.Good P) : c.x ∈ M.regularSubalgebra2 E P := by
  obtain ⟨b, hb, hbs⟩ := h.exists_max_section_matching_scale
  have hWitness : P.1 (M.red (c.s * Ring.inverse (E b))) = 1 := by
    rw [map_mul, M.red_ring_inverse, map_mul, map_inv₀, hbs,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.redNeZero)]
  exact WittCurveModel.mem_regularSubalgebra_of_mul_unit (WittCurveModel.span_ratio_mem_regularSubalgebra hb c.section_mem_point_ring) hWitness
    (WittCurveModel.span_ratio_mem_regularSubalgebra hb c.mulMemSpan) (mul_assoc _ _ _).symm

theorem Good.y_mem_point_ring (h : c.Good P) : c.y ∈ M.regularSubalgebra2 E P :=
  WittCurveModel.mem_regularSubalgebra_iff2.2 fun φ hφ =>
    ⟨h.reduced_y_le_one, h.lift_y_le_one_of_lift_x_le_one (WittCurveModel.mem_regularSubalgebra_iff2.1 h.x_mem_regular_subalgebra φ hφ).2⟩

theorem Good.aeval_aeval_mem_regular_subalgebra (h : c.Good P) (Q : (WittTwo p k)[X][Y]) :
    aevalAeval c.x c.y Q ∈ M.regularSubalgebra2 E P :=
  aeval_aeval_mem_of_coeffs_mem (S := (M.regularSubalgebra2 E P).toSubring) (fun l => (M.regularSubalgebra2 E P).algebraMap_mem l)
    h.x_mem_regular_subalgebra h.y_mem_point_ring Q

end SeparatingPlaneChart
end ArithmeticCore.FrobeniusProjectiveFiltration
