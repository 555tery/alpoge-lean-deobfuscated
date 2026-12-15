/- Reading edition
Defines a subalgebra of functions integral under regular Witt lifts, proves normalized
homogeneous evaluations belong to it, and establishes finiteness of exceptional places.
-/

module
public import P.Arithmetic.W.WittLiftsAndFrobeniusDerivations
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p]

namespace WittCurveModel
variable (M : WittCurveModel p k K A) (E : α → A) (P : Place2 k K)

def IsMaximalCoordinate (b : α) : Prop := M.red (E b) ≠ 0 ∧ ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red (E b))

def IsLocallyBoundedLift (φ : M.Lift) : Prop :=
  ∀ b, M.IsMaximalCoordinate E P b → ∀ a, P.1 (φ.secondCoordinate (E a * Ring.inverse (E b))) ≤ 1

def regularSubalgebra2 : Subalgebra (WittTwo p k) A where
  carrier := {u | ∀ φ : M.Lift, M.IsLocallyBoundedLift E P φ → φ.hom u ∈ coeffSubring p P.1.integer}
  mul_mem' {u v} hu hWitness φ hφ := by
    rw [map_mul]
    exact Subring.mul_mem _ (hu φ hφ) (hWitness φ hφ)
  add_mem' {u v} hu hWitness φ hφ := by
    rw [map_add]
    exact Subring.add_mem _ (hu φ hφ) (hWitness φ hφ)
  algebraMap_mem' l φ _ := by
    rw [φ.homAlgebraMap]
    exact map_mem_coeffSubring (fun a => (Valuation.mem_integer_iff _ _).2 (valuation_constant_le_one P a)) l

def HasLocalDifferentialWitness : Prop :=
  ∃ z ∈ M.regularSubalgebra2 E P, P.1 (derivativeWrt k M.base_proof (M.red z)) = WithZero.exp (differentialDivisor k M.base_proof P)

variable {M E P}

omit [CharP K p] in
private theorem lift_integral_iff {φ : M.Lift} {u : A} :
    φ.hom u ∈ coeffSubring p P.1.integer ↔ P.1 (M.red u) ≤ 1 ∧ P.1 (φ.secondCoordinate u) ≤ 1 := by
  rw [mem_coeffSubring_iff, φ.homRed, Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rfl

private theorem lift_integral_of_mul_unit {φ : M.Lift} {u v w : A} (hWitness : φ.hom v ∈ coeffSubring p P.1.integer)
    (hv1 : P.1 (M.red v) = 1) (hw : φ.hom w ∈ coeffSubring p P.1.integer) (h : u * v = w) :
    φ.hom u ∈ coeffSubring p P.1.integer := by
  have hr : M.red v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hunit := M.isUnitOfRedNeZero v hr
  have hinv : φ.hom (Ring.inverse v) ∈ coeffSubring p P.1.integer := by
    refine inv_mem_of_firstCoeff_mem hWitness (by rw [← map_mul, Ring.mul_inverse_cancel v hunit, map_one]) ?_
    rw [φ.homRed, Valuation.mem_integer_iff, M.red_ring_inverse, map_inv₀, hv1, inv_one]
  have hu : u = w * Ring.inverse v := by
    rw [← h, mul_assoc, Ring.mul_inverse_cancel v hunit, mul_one]
  rw [hu, map_mul]
  exact Subring.mul_mem _ hw hinv

omit [CharP K p] in
private theorem valuation_reduced_ratio_le_one {b : α} (hb : M.IsMaximalCoordinate E P b) (a : α) :
    P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
  have h0 : 0 < P.1 (M.red (E b)) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hb.1
  rw [map_mul, M.red_ring_inverse, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ h0]
  exact hb.2 a

omit [CharP K p] in
private theorem lift_ratio_integral {φ : M.Lift} {b : α} (hb : M.IsMaximalCoordinate E P b)
    (h : ∀ a, P.1 (φ.secondCoordinate (E a * Ring.inverse (E b))) ≤ 1) (a : α) :
    φ.hom (E a * Ring.inverse (E b)) ∈ coeffSubring p P.1.integer :=
  lift_integral_iff.2 ⟨valuation_reduced_ratio_le_one hb a, h a⟩

omit [CharP K p] in
theorem mem_regularSubalgebra_iff2 {u : A} : u ∈ M.regularSubalgebra2 E P ↔
    ∀ φ : M.Lift, M.IsLocallyBoundedLift E P φ → P.1 (M.red u) ≤ 1 ∧ P.1 (φ.secondCoordinate u) ≤ 1 :=
  forall_congr' fun _ => imp_congr_right fun _ => lift_integral_iff

theorem regular_of_one_maximal_coordinate {φ : M.Lift} {b : α} (hb : M.IsMaximalCoordinate E P b)
    (h : ∀ a, P.1 (φ.secondCoordinate (E a * Ring.inverse (E b))) ≤ 1) : M.IsLocallyBoundedLift E P φ := by
  intro b' hb' a
  have hunit := M.isUnitOfRedNeZero _ hb'.1
  have hv1 : P.1 (M.red (E b' * Ring.inverse (E b))) = 1 := by
    have h0 : P.1 (M.red (E b)) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hb.1
    rw [map_mul, M.red_ring_inverse, map_mul, map_inv₀, le_antisymm (hb.2 b') (hb'.2 b), mul_inv_cancel₀ h0]
  have hm := lift_integral_of_mul_unit (lift_ratio_integral hb h b') hv1 (lift_ratio_integral hb h a)
    (u := E a * Ring.inverse (E b')) (by rw [mul_assoc, ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ hunit, one_mul])
  exact (lift_integral_iff.1 hm).2

omit [CharP K p] in
theorem ratio_mem_regularSubalgebra {b : α} (hb : M.IsMaximalCoordinate E P b) (a : α) :
    E a * Ring.inverse (E b) ∈ M.regularSubalgebra2 E P :=
  fun _ hφ => lift_ratio_integral hb (hφ b hb) a

omit [CharP K p] in
theorem span_ratio_mem_regularSubalgebra {b : α} (hb : M.IsMaximalCoordinate E P b) {s : A}
    (hs : s ∈ Submodule.span (WittTwo p k) (Set.range E)) : s * Ring.inverse (E b) ∈ M.regularSubalgebra2 E P := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ratio_mem_regularSubalgebra hb a
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul l x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx l

omit [CharP K p] in
theorem homogeneous_ratio_mem_regularSubalgebra {b : α} (hb : M.IsMaximalCoordinate E P b) {Φ : MvPolynomial α (WittTwo p k)} {n : ℕ}
    (hΦ : Φ.IsHomogeneous n) : MvPolynomial.aeval E Φ * Ring.inverse (E b) ^ n ∈ M.regularSubalgebra2 E P := by
  rw [Φ.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hn : ∑ i ∈ d.support, d i = n := by
    have := hΦ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, mul_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [← mul_pow]
  exact Subalgebra.pow_mem _ (ratio_mem_regularSubalgebra hb i) _

theorem mem_regularSubalgebra_of_mul_unit {u v w : A} (hWitness : v ∈ M.regularSubalgebra2 E P) (hv1 : P.1 (M.red v) = 1)
    (hw : w ∈ M.regularSubalgebra2 E P) (h : u * v = w) : u ∈ M.regularSubalgebra2 E P :=
  fun φ hφ => lift_integral_of_mul_unit (hWitness φ hφ) hv1 (hw φ hφ) h

omit [CharP K p] in
private theorem finite_poles [IsAlgClosed k] [hasGraphSizeBound k K] (f : K) : {P : Place2 k K | 1 < P.1 f}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (finite_valuation_ne_one3 hf).subset fun P hP => ne_of_gt hP

omit [CharP K p] in
theorem finite_nonregular_places [IsAlgClosed k] [hasGraphSizeBound k K] [Finite α] (φ : M.Lift) :
    {P : Place2 k K | ¬M.IsLocallyBoundedLift E P φ}.Finite := by
  refine (Set.finite_iUnion fun a : α => Set.finite_iUnion fun b : α =>
    finite_poles (φ.secondCoordinate (E a * Ring.inverse (E b)))).subset fun P hP => ?_
  simp only [IsLocallyBoundedLift, not_forall, not_le] at hP
  obtain ⟨b, _, a, h⟩ := hP
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, h⟩⟩

end WittCurveModel
end ArithmeticCore.FrobeniusProjectiveFiltration
