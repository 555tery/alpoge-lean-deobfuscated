/- Reading edition
Constructs compatibility tensors encoding finite tuples, evaluates their pairings using
half-support integrals, and proves a log-convexity inequality for interpolated matrix
pairings.
-/

module

public import P.Auxiliary.D.DeterministicCompatibilityEncodings

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

variable (F : Flat) {q : ℕ}

abbrev CoordinateIndex (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_tuple_eq_sum {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (CoordinateIndex n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def tupleCompatibility (n : Fin q → ℕ) (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) :
    Compatibility (CoordinateIndex n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  coordinateInstance := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  w0 := c

variable {n : Fin q → ℕ}

def tupleEncoding (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (ω : CoordinateIndex n) : ∀ l,
    (tupleCompatibility n p₀ p c).X l := Option.rec ω ω

theorem deterministic_tuple_compatibility (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) :
    IsDeterministic2 (tupleCompatibility n p₀ p c) (tupleEncoding p₀ p c) := by
  refine deterministic_of_one_and_support (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun hNotEq => hz (ite_eq_right hNotEq)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem upper_stack_tuple_compatibility (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (x) :
    (tupleCompatibility n p₀ p c).UpperStack x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def energy_bound_with_five_level_tower (n : Fin q → ℕ) (y : Fin q → U → EuclideanPlane) : WeightedTensor where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : CoordinateIndex n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  w0 := 0

theorem coordinate_product_representation (y : Fin q → U → EuclideanPlane) :
    HasWeightedRepresentation (energy_bound_with_five_level_tower n y) (fun _ : CoordinateIndex n =>
        1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem upper_stack_coordinate_product (y : Fin q → U → EuclideanPlane) (x) :
    (energy_bound_with_five_level_tower n y).UpperStack x = 0 := (add_zero _).trans sum_const_zero

theorem ex_scale_parameter [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → EuclideanPlane) (G : ℝ) :
    (WeightedTensor.scaleParameter M y).ex F G = Real.exp (halfSupportIntegral y * Real.log (Fintype.card M) / G) := by
  have hT : (WeightedTensor.scaleParameter M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [WeightedTensor.ex, ite_eq_right hT, WeightedTensor.value_diagonal]

theorem ex_coordinate_product_empty (n : Fin 0 → ℕ) (y : Fin 0 → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (energy_bound_with_five_level_tower n y).ex F G = 1 := by
  have h := (constant_configuration_representation Unit fun _ : Unit => (0 : EuclideanPlane)).reindex3
      (Equiv.ofUnique (CoordinateIndex n) Unit)
  have hUpperZero : ∀ x, (WeightedTensor.scaleParameter Unit fun _ : Unit => (0 : EuclideanPlane)).UpperStack x = 0 :=
      fun _ => (add_zero _).trans sum_const_zero
  have h1 := (coordinate_product_representation y).commutant_bound_of_pow_sub h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((upper_stack_coordinate_product y _).trans (hUpperZero _).symm).le
  have h2 := h.commutant_bound_of_pow_sub (coordinate_product_representation y) (fun _ _ _ _ => rfl) fun _ =>
      ((upper_stack_coordinate_product y _).trans (hUpperZero _).symm).ge
  rw [le_antisymm (h1.ex_le F hG) (h2.ex_le F hG), ex_scale_parameter]
  simp

theorem ex_coordinate_product_succ [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (energy_bound_with_five_level_tower n y).ex F G = (WeightedTensor.scaleParameter (Fin (n 0)) (y 0)).ex F G *
        (energy_bound_with_five_level_tower (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((constant_configuration_representation (Fin (n 0)) (y 0)).mul (coordinate_product_representation (n :=
      Fin.tail n) (Fin.tail y))).reindex3
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × CoordinateIndex (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have hUpperZero : ∀ x, ((WeightedTensor.scaleParameter (Fin (n 0)) (y 0)).mul (energy_bound_with_five_level_tower
      (Fin.tail n) (Fin.tail y))).UpperStack x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (coordinate_product_representation y).commutant_bound_of_pow_sub h ?_ fun _ =>
      ((upper_stack_coordinate_product y _).trans (hUpperZero _).symm).le
  have h2 := h.commutant_bound_of_pow_sub (coordinate_product_representation y) ?_ fun _ =>
      ((upper_stack_coordinate_product y _).trans (hUpperZero _).symm).ge
  · rw [le_antisymm (h1.ex_le F hG) (h2.ex_le F hG), WeightedTensor.ex_mul]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem ex_coordinate_product [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (energy_bound_with_five_level_tower n y).ex F G = Real.exp ((∑ r, halfSupportIntegral (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [ex_coordinate_product_empty F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [ex_coordinate_product_succ F n y hG, ex_scale_parameter, ih (n := Fin.tail n) (fun r => hn r.succ),
        Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem ex_pair_tuple_compatibility (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlane) (p p' : Fin q →
    EuclideanPlane) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (pair2 s (tupleCompatibility n p₀' p' c') (tupleCompatibility n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (halfSupportIntegral ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → EuclideanPlane := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := pair_representation s (deterministic_tuple_compatibility (n := n) p₀' p' c') (deterministic_tuple_compatibility p₀ p c)
  have hu := (coordinate_product_representation (n := n) y).up (c' + c - s * Real.log (Fintype.card (CoordinateIndex n)))
  have hUpperZero : ∀ ω x, (pair2 s (tupleCompatibility n p₀' p' c') (tupleCompatibility n p₀ p c)).UpperStack
      (pairEncoding s (tupleEncoding p₀' p' c') (tupleEncoding p₀ p c) ω) =
      ((energy_bound_with_five_level_tower n y).up (c' + c - s * Real.log (Fintype.card
          (CoordinateIndex n)))).UpperStack x := fun ω x => by
    rw [upper_stack_pair_encoding, upper_stack_tuple_compatibility, upper_stack_tuple_compatibility]
    exact (((upper_stack_up _ _ x).trans (congrArg (· + _) (upper_stack_coordinate_product y x))).trans (zero_add _)).symm
  have h1 := hp.commutant_bound_of_pow_sub hu ?_ fun _ => (hUpperZero _ _).le
  have h2 := hu.commutant_bound_of_pow_sub hp ?_ fun _ => (hUpperZero _ _).ge
  · rw [le_antisymm (h1.ex_le F hG) (h2.ex_le F hG), WeightedTensor.ex_up, ex_coordinate_product F hn y hG, ← Real.exp_add, ← add_div,
      log_card_tuple_eq_sum hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem ex_matrix_pair_log_convex {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane)
    (p p' : ι → Fin q → EuclideanPlane) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlane) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (matrixPair s (fun k => tupleCompatibility n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => tupleCompatibility n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (matrixPair s (fun k => tupleCompatibility n p₀ (t k) (d k)) (fun i => tupleCompatibility n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (matrixPair s (fun k => tupleCompatibility n p₀ (t' k) (d' k)) (fun i => tupleCompatibility n p₀ (p' i)
            (c' i)) m).ex F G ^ θ := by
  let P := matrixPair s (fun k => tupleCompatibility n p₀ (t k) (d k)) (fun i => tupleCompatibility n p₀ (p i) (c i)) m
  let P' := matrixPair s (fun k => tupleCompatibility n p₀ (t' k) (d' k)) (fun i => tupleCompatibility n p₀ (p' i) (c' i)) m
  let interpolatedFamily := matrixPair s (fun k => tupleCompatibility n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => tupleCompatibility n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → EuclideanPlane := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have hConvexSelf : ∀ x : EuclideanPlane, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : interpolatedFamily.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact hConvexSelf _
    · exact hConvexSelf _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact hConvexSelf _
    · exact hConvexSelf _
    · rfl
  have hOptionElimZero : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : interpolatedFamily.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, hOptionElimZero x, rfl, hOptionElimZero x]
  have h0 : interpolatedFamily.w0 = (1 - θ) * P.w0 + θ * P.w0 := by
    change P.w0 = _
    ring
  have h := WeightedTensor.ex_log_convex F P P.y y' P.wt w' P.w0 P.w0 hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end AuxiliaryTheory.PlanarValuation.GaussianLimit
