/- Reading edition
Compares exponential quantities of grid configurations with a horizontally shifted base
point against edge-extended versions, computing half-support integral increments of
shifted edges and bounding the factors by logarithms of cardinalities.
-/

module

public import P.Auxiliary.C.CoordinateCompatibilityEvaluations
import P.Auxiliary.L.LabelExtensionBoundsBySymmetry
import P.Auxiliary.S.SupportBoundsForPlanarConfigurations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

def integerLogHeight (δ : ℝ) : EuclideanPlane := !₂[-δ, 0]

def shiftedEdge (δ : ℝ) : Fin 2 → EuclideanPlane := ![integerLogHeight δ, integerLogHeight δ + !₂[0, 1]]

def unitEdge : Fin 2 → EuclideanPlane := ![0, 0 + !₂[0, 1]]

private theorem unitEdge_eq : unitEdge = ![0, !₂[0, 1]] := by rw [unitEdge, zero_add]

private theorem shiftedEdge_eq (δ : ℝ) : shiftedEdge δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [shiftedEdge, integerLogHeight]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem integral_shiftedEdge_increment {δ : ℝ} (hδ : 0 ≤ δ) : halfSupportIntegral (Sum.elim unitEdge
    (shiftedEdge δ)) - halfSupportIntegral unitEdge = δ := by
  have h0 : (0 : EuclideanPlane) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim unitEdge (shiftedEdge δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, unitEdge_eq, shiftedEdge_eq, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [halfSupport_congr_range _ _ hr, halfSupport_trapezoid (by linarith) (by linarith) zero_le_one, unitEdge_eq, halfSupport_pair,
    dist_zero_left, PlanarSupport.plane_norm_eq_sqrt]
  simp
  ring

private theorem le_integral_increment {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → EuclideanPlane) {u v : V} (hu : y u = 0)
    (hWitness : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ halfSupportIntegral (Sum.elim y (shiftedEdge δ)) - halfSupportIntegral y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at hWitness
  conv_lhs => rw [← integral_shiftedEdge_increment hδ]
  simp only [halfSupport_eq_halfPerimeter]
  refine PlanarSupport.half_support_sub_le_of_support_sub_le (PlanarSupport.bounded_finite_range _)
      (PlanarSupport.bounded_finite_range _) (PlanarSupport.bounded_finite_range _)
    (PlanarSupport.bounded_finite_range _) fun θ => ?_
  have hmono : supportFunction (Set.range y) θ ≤ supportFunction (Set.range (Sum.elim y (shiftedEdge δ))) θ :=
    PlanarSupport.range_support_le fun w => PlanarSupport.projection_le_range_support (Sum.elim y (shiftedEdge δ)) (.inl w) θ
  have hMaxEq : supportFunction (Set.range unitEdge) θ = max (directionalProjection θ 0) (directionalProjection θ !₂[0,
      1]) := by rw [unitEdge_eq, PlanarSupport.support_pair]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : supportFunction (Set.range (Sum.elim unitEdge (shiftedEdge δ))) θ ≤ supportFunction (Set.range unitEdge) θ := by
      refine PlanarSupport.range_support_le ?_
      rintro (i | i)
      · exact PlanarSupport.projection_le_range_support unitEdge i θ
      · rw [hMaxEq, shiftedEdge_eq]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact PlanarSupport.projection_le_vertical_endpoints (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : supportFunction (Set.range y) θ ≤ supportFunction (Set.range unitEdge) θ := hMaxEq ▸ PlanarSupport.range_support_le fun w =>
      PlanarSupport.projection_le_vertical_endpoints (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : supportFunction (Set.range (Sum.elim unitEdge (shiftedEdge δ))) θ ≤ supportFunction (Set.range
        (Sum.elim y (shiftedEdge δ))) θ := by
      refine PlanarSupport.range_support_le ?_
      rintro (i | i)
      · rw [unitEdge_eq]
        fin_cases i
        exacts [hu ▸ PlanarSupport.projection_le_range_support (Sum.elim y (shiftedEdge δ)) (.inl u) θ,
          hWitness ▸ PlanarSupport.projection_le_range_support (Sum.elim y (shiftedEdge δ)) (.inl v) θ]
      · exact PlanarSupport.projection_le_range_support (Sum.elim y (shiftedEdge δ)) (.inr i) θ
    linarith

private theorem integral_single_shift {δ : ℝ} (hδ : 0 ≤ δ) (t : EuclideanPlane) :
    halfSupportIntegral (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => integerLogHeight δ + t) -
        halfSupportIntegral (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => integerLogHeight δ + t) = Set.range ![0 + t,
      integerLogHeight δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [halfSupport_congr_range _ _ hr, halfSupport_pair, halfSupport_const, dist_add_right, dist_zero_left,
      PlanarSupport.plane_norm_eq_sqrt]
  simp [integerLogHeight, Real.sqrt_sq hδ]

private theorem zero_mem_segment {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : EuclideanPlane) ∈ segment ℝ (integerLogHeight δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [integerLogHeight]; ring
  · simp [integerLogHeight]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def horizontalPoints (x : Fin q → ℝ) (r : Fin q) : EuclideanPlane := !₂[x r, 0]

abbrev gridConfig (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  matrixPair 1 (fun k => tupleCompatibility n p₀ (horizontalPoints (z k)) (d k)) (fun i =>
      tupleCompatibility n p₀ (horizontalPoints (x i)) (c i)) m

abbrev gridAssignment2 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × CoordinateIndex n → ∀ v, (gridConfig n m p₀ z d x c).X v :=
  matrixPairEncoding 1 m (fun k => tupleEncoding p₀ (horizontalPoints (z k)) (d k)) fun i =>
      tupleEncoding p₀ (horizontalPoints (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem gridAssignment_spec (p₀ : EuclideanPlane) : HasWeightedRepresentation (gridConfig n m p₀ z d x c) (fun σ =>
    m σ.1.1 σ.1.2) (gridAssignment2 n m p₀ z d x c) :=
  matrix_pair_representation 1 m (fun _ => deterministic_tuple_compatibility _ _ _) fun _ => deterministic_tuple_compatibility _ _ _

theorem gridConfig_weight (p₀ : EuclideanPlane) (σ) : (gridConfig n m p₀ z d x c).UpperStack (gridAssignment2 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (CoordinateIndex n)) := by
  rw [matrix_pair_upper_stack, upper_stack_tuple_compatibility, upper_stack_tuple_compatibility]

private theorem embedCoord_congr {A : Type} {a : ι → Compatibility A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : blockEncoding a ψ (i, ω) l = blockEncoding a ψ (i', ω') l := by rw [hi, hω]

abbrev extendedGridConfig (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  ext (gridConfig n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (gridAssignment2 n m 0 z d x c) Prod.snd (shiftedEdge δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (CoordinateIndex n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem grid_ex_mul_le_extended {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (gridConfig n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CoordinateIndex n)) / G) ≤
      (extendedGridConfig n m δ z d x c).ex F G := by
  have hC := HasWeightedRepresentation.le_ex_extension_of_transitive_action F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ :=
      fun σ : κ × ι => m σ.1 σ.2)
    (gridAssignment_spec (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((matrix_pair_determines_right 1 m (component2 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (shiftedEdge δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (WeightedTensor.ex_nonneg F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine le_integral_increment hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : EuclideanPlane, 0 ≤ p 0 → p 1 = 0 → let p' : EuclideanPlane := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : EuclideanPlane, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → EuclideanPlane) (c : ℝ) l (ω ω' : CoordinateIndex n),
        tupleEncoding 0 p c ω l = tupleEncoding 0 p c ω' l → tupleEncoding 0 p c (g • ω) l = tupleEncoding 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : CoordinateIndex n → CoordinateIndex n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact block_encoding_eq_of_fiber_imp (ψ := fun k ω => tupleEncoding (n := n) 0 (horizontalPoints (z k)) (d k) (g • ω))
        (ψ' := fun k => tupleEncoding (n := n) 0 (horizontalPoints (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact block_encoding_eq_of_fiber_imp (ψ := fun i ω => tupleEncoding (n := n) 0 (horizontalPoints (x i)) (c i) (g • ω))
        (ψ' := fun i => tupleEncoding (n := n) 0 (horizontalPoints (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have hElimZero : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, hElimZero _ _, rfl, hElimZero _ _]

theorem extended_ex_le_grid_mul [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (extendedGridConfig n m δ z d x c).ex F G ≤
      (gridConfig n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CoordinateIndex n)) / G) := by
  have h := (gridAssignment_spec (n := n) m z d x c 0).ex_extension_le F Prod.snd unitEdge ?_ (shiftedEdge δ) hG
  · rwa [integral_shiftedEdge_increment hδ] at h
  · intro u
    fin_cases u
    · exact (matrix_pair_determines_right 1 m (component2 := id) fun _ => ⟨none, rfl, fun _ _ h =>
        h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (matrix_pair_determines_shifted_left 1 m (component2 := id) fun _ => ⟨none, rfl, fun _ _ h =>
        h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev projectedLift (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : Compatibility (CoordinateIndex n) :=
  (tupleCompatibility n (integerLogHeight δ) (horizontalPoints x) c).attach2 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev projectedLiftMap (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : CoordinateIndex n → ∀ l, (projectedLift n δ x c).X l :=
  extendedEncoding (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (tupleEncoding (integerLogHeight δ) (horizontalPoints x) c)

theorem projectedLift_spec [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (projectedLift n δ x c).IsAttachRefinement (tupleCompatibility n (integerLogHeight δ) (horizontalPoints x) c) := by
  obtain ⟨witness⟩ := ‹Nonempty (CoordinateIndex n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, Compatibility.Reaches.refl2 _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update witness r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_mem_segment hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (deterministic_tuple_compatibility _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ witness]

theorem extended_ex_le_shifted [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (extendedGridConfig n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (gridConfig n m (integerLogHeight δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => projectedLiftMap n δ (z k) (d k - e)
  let ψ := fun i => projectedLiftMap n δ (x i) (c i - e)
  let χ₀ := fun k => tupleEncoding (n := n) 0 (horizontalPoints (z k)) (d k)
  let encodedPoints := fun i => tupleEncoding (n := n) 0 (horizontalPoints (x i)) (c i)
  have hM := matrix_pair_representation 1 m (χ := χ) (ψ := ψ) (fun _ => (deterministic_tuple_compatibility _ _ _).attach2 _ _ _)
    fun _ => (deterministic_tuple_compatibility _ _ _).attach2 _ _ _
  refine ((extension_representation _ _).ex_le hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (ex_le_of_refines F hG (fun k => projectedLift_spec hδ (hz k) _) (fun i => projectedLift_spec hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (block_encoding_eq_imp_index_and_value (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact embedCoord_congr χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => block_encoding_eq_of_fiber_imp (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (block_encoding_eq_imp_index_and_value (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact embedCoord_congr encodedPoints hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => block_encoding_eq_of_fiber_imp (ψ := encodedPoints) (ψ' := ψ) (l := some r) (l' :=
        .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (block_encoding_eq_imp_index_and_value (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (block_encoding_eq_imp_index_and_value (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [upper_stack_extension_encoding, gridConfig_weight, matrix_pair_upper_stack, upper_stack_extended_encoding,
      upper_stack_extended_encoding, upper_stack_tuple_compatibility, upper_stack_tuple_compatibility]
    linarith

theorem shifted_ex_le_extended {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (gridConfig n m (integerLogHeight δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((extendedGridConfig n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => tupleEncoding (n := n) 0 (horizontalPoints (z k)) (d k)
  let encodedPoints := fun i => tupleEncoding (n := n) 0 (horizontalPoints (x i)) (c i)
  let χ := fun k => tupleEncoding (n := n) (integerLogHeight δ) (horizontalPoints (z k)) (d k - e)
  let ψ := fun i => tupleEncoding (n := n) (integerLogHeight δ) (horizontalPoints (x i)) (c i - e)
  have h₁ := extension_representation (μ := fun σ => m σ.1.1 σ.1.2) (φ := gridAssignment2 n m 0 z d x c) Prod.snd (shiftedEdge δ)
  have h₂ := extension_representation (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := extensionEncoding _ (fun σ => m σ.1.1 σ.1.2) (gridAssignment2 n m 0 z d x c) Prod.snd (shiftedEdge δ))
    (fun σ => some σ.1.2) fun _ : Unit => integerLogHeight δ + 0
  have t₂ := h₁.ex_extension_le F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => integerLogHeight δ + 0) hG
  have t₃ := h₂.ex_extension_le F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => integerLogHeight δ + !₂[0, 1]) hG
  rw [integral_single_shift hδ] at t₂ t₃
  refine ((gridAssignment_spec m z _ x _ _).ex_le (extension_representation _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact embedCoord_congr χ hk hω (some ⟨k, none⟩)
    · exact block_encoding_eq_of_fiber_imp (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact embedCoord_congr ψ hi hω (some ⟨i, none⟩)
    · exact block_encoding_eq_of_fiber_imp (ψ := ψ) (ψ' := encodedPoints) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [upper_stack_extension_encoding, upper_stack_extension_encoding, upper_stack_extension_encoding,
      gridConfig_weight, gridConfig_weight]
    linarith

theorem shifted_ex_comparison [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (CoordinateIndex n))
    let L := (gridConfig n m (integerLogHeight δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (gridConfig n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (CoordinateIndex n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (grid_ex_mul_le_extended F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (extended_ex_le_shifted F m z d x c hδ hz hx e one_pos)
  have h2 := shifted_ex_le_extended F (n := n) m z d x c hδ.le e one_pos
  have h3 := extended_ex_le_grid_mul F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end AuxiliaryTheory.PlanarValuation.GaussianLimit
