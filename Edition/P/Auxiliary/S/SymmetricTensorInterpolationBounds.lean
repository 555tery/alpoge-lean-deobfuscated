/- Reading edition
Defines a symmetric tensor with a distinguished index and combines endpoint comparisons,
displacement estimates and convexity to bound its value under interpolation.
-/

module

public import P.Auxiliary.U.UltrafilterBreakpointConfigurations
public import P.Auxiliary.D.DiagonalPairAndStackValueEstimates

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.CoordinateSplitting2
open Flat (halfSupportIntegral)

variable (F : Flat) {A : Type} [Fintype A] (c u : Compatibility A) (n : ℕ) (l : ℝ) (q : EuclideanPlane)

def sym : WeightedTensor :=
  { diagonalPair 0 (selectionConfig c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev indexVertex : (sym c u n l q).V := .inl (.inl false)

section indeterminateValues2
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def stepIndex : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def exists_scaled_trace_projection (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def rightAssignment (v : u.L) : u.X v := z (.inr v)

theorem sym_tensor_eq_product : (sym c u n l q).T z =
    u.T (top z (stepIndex z)) (rightAssignment z) * ∏ p, c.T (top z ((stepIndex z).succAbove p))
        (exists_scaled_trace_projection z p) := by
  refine (diagonal_pair_tensor_eq_sum 0 _ u z).trans ((sum_congr rfl fun ω _ =>
      ?_).trans ((sum_indicator_eq_mul_rev (top z (stepIndex z)) fun ω =>
    (∏ p, c.T (top z ((stepIndex z).succAbove p)) (exists_scaled_trace_projection z p)) * u.T ω (rightAssignment z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (ite_eq_rat_indicator_mul _)).trans (mul_assoc ..)

theorem sym_weight_eq_sum : (sym c u n l q).UpperStack z = u.UpperStack (rightAssignment z) + ∑ p,
    c.UpperStack (exists_scaled_trace_projection z p) := by
  refine (kernel_pair_upper_stack 0 (selectionConfig c n 0 0) u (fun β α => ratIndicator (β =
      α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.w0) (Fintype.sum_sum_type
    fun v => (selectionConfig c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (selectionConfig c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (selectionConfig c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (exists_scaled_trace_projection z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [Compatibility.UpperStack, sum_add_distrib]
end indeterminateValues2

variable {c u} in
theorem sym_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', hFunctionNe⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hFunctionNe
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (sym_tensor_eq_product z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem diagonal_pair_eq_sym (δ h : ℝ) : diagonalPair δ (selectionConfig c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine relabel_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (vertical_add h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem shift_diagonal_pair_eq_sym (δ h : ℝ) :
    (diagonalPair 0 (selectionConfig c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : EuclideanPlane) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [plane_zero_eq_zero, add_zero]
  refine relabel_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((vertical_add h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem sym_value_le_of_move_index (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlane) :
    (sym c u n l q').eval3 F ≤ (sym c u n l q).eval3 F + dist q q' * Real.log (n + 1) := by
  have h := value_le_of_move_vertex F (sym c u n l q) (sym_tensor_ne_zero n l q hc hu) (indexVertex c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) hWitness
    exacts [absurd rfl hWitness, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (indexVertex c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem sym_top_maps_to_product : (sym c u n l !₂[0, l]).Reaches ((diagonalPair l (Compatibility.basis2 A) u).mul
    (oppositeSideDelta l c n)) := by
  refine comparison_of_local_map (fun z => Sum.rec (prependBasisAssignment l u (top z (stepIndex z)) (rightAssignment z))
    (stackLift l c (fun p => top z ((stepIndex z).succAbove p)) (exists_scaled_trace_projection z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ stepIndex x₁ = stepIndex x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (sym_tensor_eq_product z).trans (congrArg₂ (· * ·) (diagonal_tensor_canonical_lift l u ..)
      (stack_tensor_lift_eq_prod l c n ..)).symm
  · exact ((sym_weight_eq_sum z).trans
      ((StackedPowers.upper_stack_mul ..).trans (congrArg₂ (· + ·) (diagonal_weight_canonical_lift l u ..)
          (stack_weight_lift_eq_sum l c n ..))).symm).le

variable {c u} in
theorem sym_top_value_le (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).eval3 F ≤
    (diagonalPair l (Compatibility.basis2 A) u).eval3 F + n * (diagonalPair l (Compatibility.basis2 A) c).eval3 F := by
  have h := (sym_top_maps_to_product c u n l).value_le F (sym_tensor_ne_zero n l _ hc hu)
  rwa [WeightedTensor.value_mul F (identity_diagonal_tensor_ne_zero l hu) (diagonal_stack_tensor_ne_zero l n hc),
      diagonal_stack_value_eq_mul F l n hc] at h

abbrev symWithIndexCopies : WeightedTensor := (sym c c n l 0).diagonalColorTensor (M :=
    Fin (n + 1)) (indexVertex c c n l 0) (fun i => i) c.d

abbrev augmentedScaleTensor : WeightedTensor := WeightedTensor.scaleParameter (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem copied_sym_maps_to_stack_product : (symWithIndexCopies c n l).Reaches ((augmentedScaleTensor c n).mul
    (oppositeSideDelta l c (n + 1))) := by
  let s (z : ∀ v, (symWithIndexCopies c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (symWithIndexCopies c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (symWithIndexCopies c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (rightAssignment (s z) v) (fun p => exists_scaled_trace_projection (s z) p v) j
  have hw (z) (h : ∀ v, i z v = stepIndex (s z)) :
      w z (stepIndex (s z)) = rightAssignment (s z) ∧ ∀ p, w z ((stepIndex (s z)).succAbove p) = exists_scaled_trace_projection (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (symWithIndexCopies c n l).T z = ratIndicator (∀ v, i z v = stepIndex (s z)) * (sym c c n l 0).T (s z) :=
      ite_eq_rat_indicator_mul _
  refine comparison_of_local_map (fun z => Sum.rec (Option.rec (stepIndex (s z)) (i z)) (stackLift l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : rightAssignment (s x₁) v = rightAssignment (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : exists_scaled_trace_projection (s x₁) p v = exists_scaled_trace_projection (s x₂) p v :=
          h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (augmentedScaleTensor c n).T (Option.rec (stepIndex (s z)) (i z)) = ratIndicator (∀ v, i z v = stepIndex (s z)) := by
      refine (ite_eq_rat_indicator_mul 1).trans ((mul_one _).trans (congrArg ratIndicator (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (stack_tensor_lift_eq_prod l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = stepIndex (s z)
    · rw [sym_tensor_eq_product, Fin.prod_univ_succAbove _ (stepIndex (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [rat_indicator_of_false h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = stepIndex (s z) := rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (augmentedScaleTensor c n).UpperStack x = 0 := (add_zero _).trans sum_const_zero
    refine (WeightedTensor.upper_stack_attach_copies _ _ _ _ z).trans_le (ge_of_eq
      ((StackedPowers.upper_stack_mul ..).trans ((congrArg₂ (· + ·) (hU _) (stack_weight_lift_eq_sum l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (stepIndex (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sym_weight_eq_sum (s z)).symm

variable {c} in
theorem sym_origin_value_le (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.radius2 ≤ R) : (sym c c n l 0).eval3 F ≤
    (n + 1) * (diagonalPair l (Compatibility.basis2 A) c).eval3 F + Real.pi * R * Real.log (n + 1) := by
  have h := ((WeightedTensor.forward_to_copy_label ..).trans (copied_sym_maps_to_stack_product c n l)).value_le F
      (sym_tensor_ne_zero n l 0 hc hc)
  have h0 : 0 ≤ R := c.radius_nonneg.trans hR
  have hU : (augmentedScaleTensor c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((ite_eq_rat_indicator_mul 1).trans (mul_one _)).trans_ne (rat_indicator_ne_zero_iff.2 fun _ _ => rfl)⟩
  have hV : halfSupportIntegral (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (halfSupport_le_of_close _ (fun _ => 0) h0 ?_).trans_eq (by rw [halfSupport_const, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_radius v).trans hR)]
  rw [WeightedTensor.value_mul F hU (diagonal_stack_tensor_ne_zero l _ hc), diagonal_stack_value_eq_mul F l _ hc,
      WeightedTensor.value_diagonal, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem sym_value_le_interpolation (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.scale_transfer_props s) n l !₂[0, t * l]).eval3 F ≤
      s * (sym c c n l 0).eval3 F + t * (sym c (c.scale_transfer_props 0) n l !₂[0, l]).eval3 F := by
  let b := sym c (c.scale_transfer_props 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (WeightedTensor.eval3 F) (relabel_congr (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (value_convex F (sym c c n l 0) (sym_tensor_ne_zero n l 0 hc hc) _ b.y _ b.wt _ b.w0 hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : EuclideanPlane) + t • !₂[0, l]
      rw [smul_zero, zero_add, smul_vertical]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.w0 + s * c.w0 = s * (n * c.w0 + c.w0) + t * (n * c.w0 + 0 * c.w0)
    linear_combination -(n * c.w0) * hst

end AuxiliaryTheory.PlanarValuation.CoordinateSplitting2
