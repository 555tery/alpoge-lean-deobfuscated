/- Reading edition
Establishes displacement, copying and convexity bounds for labeled tensors, then evaluates
diagonal pairings with identity compatibility data and stacks of repeated pairings.
-/

module

public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks
public import P.Auxiliary.M.MatrixPairingEstimates
public import P.Auxiliary.S.StackedConfigurationValueAdditivity

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.CoordinateSplitting2
open Flat (halfSupportIntegral)

variable (F : Flat) {A : Type} [Fintype A]

theorem comparison_of_local_map {a b : WeightedTensor} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.UpperStack x ≤ b.UpperStack (ψ x)) : a.Reaches b := by
  refine (WeightedTensor.forward_step_of_local_kernel (K := fun x x' => ratIndicator (x' =
      ψ x)) (indicator_mem_of_local_forall b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).commutant_bound_of_pow_sub
  · rw [sum_indicator_eq_mul2, hT]
  · obtain rfl : x' = ψ x := rat_indicator_ne_zero_iff.1 h'
    exact hw x (hT x ▸ h)

theorem value_le_of_move_vertex (a : WeightedTensor) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → EuclideanPlane) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.withGeometry y a.wt a.w0).eval3 F ≤ a.eval3 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := weighted_val_update_le F.toTensorValuation h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.distEq, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (ofFlat F.toTensorValuation y).weightedValue a.T a.wt + a.w0 ≤ (ofFlat F.toTensorValuation a.y).weightedValue a.T a.wt + a.w0 + _
  linarith

private theorem value_le_of_ex_le_mul_exp {a b : WeightedTensor} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.eval3 F ≤ b.eval3 F + s := by
  rw [WeightedTensor.ex_eq_exp_of_ne_zero F 1 ha, WeightedTensor.ex_eq_exp_of_ne_zero F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem copy_value_le {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.diagonalColorTensor v₀ c q).eval3 F ≤ a.eval3 F + Real.pi * R * Real.log (Fintype.card M) :=
  value_le_of_ex_le_mul_exp F ((WeightedTensor.forward_to_copy_label a v₀ c q).ne_zero_of_ne_zero h0) h0
      (WeightedTensor.ex_attach_copies_le F a v₀ c q hR hq one_pos)

theorem value_convex (a : WeightedTensor) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.withGeometry (s • y + t • y') (s • w + t • w') (s * c + t * c')).eval3 F ≤
      s * (a.withGeometry y w c).eval3 F + t * (a.withGeometry y' w' c').eval3 F := by
  have h := (weighted_val_joint_convex F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (ofFlat F.toTensorValuation (s • y + t • y')).weightedValue a.T (s • w + t • w') ≤
    s * (ofFlat F.toTensorValuation y).weightedValue a.T w + t * (ofFlat F.toTensorValuation y').weightedValue a.T w' at h
  change (ofFlat F.toTensorValuation (s • y + t • y')).weightedValue a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((ofFlat F.toTensorValuation y).weightedValue a.T w + c) + t * ((ofFlat F.toTensorValuation y').weightedValue a.T w' + c')
  linarith

theorem relabel_congr (a : WeightedTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.withGeometry y w c = a.withGeometry y' w' c' := by rw [hy, hw, hc]

theorem vertical_add (s t : ℝ) : (!₂[0, s] : EuclideanPlane) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem smul_vertical (s t : ℝ) : s • (!₂[0, t] : EuclideanPlane) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem plane_zero_eq_zero : (!₂[0, 0] : EuclideanPlane) = 0 := by
  ext i
  fin_cases i <;> simp

theorem norm_vertical_of_nonneg {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def diagonalPair (s : ℝ) (t u : Compatibility A) : WeightedTensor := contract2 s t u fun β α => ratIndicator (β = α)

theorem pair_value_add_log_card (s : ℝ) (t u : Compatibility A) :
    (pair2 s t u).eval3 F + s * Real.log (Fintype.card A) = (diagonalPair s t u).eval3 F :=
  (congrArg (· + _) (WeightedTensor.value_up F (diagonalPair s t u) _)).trans (neg_add_cancel_right ..)

theorem diagonal_pair_tensor_eq_sum (s : ℝ) (t u : Compatibility A) (z) :
    (diagonalPair s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_indicator_eq_mul_rev β _)

theorem identity_tensor_eq_indicator (ω : A) (z) : (Compatibility.basis2 A).T ω z = ratIndicator (z () = ω) :=
    (ite_eq_rat_indicator_mul 1).trans (mul_one _)

theorem identity_weight_eq_zero (z) : (Compatibility.basis2 A).UpperStack z = 0 := (add_zero _).trans sum_const_zero

theorem exists_identity_tensor_ne_zero [Nonempty A] : ∃ ω, (Compatibility.basis2 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (identity_tensor_eq_indicator ..).trans_ne (rat_indicator_ne_zero_iff.2 rfl)⟩⟩

def prependBasisAssignment (s : ℝ) (u : Compatibility A) (ω : A) (x : ∀ v, u.X v) : ∀ v,
    (diagonalPair s (Compatibility.basis2 A) u).X v := Sum.rec (fun _ => ω) x

theorem diagonal_tensor_canonical_lift (s : ℝ) (u : Compatibility A) (ω x) : (diagonalPair s (Compatibility.basis2 A) u).T
    (prependBasisAssignment s u ω x) = u.T ω x :=
  (diagonal_pair_tensor_eq_sum ..).trans ((sum_congr rfl fun _ _ =>
      congrArg (· * _) (identity_tensor_eq_indicator ..)).trans (sum_indicator_eq_mul_rev _ _))

theorem diagonal_weight_canonical_lift (s : ℝ) (u : Compatibility A) (ω x) : (diagonalPair s
    (Compatibility.basis2 A) u).UpperStack (prependBasisAssignment s u ω x) = u.UpperStack x :=
  (kernel_pair_upper_stack ..).trans ((congrArg (· + _) (identity_weight_eq_zero _)).trans (zero_add _))

theorem identity_diagonal_tensor_ne_zero (s : ℝ) {u : Compatibility A} (hu : ∃ ω, u.T ω ≠ 0) :
    (diagonalPair s (Compatibility.basis2 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨prependBasisAssignment s u ω x, (diagonal_tensor_canonical_lift ..).trans_ne hx⟩

section oppositeSideDelta
variable (s : ℝ) (u : Compatibility A) (m : ℕ)

def oppositeSideDelta : WeightedTensor := StackedPowers.stack fun _ : Fin m => diagonalPair s (Compatibility.basis2 A) u

variable {m} in
def stackLift (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (oppositeSideDelta s u m).X v :=
  fun p => prependBasisAssignment s u (ω p.1) (x p.1) p.2

theorem stack_tensor_lift_eq_prod (ω x) : (oppositeSideDelta s u m).T (stackLift s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (diagonalPair s (Compatibility.basis2 A) u).T (prependBasisAssignment s u (ω p)
      (x p))) _ fun p => diagonal_tensor_canonical_lift s u (ω p) (x p)

theorem stack_weight_lift_eq_sum (ω x) : (oppositeSideDelta s u m).UpperStack (stackLift s u ω x) = ∑ p, u.UpperStack (x p) :=
  (StackedPowers.upper_stack_stack ..).trans (sum_congr rfl fun p _ => diagonal_weight_canonical_lift s u (ω p) (x p))

variable {u}
theorem diagonal_stack_tensor_ne_zero (hu : ∃ ω, u.T ω ≠ 0) : (oppositeSideDelta s u m).T ≠ 0 :=
    StackedPowers.stack_tensor_ne_zero fun _ => identity_diagonal_tensor_ne_zero s hu

theorem diagonal_stack_value_eq_mul (hu : ∃ ω, u.T ω ≠ 0) : (oppositeSideDelta s u m).eval3 F =
    m * (diagonalPair s (Compatibility.basis2 A) u).eval3 F := by
  rw [oppositeSideDelta, StackedPowers.value_stack_eq_sum F _ fun _ => identity_diagonal_tensor_ne_zero s hu,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end oppositeSideDelta

theorem identity_diagonal_value [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (diagonalPair s (Compatibility.basis2 A) (Compatibility.basis2 A)).eval3 F = s * Real.log (Fintype.card A) := by
  have h := ex_identity_pair_eq_one (A := A) F hs 1
  rw [WeightedTensor.ex_eq_exp_of_ne_zero F 1 (a := pair2 s _ _) (identity_diagonal_tensor_ne_zero s
      exists_identity_tensor_ne_zero), div_one, Real.exp_eq_one_iff] at h
  rw [← pair_value_add_log_card, h, zero_add]

end AuxiliaryTheory.PlanarValuation.CoordinateSplitting2
