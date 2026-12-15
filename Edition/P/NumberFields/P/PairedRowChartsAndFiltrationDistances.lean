/- Reading edition
Derives filtration distance bounds, constructs paired row transformations and their
swapping involution, and proves that unit row scalings preserve model values.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2.PairedRowGeometry
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.E.InfiniteDepthScaling (SeparatedByPoints)

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem dist_smul_add_nonpos_of_gram {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (hGramLower7 : (c + 2) * norm2 z ^ 2 - κ ≤ pairing2 h z) (hDistLe35 : dist h V ≤ c * norm2 z)
    (hzV : pairing2 z V = 2 * norm2 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := inner_box_left_of_compatible h (c • z) V
  rw [inner_smul_right2] at hy
  have hn := normOf_box_sq (c • z) V
  rw [normOf_smul, inner_smul_left2] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm2 z) ^ 2 := pow_le_pow_left₀ dist_nonneg hDistLe35 2
  rw [dist_sq_eq_norm_sq_sub_inner] at hsq
  have hd := dist_sq_eq_norm_sq_sub_inner h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_two_smul_eq_sqrt_of_gram {z V : X} {κ : ℝ}
    (hGramIdentity : pairing2 V V + 4 * norm2 z ^ 2 - 4 * pairing2 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq_norm_sq_sub_inner V ((2 : ℝ≥0) • z)
  rw [normOf_smul, inner_smul_right2, ← inner_self, inner_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hGramIdentity]
  ring_nf

theorem dist_smul_add_le_dist_two_smul (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_box_smul_same c 2 z]
  simpa using dist_box_eq_of_compatible (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem dist_smul_add_two_le_sqrt {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (hGramLower7 : (c + 2) * norm2 z ^ 2 - κ ≤ pairing2 h z) (hDistLe35 : dist h V ≤ c * norm2 z)
    (hzV : pairing2 z V = 2 * norm2 z ^ 2 - κ) (hGramIdentity : pairing2 V V + 4 * norm2 z ^ 2 - 4 * pairing2 z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (dist_smul_add_nonpos_of_gram hGramLower7 hDistLe35 hzV) (dist_smul_add_le_dist_two_smul z V c)
    _ = √(2 * κ) := by rw [zero_add, dist_two_smul_eq_sqrt_of_gram hGramIdentity]

omit [CompleteCATZeroSpace X] in
theorem dist_smul_self_of_le_one {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm2 x := by
  have h := MetricCone.dist_scale c 1 x
  rw [one_smul] at h
  rw [h, MetricCone.norm2, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : PrimeCoordinates.ResidueClosureModel p)

theorem filtration_two_nonzero_eq_add {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    perfectFieldFiltration p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have hNZeroNeOne : N 0 ≠ N 1 := hN.ne (by simp)
  unfold perfectFieldFiltration
  refine (PrimeCoordinates.supportFiberLimit_subset_zero p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v hWitness
    simp only [Finset.mem_insert, Finset.mem_singleton] at hWitness
    rcases hWitness with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v hWitness hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hWitness
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (PrimeCoordinates.supportFiberLimit_pair p _ s hNZeroNeOne).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem dist_perfect_field_filtration_le_sum {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (perfectFieldFiltration p N z s) (perfectFieldFiltration p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold perfectFieldFiltration
  refine (PrimeCoordinates.dist_supportFiberLimit_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem dist_filtration_add_le_tail_norms (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : ResidueClosureWittVectors p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, norm2 (u v.succ.succ) := by
  have hK : Function.Injective (fun v => residueProjectivePoint (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have hDistEstimate := filtration_two_nonzero_eq_add W hK (u 0) (u 1) (wittResiduePoint s)
  calc dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s)) (u 0 ⊞₂ u 1)
      = dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s))
          (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u' (wittResiduePoint s)) := by rw [hDistEstimate]
    _ ≤ ∑ v, dist (u v) (u' v) := dist_perfect_field_filtration_le_sum W hK u u' _
    _ = ∑ v : Fin k, MetricCone.norm2 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', MetricCone.norm2]

end Strong

section JetIndex
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem row_shear_apply_top {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    addRowsWithCoefficients top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [addRowsWithCoefficients]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem row_shear_apply_off_top {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : addRowsWithCoefficients top bot c w α l = w α l := by
  simp [addRowsWithCoefficients, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem ext_top_bot_and_complement {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (hAgree8 : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact hAgree8 α h h'

omit [Fintype B] [DecidableEq σ] in
def bottomRowScale (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem bottom_row_scale_at_bot {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    bottomRowScale bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem bottom_row_scale_off_bot {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    bottomRowScale bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def transformRowPairs (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  addRowsWithCoefficients bot top (fun _ => 1) (scaleRows (bottomRowScale bot (y - x)) (addRowsWithCoefficients top bot (fun _ => x) w))

theorem pair_chart_apply_off_pair {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : transformRowPairs top bot x y w α l = w α l := by
  rw [transformRowPairs, row_shear_apply_off_top _ _ _ h', scaleRows, bottom_row_scale_off_bot _ h',
    one_mul, row_shear_apply_off_top _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (hDisjoint7 : ∀ β β', top β ≠ bot β')
include ht hDisjoint7

theorem pair_chart_apply_top (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    transformRowPairs top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [transformRowPairs, row_shear_apply_off_top _ _ _ (fun β' => (hDisjoint7 β β').symm), scaleRows,
    bottom_row_scale_off_bot _ (fun β' => (hDisjoint7 β β').symm), one_mul, row_shear_apply_top ht]

include hb in
theorem pair_chart_apply_bot (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    transformRowPairs top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [transformRowPairs, row_shear_apply_top hb, scaleRows, scaleRows, bottom_row_scale_at_bot hb,
    bottom_row_scale_off_bot _ (fun β' => (hDisjoint7 β β').symm), row_shear_apply_top ht,
    row_shear_apply_off_top _ _ _ (fun β' => hDisjoint7 β' β)]
  ring

end JetIndex

section Swap
variable {σ B : Type} {top bot : B → σ}

def swapPairedRows (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem swap_paired_rows_top (ht : Function.Injective top) (β : B) :
    swapPairedRows top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem swap_paired_rows_bot (hb : Function.Injective bot) (hDisjoint7 : ∀ β β', top β ≠ bot β')
    (β : B) : swapPairedRows top bot (bot β) = top β := by
  rw [swapPairedRows, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => hDisjoint7 β' β e, hb.extend_apply]

theorem swap_paired_rows_off_pair {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    swapPairedRows top bot α = α := by
  rw [swapPairedRows, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem swap_paired_rows_involutive (ht : Function.Injective top) (hb : Function.Injective bot)
    (hDisjoint7 : ∀ β β', top β ≠ bot β') : Function.Involutive (swapPairedRows top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [swap_paired_rows_top ht, swap_paired_rows_bot hb hDisjoint7]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [swap_paired_rows_bot hb hDisjoint7, swap_paired_rows_top ht]
  simp only [not_exists] at h h'
  rw [swap_paired_rows_off_pair h h', swap_paired_rows_off_pair h h']

theorem pair_chart_comp_swap_paired_rows {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (hDisjoint7 : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    transformRowPairs top bot x y w ∘ swapPairedRows top bot = transformRowPairs top bot y x w := by
  refine ext_top_bot_and_complement (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, swap_paired_rows_top ht, pair_chart_apply_bot ht hb hDisjoint7,
      pair_chart_apply_top ht hDisjoint7]
  · funext l
    simp only [Function.comp_apply, swap_paired_rows_bot hb hDisjoint7, pair_chart_apply_bot ht hb hDisjoint7,
      pair_chart_apply_top ht hDisjoint7]
  · funext l
    simp only [Function.comp_apply, swap_paired_rows_off_pair h h', pair_chart_apply_off_pair _ _ _ h h']

end Swap

section Frames
variable {A : LocalExpansionData} {𝒜 σ : Type} (P : A.pairConsistencyIndicator)

theorem frame_at_of_unit_row_scaling {w : σ → 𝒜 → A.CoordPolynomial} {u : σ → A.CoordPolynomial} (hw : IsFrameAtPrime P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : IsFrameAtPrime P (scaleRows u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := PrimeCoordinates.PrimeFieldClosure P.1))
  unfold IsFrameAtPrime IsFrame2 at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [scaleRows, WittVector.mul_coeff_zero, Units.smul_def]

theorem is_unit_eval_bottom_row_scale {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.CoordPolynomial}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (bottomRowScale bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [bottom_row_scale_at_bot hb]
  · rw [bottom_row_scale_off_bot _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem shear_scaled_rows_eq_scale_sheared {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (hDisjoint7 : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.CoordPolynomial) (Q c : A.CoordPolynomial)
    (t : ResidueClosureWittVectors P.1) (h : P.2 Q * t = P.2 c) :
    inverseBasisMatrix top bot t (Matrix.of fun α l => P.2 (scaleRows (bottomRowScale bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (scaleRows (bottomRowScale bot Q) (addRowsWithCoefficients top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [inverseBasisMatrix, addRowsWithCoefficients, scaleRows, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, bottom_row_scale_at_bot hb, bottom_row_scale_off_bot _ (fun β' => (hDisjoint7 β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : IntervalDimensionModel A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem point_to_model_unit_row_scaling {P : A.pairConsistencyIndicator} (hP : P ∈ S.W) {E : PrimePowerApproximation A n P 𝒜}
    (exists_uniform_multiplier_of_lifts : Uniform2 fun ω α => E α ω) {w : σ → 𝒜 → A.CoordPolynomial} {u : σ → A.CoordPolynomial} (hw : IsFrameAtPrime P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.point2 (scaleRows u w) a P E = S.point2 w a P E := by
  have e := (S.cont P hP).spanningFamily.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) exists_uniform_multiplier_of_lifts
    hw hu
  simp only [IntervalDimensionModel.point2, scaleRows, map_mul]
  exact e

end Frames
theorem is_unit_sub_int_cast_of_ne_mod {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : ResidueClosureWittVectors p) - (b : ResidueClosureWittVectors p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p) (a : ZMod p) =
      algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective e'

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2.PairedRowGeometry
