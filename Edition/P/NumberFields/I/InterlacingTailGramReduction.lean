/- Reading edition
Uses tail sum recurrences and unit row operations to identify the Gram pairing of a
remainder with a sheared depth weight when their row tails satisfy the required bounds.
-/

import P.NumberFields.D.DepthWitnessAndRowGramImplications
import P.NumberFields.R.RowInterpolationWitnessReduction
import P.NumberFields.F.FrameShearsAndModelPointGeometry

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace ScaledDepthWitnessOfPairWitness

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def singleWeight (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def blockMinGramPairing2 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ n κ x y * b y

def rowMinMoment (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem block_min_gram_pairing_add_right [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    blockMinGramPairing2 κ a (b + b') = blockMinGramPairing2 κ a b + blockMinGramPairing2 κ a b' := by
  simp only [blockMinGramPairing2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem block_gram_smul_add_left [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    blockMinGramPairing2 κ (θ • b + r) e = θ * blockMinGramPairing2 κ b e + blockMinGramPairing2 κ r e := by
  simp only [blockMinGramPairing2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem block_min_gram_pairing_single_weight [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    blockMinGramPairing2 κ r (singleWeight q) = κ * rowMinMoment r q.1 q.2 := by
  simp only [blockMinGramPairing2, singleWeight, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [rowMinMoment, EffectiveMixedShimuraModelForm.blockMinGram, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [EffectiveMixedShimuraModelForm.blockMinGram, hρ]
  · simp

omit [DecidableEq σ] in
theorem row_min_moment_zero (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    rowMinMoment r ρ 0 = (level2 (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [rowMinMoment, level2]

omit [DecidableEq σ] in
theorem row_min_moment_succ (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    rowMinMoment r ρ (k + 1) = rowMinMoment r ρ k + (level2 (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [rowMinMoment, level2, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem depth_weight_zero (α γ : σ) (h : 0 < n) :
    adjacentPairWeights α γ (⟨0, h⟩ : Fin n) = singleWeight (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [adjacentPairWeights, singleWeight, Fin.ext_iff]

theorem depth_weight_succ {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    adjacentPairWeights α γ (⟨k + 1, h⟩ : Fin n) =
        singleWeight (α, ⟨k + 1, h⟩) + singleWeight (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [adjacentPairWeights, singleWeight, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [adjacentPairWeights, singleWeight, Fin.ext_iff, hl]
    · simp [adjacentPairWeights, singleWeight, hl, hl']

theorem block_gram_depth_swap_of_tail_eq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : level2 (fun i => r (α, i)) j = level2 (fun i => r (γ, i)) j) :
    blockMinGramPairing2 κ r (adjacentPairWeights α γ j) = blockMinGramPairing2 κ r (adjacentPairWeights γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [depth_weight_zero, depth_weight_zero, block_min_gram_pairing_single_weight, block_min_gram_pairing_single_weight]
    simp only [row_min_moment_zero]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [depth_weight_succ hαγ, depth_weight_succ hαγ.symm, block_min_gram_pairing_add_right, block_min_gram_pairing_add_right,
      block_min_gram_pairing_single_weight, block_min_gram_pairing_single_weight, block_min_gram_pairing_single_weight, block_min_gram_pairing_single_weight]
    simp only [row_min_moment_succ]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem depth_weight_top_tail {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    level2 (fun i => adjacentPairWeights α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold level2
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [adjacentPairWeights, hαγ, hi]) (by simp)]
  simp [adjacentPairWeights]

theorem depth_weight_bot_tail {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    level2 (fun i => adjacentPairWeights α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold level2
  cases k with
  | zero => simp [adjacentPairWeights, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [adjacentPairWeights, hαγ.symm]
      omega) (by simp)]
    simp [adjacentPairWeights, hαγ.symm]

theorem tail_sum_mul_add (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    level2 (fun i => θ * f i + g i) m = θ * level2 f m + level2 g m := by
  simp only [level2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem tail_sum_eq_head_add_tail (f : Fin n → ℝ≥0) (i : Fin n) : level2 f i = f i + level2 f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hWitness : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [level2, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem exists_depth_split_of_interlacing {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : InterlacingTails (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • adjacentPairWeights X Y j + r ∧
      (∀ m, level2 (fun i => r (Y, i)) m ≤ level2 (fun i => r (X, i)) m) ∧
      level2 (fun i => r (X, i)) j = level2 (fun i => r (Y, i)) j := by
  set e := adjacentPairWeights X Y j with he
  set θ : ℝ≥0 := level2 (fun i => a (X, i)) j - level2 (fun i => a (Y, i)) j with hθ
  have hThetaEqDiff : (θ : ℝ) = level2 (fun i => a (X, i)) j - level2 (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, adjacentPairWeights]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := tail_sum_eq_head_add_tail (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6 := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6 ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := tail_sum_eq_head_add_tail (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6 := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6 ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have hComp2 : ∀ ρ m, (level2 (fun i => a (ρ, i)) m : ℝ) =
      θ * level2 (fun i => e (ρ, i)) m + level2 (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := tail_sum_mul_add θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := hComp2 X m
    have h2 := hComp2 Y m
    rw [he, depth_weight_top_tail hXY] at h1
    rw [he, depth_weight_bot_tail hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases hMLeJ2 : m ≤ (j : ℕ)
      · have hMEqJ : m = j := by omega
        rw [ite_eq_left hMLeJ2] at h1
        subst hMEqJ
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right hMLeJ2] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := hComp2 X j
    have h2 := hComp2 Y j
    rw [he, depth_weight_top_tail hXY, ite_eq_left le_rfl] at h1
    rw [he, depth_weight_bot_tail hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights

section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
  {ξ : WittFrameCombination W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → SampleDomain → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem isFrame_of_unit_row_scaling {M : Matrix σ A (ResidueClosureWittVectors p)} (hM : IsFrame2 M) (v : σ → ResidueClosureWittVectors p)
    (hWitness : ∀ α, IsUnit (v α)) :
    IsFrame2 (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (hWitness α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold IsFrame2
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem update_row_smul_add_eq_scale_then_add {M : Matrix σ A (ResidueClosureWittVectors p)} {X Y : σ} (hXY : X ≠ Y) (d : ResidueClosureWittVectors p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : ResidueClosureWittVectors p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : ResidueClosureWittVectors p)) Y d α * M α l) Y +
          ((p : ResidueClosureWittVectors p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : ResidueClosureWittVectors p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem isUnit_update_one {Y : σ} {d : ResidueClosureWittVectors p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : ResidueClosureWittVectors p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem is_frame_update_row_add_smul {M : Matrix σ A (ResidueClosureWittVectors p)} (hM : IsFrame2 M) {X Y : σ} (hXY : X ≠ Y)
    {d : ResidueClosureWittVectors p}
    (hd : IsUnit d) : IsFrame2 (M.updateRow Y (d • M Y + M X)) := by
  rw [update_row_smul_add_eq_scale_then_add hXY d]
  exact SlopeEstimates.ModelPointGeometry.is_frame_update_row_add_smul (isFrame_of_unit_row_scaling hM _ (isUnit_update_one hd)) (Ne.symm hXY) _

theorem combination_update_of_tail_le (hr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {M : Matrix σ A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) {X Y : σ} (hXY : X ≠ Y) {d : ResidueClosureWittVectors p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, level2 (fun i => b (Y, i)) m ≤ level2 (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [update_row_smul_add_eq_scale_then_add hXY d, hr.shearMatrix Z _ b Y X 0 1 (Ne.symm hXY) hDataZ
      (isFrame_of_unit_row_scaling hM _ (isUnit_update_one hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ hDataZ hM (isUnit_update_one hd)

theorem combination_shear_eq_update_swap (hr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {M : Matrix σ A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) {X Y : σ} (hXY : X ≠ Y) {d : ResidueClosureWittVectors p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, level2 (fun i => b (Y, i)) m ≤ level2 (fun i => b (X, i)) m) :
    ξ Z (rowShear X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : IsFrame2 (rowShear X Y d M) :=
      SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows (RowPairSupportReduction.injective_unit_pair_of_ne hXY) d hM
  rw [← combination_update_of_tail_le hr hDataZ hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ hDataZ (is_frame_update_row_add_smul hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, rowShear, inverseBasisMatrix, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, rowShear, inverseBasisMatrix, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, rowShear, inverseBasisMatrix, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp

theorem gram_shear_depth_of_tail_eq (hr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {M : Matrix σ A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) {X Y : σ} (hXY : X ≠ Y) {d : ResidueClosureWittVectors p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, level2 (fun i => r (Y, i)) m ≤ level2 (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : level2 (fun i => r (X, i)) j = level2 (fun i => r (Y, i)) j) :
    pairing2 (ξ Z M r) (ξ Z (rowShear X Y d M) (adjacentPairWeights X Y j)) =
             blockMinGramPairing2 κ r (adjacentPairWeights X Y j) := by
  have he : ∀ m, level2 (fun i => adjacentPairWeights X Y j (Y, i)) m ≤
      level2 (fun i => adjacentPairWeights X Y j (X, i)) m := by
    intro m
    rw [depth_weight_top_tail hXY, depth_weight_bot_tail hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => adjacentPairWeights X Y j (Equiv.swap X Y q.1, q.2)) =
      adjacentPairWeights Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [adjacentPairWeights, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [adjacentPairWeights, hXY, Ne.symm hXY]
      · simp [adjacentPairWeights, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [combination_shear_eq_update_swap hr hDataZ hM hXY hd he, hswap, ← combination_update_of_tail_le hr hDataZ hM hXY hd hr₁,
    hr.gram Z _ r _ hDataZ (is_frame_update_row_add_smul hM hXY hd)]
  exact (block_gram_depth_swap_of_tail_eq κ r hXY j hr₂).symm

end Frames

end ScaledDepthWitnessOfPairWitness

open Classical in
theorem scaled_depth_witness_of_pair_witness : ScaledDepthWitnessOfPairWitness := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c hDataZ hw hinj hI hP
  obtain ⟨B₀, hSubsetF, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, IsFrame2 (inverseBasisMatrix top bot t w) :=
      fun t => SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows hinj t hw
  have hFramePres : ∀ (t : ResidueClosureWittVectors p) {M : Matrix σ A (ResidueClosureWittVectors p)}, IsFrame2 M →
      IsFrame2 (rowShear (top β) (bot β) t M) :=
    fun t _ hM => SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows (RowPairSupportReduction.injective_unit_pair_of_ne hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := adjacentPairWeights (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, adjacentPairWeights]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have hSizeBound29 : ∀ t, ξ Z (inverseBasisMatrix top bot t w) e = ξ Z (rowShear (top β) (bot β) t w) e :=
      fun t =>
    RowPairSupportReduction.combination_eq_of_agree_on_support hr hDataZ S (hframe t) (hFramePres t hw)
        (RowPairSupportReduction.add_scaled_rows_eq_shear_on_pair hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 hSubsetF h (Finset.mem_insert_self _ _)
  have hSmulCompat : ∀ t, ξ Z (inverseBasisMatrix top bot t w) (θ • e) = θ • ξ Z (inverseBasisMatrix top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e hDataZ (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [LocalModels.ProjectiveFiltration.eval_smul_of_ne_zero, hSmulCompat]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (hSizeBound29 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra hTNotMem
    apply ht
    rw [LocalModels.ProjectiveFiltration.eval_smul_of_ne_zero, hSmulCompat]
    exact congrArg (θ • ·) ((hB t hTNotMem _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (hSizeBound29 _).symm)
  have third_joint_of_generation_and_bounds : (θ • c).degree4 ≤ θ * (mass2 n κ (fun i => e (top β, i)) - mass2 n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).degree4 = θ * c.degree4 := by
      simp [LocalModels.ProjectiveFiltration.degree4, LocalModels.ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have hSmulEqMassDiff : pairedMassDifference κ top bot (θ • e) =
      θ * (mass2 n κ (fun i => e (top β, i)) - mass2 n κ fun i => e (bot β, i)) := by
    unfold pairedMassDifference
    rw [Finset.sum_eq_single β]
    · simp only [EffectiveMixedShimuraModelForm.mass2, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ hBetaNe
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hBetaNe (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hBetaNe (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [EffectiveMixedShimuraModelForm.mass2, h1, h2]
    · simp
  have hWitness : ∀ v, pairing2 (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a)
      (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) e) ≤
      c.localPairing (residueProjectivePoint (N v : ZMod p)) (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) := by
    intro v
    set u : ResidueClosureWittVectors p := (N v : ResidueClosureWittVectors p) with hu
    set M := inverseBasisMatrix top bot u w with hM
    obtain ⟨theta, r, hθ₁, hsplit, hr₁, hr₂⟩ := ScaledDepthWitnessOfPairWitness.exists_depth_split_of_interlacing hXY (hI β) j
    have hReductionEqCoeff : residueProjectivePoint (N v : ZMod p) = ((u.coeff 0 : PrimeCoordinates.PrimeFieldClosure p) : OnePoint (PrimeCoordinates.PrimeFieldClosure p)) := by
      simp only [residueProjectivePoint, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 hSubsetF h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hFiberAtU := hB _ huB u rfl
    have hXiMNormSq : norm2 (ξ Z M e) ^ 2 = ScaledDepthWitnessOfPairWitness.blockMinGramPairing2 κ e e := by
      rw [← inner_self]
      exact hr.gram Z M e e hDataZ (hframe u)
    have hXiWNormSq : norm2 (ξ Z w e) ^ 2 = ScaledDepthWitnessOfPairWitness.blockMinGramPairing2 κ e e := by
      rw [← inner_self]
      exact hr.gram Z w e e hDataZ hw
    have hNormEq9 : norm2 c = norm2 (ξ Z M e) := by
      rw [← LocalModels.ProjectiveFiltration.normFromZero_genericFiber c ((u.coeff 0 : PrimeCoordinates.PrimeFieldClosure p) : OnePoint (PrimeCoordinates.PrimeFieldClosure p)), hFiberAtU.1,
          hM, hSizeBound29]
    have hcon : ScaledDepthWitnessOfPairWitness.blockMinGramPairing2 κ e e ≤ c.localPairing (residueProjectivePoint (N v : ZMod p)) (ξ Z M e) := by
      rw [← hXiWNormSq, hReductionEqCoeff, hM, hSizeBound29]
      exact hFiberAtU.2
    have hlip := LocalModels.ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm c (residueProjectivePoint (N v : ZMod p)) (ξ Z M e) (theta • ξ Z M e)
    have hdist : dist (ξ Z M e) (theta • ξ Z M e) = (1 - theta) * norm2 (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - theta := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (theta • ξ Z M e) ^ 2 = ((1 - theta) * norm2 (ξ Z M e)) ^ 2 := by
        rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, inner_self]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (normOf_nonneg _)) two_ne_zero).1 h2
    have hcst : pairing2 (LocalModels.ProjectiveFiltration.constantLift (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) (ξ Z M r)) c =
        ScaledDepthWitnessOfPairWitness.blockMinGramPairing2 κ r e := by
      refine tendsto_nhds_unique (LocalModels.ProjectiveFiltration.tendsto_gram_genericFiber _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : PrimeCoordinates.PrimeFieldClosure p => (t : OnePoint (PrimeCoordinates.PrimeFieldClosure p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra hTNotMem
        apply hx
        have hTNotMemBase : t ∉ B₀ := fun h => hTNotMem (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => hTNotMem (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := RowPairSupportReduction.combination_eq_of_agree_on_support hr hDataZ S (hFramePres (t' - u) (hframe u))
            (hFramePres t' hw)
          (RowPairSupportReduction.shear_sub_after_add_scaled_rows hinj β t' u w) he0
        beta_reduce
        rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, (hB t hTNotMemBase t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (ScaledDepthWitnessOfPairWitness.gram_shear_depth_of_tail_eq hr hDataZ (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = theta • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r hDataZ (hframe u), hr.smul Z _ theta e hDataZ (hframe u)]
    have hNormDecomp := LocalModels.ProjectiveFiltration.local_pairing_add_limit_le c (residueProjectivePoint (N v : ZMod p)) (theta • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at hNormDecomp
    have hip : pairing2 (ξ Z M a) (ξ Z M e) = theta * ScaledDepthWitnessOfPairWitness.blockMinGramPairing2 κ e e + ScaledDepthWitnessOfPairWitness.blockMinGramPairing2 κ
        r e := by
      rw [hr.gram Z M a e hDataZ (hframe u)]
      conv_lhs => rw [hsplit]
      exact ScaledDepthWitnessOfPairWitness.block_gram_smul_add_left κ theta e r e
    have hsq : (1 - (theta : ℝ)) * norm2 (ξ Z M e) * norm2 (ξ Z M e) =
        (1 - theta) * ScaledDepthWitnessOfPairWitness.blockMinGramPairing2 κ e e := by
      rw [mul_assoc, ← sq, hXiMNormSq]
    rw [hdist, hNormEq9, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, pairing2 (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a)
      (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) (θ • e)) ≤
      (θ • c).localPairing (residueProjectivePoint (N v : ZMod p)) (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) := by
    intro v
    rw [hSmulCompat, inner_smul_right2, LocalModels.ProjectiveFiltration.local_pairing_smul_right]
    exact mul_le_mul_of_nonneg_left (hWitness v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
