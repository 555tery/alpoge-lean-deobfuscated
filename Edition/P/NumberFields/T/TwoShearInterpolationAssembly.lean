/- Reading edition
Combines the two shear identity, Gram estimates, a cone distance bound and interpolation
tail control using unit differences of distinct residue lifts.
-/

import P.NumberFields.P.PairedRowShearsAndTwoRowGramBounds

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace TwoRowShearBoxIdentity

variable {p : ℕ} [Fact p.Prime]

def transformRowPair {A : Type} (a b c d : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) : Matrix Bool A (ResidueClosureWittVectors p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem shear_eq_transform_row_pair {A : Type} (t : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) :
    twoRowShear t w = transformRowPair 1 t 0 1 w := by
  funext α l
  cases α <;> simp [twoRowShear, inverseBasisMatrix, transformRowPair]

theorem isFrame_transform_of_isUnit_det {A : Type} {w : Matrix Bool A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) {a b c d : ResidueClosureWittVectors p}
    (h : IsUnit (a * d - b * c)) : IsFrame2 (transformRowPair a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IsFrame2 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, transformRowPair, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have hKeyTrue := key true
  have hKeyFalse := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at hKeyTrue hKeyFalse
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * hKeyFalse - c.coeff 0 * hKeyTrue
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * hKeyTrue - b.coeff 0 * hKeyFalse
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}

theorem combination_eq_shear_of_tail_le (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : ResidueClosureWittVectors p) (hαγ : α ≠ γ)
    (hDominates4 : ∀ m, level2 (fun i => a (α, i)) m ≤ level2 (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.shearMatrix Z M a α γ 0 χ hαγ hDataZ hM (fun m => by simpa using hDominates4 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem combination_unit_row_scale (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) (a : Bool × Fin n → ℝ≥0) (u : Bool → ResidueClosureWittVectors p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u hDataZ hM hu

theorem adjacent_true_tail_le_false (j : Fin n) (m : ℕ) :
    level2 (fun i => adjacentLevelWeights j (true, i)) m ≤ level2 (fun i => adjacentLevelWeights j (false, i)) m := by
  have hr : level2 (fun i => adjacentLevelWeights j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold level2 adjacentLevelWeights
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold level2 adjacentLevelWeights
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem adjacent_shear_eq_pair_transform (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {w : Matrix Bool A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) (j : Fin n) {N N' : ResidueClosureWittVectors p} (h : IsUnit (N' - N)) :
    ξ Z (twoRowShear N w) (adjacentLevelWeights j) = ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights j) := by
  set χ : ResidueClosureWittVectors p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hChiUnit : IsUnit χ := h.unit⁻¹.isUnit
  rw [shear_eq_transform_row_pair]
  calc ξ Z (transformRowPair 1 N 0 1 w) (adjacentLevelWeights j) = ξ Z (transformRowPair 1 N χ (χ * N') w) (adjacentLevelWeights j) :=
        combination_eq_shear_of_tail_le (M := transformRowPair 1 N 0 1 w) hξ hDataZ (isFrame_transform_of_isUnit_det hw (by simp)) _ true false χ
            (by decide)
          (adjacent_true_tail_le_false j) (by
            funext α l
            cases α
            · simp [transformRowPair, Matrix.updateRow_apply]
            · simp [transformRowPair, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights j) :=
        combination_unit_row_scale (M := transformRowPair 1 N 1 N' w) hξ hDataZ
            (isFrame_transform_of_isUnit_det hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hChiUnit])
          (by
            funext α l
            cases α
            · simp [transformRowPair]
            · simp [transformRowPair]
              ring)

theorem pair_transform_swap_weights (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {w : Matrix Bool A (ResidueClosureWittVectors p)}
    {N N' : ResidueClosureWittVectors p} (hM : IsFrame2 (transformRowPair 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (transformRowPair 1 N' 1 N w) a = ξ Z (transformRowPair 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (transformRowPair 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) hDataZ hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (transformRowPair 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      transformRowPair 1 N' 1 N w := by
    funext α l
    cases α <;> simp [transformRowPair]
  rw [hsub]
  congr 1
  funext q
  simp

theorem adjacent_add_swap_eq_prime_power (j : Fin n) :
    (adjacentLevelWeights j + fun q => adjacentLevelWeights j (!q.1, q.2)) = adjacentLevelWeights2 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [adjacentLevelWeights, adjacentLevelWeights2, add_comm]

theorem prime_power_pair_eq_shear (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω))
    {w : Matrix Bool A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) (j : Fin n) {N N' : ResidueClosureWittVectors p} (h : IsUnit (N' - N)) (s : ResidueClosureWittVectors p) :
    ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights2 j) = ξ Z (twoRowShear s w) (adjacentLevelWeights2 j) := by
  rw [shear_eq_transform_row_pair]
  calc ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights2 j) = ξ Z (transformRowPair 1 N 0 (N' - N) w) (adjacentLevelWeights2 j) :=
        combination_eq_shear_of_tail_le (M := transformRowPair 1 N 1 N' w) hξ hDataZ
            (isFrame_transform_of_isUnit_det hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [transformRowPair, Matrix.updateRow_apply]
            · simp [transformRowPair, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (transformRowPair 1 N 0 1 w) (adjacentLevelWeights2 j) :=
        combination_unit_row_scale (M := transformRowPair 1 N 0 1 w) hξ hDataZ (isFrame_transform_of_isUnit_det hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [transformRowPair]
            · simp [transformRowPair])
    _ = ξ Z (transformRowPair 1 s 0 1 w) (adjacentLevelWeights2 j) :=
        combination_eq_shear_of_tail_le (M := transformRowPair 1 N 0 1 w) hξ hDataZ
            (isFrame_transform_of_isUnit_det hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [transformRowPair, Matrix.updateRow_apply]
              ring
            · simp [transformRowPair, Matrix.updateRow_apply])

end TwoRowShearBoxIdentity

open TwoRowShearBoxIdentity in
theorem adjacent_shears_box_eq_prime_power : TwoRowShearBoxIdentity := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s hDataZ hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IsFrame2 (transformRowPair 1 N 1 N' w) := isFrame_transform_of_isUnit_det hw (by convert h' using 1; ring)
  rw [adjacent_shear_eq_pair_transform hξ hDataZ hw j h', adjacent_shear_eq_pair_transform hξ hDataZ hw j h, pair_transform_swap_weights hξ hDataZ hM,
      ← hξ.add Z _ _ _ hDataZ hM,
    adjacent_add_swap_eq_prime_power, prime_power_pair_eq_shear hξ hDataZ hw j h' s]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

private theorem interp_two_cons_zero_eq_box {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    perfectFieldFiltration p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have hNZeroNeOne : N 0 ≠ N 1 := hN.ne (by simp)
  unfold perfectFieldFiltration
  refine (PrimeCoordinates.supportFiberLimit_subset_zero p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (PrimeCoordinates.supportFiberLimit_pair p _ s hNZeroNeOne).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem interp_dist_le_sum_dist {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (perfectFieldFiltration p N z s) (perfectFieldFiltration p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold perfectFieldFiltration
  refine (PrimeCoordinates.dist_supportFiberLimit_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem residue_interp_dist_box_le_tail : InterpolationDistanceToFirstPair := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => residueProjectivePoint (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have hNondeg := interp_two_cons_zero_eq_box W hK (u 0) (u 1) (wittResiduePoint s)
  calc dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s)) (u 0 ⊞₂ u 1)
      = dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s))
          (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u' (wittResiduePoint s)) := by rw [hNondeg]
    _ ≤ ∑ v, dist (u v) (u' v) := interp_dist_le_sum_dist W hK u u' _
    _ = ∑ v : Fin k, MetricCone.norm2 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', MetricCone.norm2]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace TwoRowBoundAssembly

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem shear_coeff_zero (t : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) (α : Bool) (l : A) :
    (twoRowShear t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [twoRowShear, inverseBasisMatrix, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem isFrame_shear (t : ResidueClosureWittVectors p) {w : Matrix Bool A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) :
    IsFrame2 (twoRowShear t w) := by
  unfold IsFrame2 at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        shear_coeff_zero] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem isUnit_int_sub_of_residue_ne {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : ResidueClosureWittVectors p) - (b : ResidueClosureWittVectors p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p) (a : ZMod p) =
      algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective e'

end TwoRowBoundAssembly

open TwoRowBoundAssembly

theorem interpolation_bound_of_two_shears : TwoRowBoundAssembly := by
  intro hPairing2 hInitial4 hIdem3 hDensity hInjectiveInput p _ _ W n ζ ξ κ _ _ _ _ hFBound hCMul A _ _ Z w j k N c s hDataZ hw
      hinj hunit
    hc0 hc1 hcle
  show dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p))
      (fun v => c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j))
      (wittResiduePoint s)) ((∑ v, c v) • ξ Z (twoRowShear s w) (adjacentLevelWeights j)) ≤ √(2 * κ)
  have hframe : ∀ t : ResidueClosureWittVectors p, IsFrame2 (twoRowShear t w) := fun t => isFrame_shear t hw
  have hEvalEq : ∀ v, norm2 (ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j)) =
      norm2 (ξ Z (twoRowShear s w) (adjacentLevelWeights j)) := by
    intro v
    have h1 := (hInitial4 p W n ζ ξ κ hFBound Z (twoRowShear (N v : ResidueClosureWittVectors p) w) j hDataZ (hframe _)).1
    have h2 := (hInitial4 p W n ζ ξ κ hFBound Z (twoRowShear s w) j hDataZ (hframe s)).1
    exact (pow_left_inj₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, hInitialSpec⟩ := hInitial4 p W n ζ ξ κ hFBound Z (twoRowShear s w) j hDataZ (hframe s)
  have hN0NeN1 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have hNondeg := hPairing2 p W n ζ ξ κ hFBound Z w j (N 0) (N 1) s hDataZ hw (isUnit_int_sub_of_residue_ne hN0NeN1)
  have hIndepInst := hInjectiveInput p W k N (fun v =>
      c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j)) s hinj
  simp only [hc0, hc1, one_smul, hNondeg, MetricCone.normOf_smul, hEvalEq] at hIndepInst
  rw [← Finset.sum_mul] at hIndepInst
  have hDensityInst := hDensity p W n ζ ξ κ hFBound hCMul Z w j (k + 2) N c s hDataZ hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hSumEq : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hSumEq] at hDensityInst
  rw [hsum]
  exact hIdem3 p W _ _ _ _ κ hDensityInst (by exact_mod_cast hIndepInst) g2 hInitialSpec

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end
