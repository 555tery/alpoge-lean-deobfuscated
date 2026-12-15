/- Reading edition
Bounds the degree of a geometric row vector acting on a decreasing tower of subobjects by
induction using shear estimates, yielding a degree times log bound plus a quadratic
logarithmic error.
-/

module

public import P.Auxiliary.S.ShearAndScalingDegreeEstimates
public import P.Auxiliary.F.FiltrationMomentsAndIndicators

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
open MetricCone (pairing2 inner_comm)
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem degree_shear_scale_le {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.Generated S) (hV : A.Generated V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : entriesBoundedBy g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalVolume (blockSum2 S V) (fromCols t (x • (t * g))) ≤ d.rationalVolume S t + FiniteRankModel.size2 V * Real.log |(x : ℝ)| +
      4 * sizeLogCost (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (SubmoduleModel.Sub.map_map2 t g V).ge.trans (map_mono2 t h)
  have add := degree_le_of_bounded_shear d hS (generated_direct_sum hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [entriesBoundedBy_one k i, hg k i])
    (by rw [map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, comap_zero2]; exact le_top)
    (by rw [map_blockSum_fromCols, sup_eq_left.2 le])
  have raise := degree_scaleCols_le d hS hV le hx
  have := sizeLogCost_mono (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem degree_reindex (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι' ℚ) :
    d.rationalVolume (perm_matrix e S) t = d.rationalVolume S (t.submatrix id e) := by
  rw [← d.rationalVolume_reindex e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev expTower (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := LocalModels.productSub fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem degree_tower_row_zero (hU : A.Generated (U 0)) (hr : r 0 ≠ 0) :
    d.rationalVolume (expTower U 0) (row r 0) = FiniteRankModel.size2 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : expTower U 0 = perm_matrix (Equiv.ofUnique Unit (Fin 1)) (U 0) := ext2 fun y => by
    rw [mem_sigmaTensor_iff, mem_reindex, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, degree_reindex d _ hU, e₂, d.rationalVolume_smul hU _ hr, d.rationalVolume_one hU, SubmoduleModel.Sub.map_one2, zero_add]

theorem degree_tower_row_succ_le (hU : ∀ i, A.Generated (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rationalVolume (expTower U (n + 1)) (row r (n + 1)) ≤ d.rationalVolume (expTower U n) (row r n) +
      FiniteRankModel.size2 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * sizeLogCost (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.Generated (expTower U n) := generated_sigma_tensor fun _ => hU _
  have e₁ : expTower U (n + 1) = perm_matrix (finSumUnitEquiv (n + 1)) (blockSum2 (expTower U n) (U (n + 1))) := ext2 fun y => by
    rw [mem_sigmaTensor_iff, mem_reindex, mem_prod2, mem_sigmaTensor_iff, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (finSumUnitEquiv (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, finSumUnitEquiv, g, mul_apply, hr]
  have hg : entriesBoundedBy g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ expTower U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_sigmaTensor_iff.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => act2 A.M.W g u j) = u := by ext; simp [arithmeticAction_apply, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => act2 A.M.W g u j) = 0 := by ext; simp [arithmeticAction_apply, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := degree_shear_scale_le d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← degree_reindex d _ (generated_direct_sum hT (hU _)), ← e₁] at this

theorem degree_tower_row_le (hU : ∀ i, A.Generated (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rationalVolume (expTower U n) (row r n) ≤ FiniteRankModel.size2 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, FiniteRankModel.size2 (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * sizeLogCost (2 * n + 1)) := by
  induction n with
  | zero => simp [degree_tower_row_zero d (hU 0) hr₀]
  | succ n ih =>
    have step := degree_tower_row_succ_le d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (sizeLogCost_mono (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem sum_rank_steps_eq {z : A.M.F} {R : ℕ} (hz : LocalModels.IsIntegerStep z R) :
    ∑ i ∈ Finset.range (2 * R), FiniteRankModel.size2 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.mean2 := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have hFilt := Filtration2.inner_eq_integral_of_step_bounds R.cast_nonneg hz.2.1 high (Filtration2.const 1)
  have hAdjacent := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => pairing2 (Filtration2.indicator2 (z.step a)) (Filtration2.const 1))
    fun k _ => Filtration2.intervalIntegrable_inner_indicator _ _ _ _
  have hIntegralEq : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), pairing2 (Filtration2.indicator2 (z.step a))
      (Filtration2.const 1) =
      FiniteRankModel.size2 (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => FiniteRankModel.size2 (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [inner_comm _ (Filtration2.const 1), Filtration2.inner_const_left, Filtration2.degree_indicator, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, FiniteRankModel.val_eq_dim]
  have mass : mass2 (A.M.Sub Unit) = 1 := A.mass
  simp only [hIntegralEq] at hAdjacent
  rw [inner_comm, Filtration2.inner_const_left, Filtration2.firstMoment_const, mass] at hFilt
  rw [hAdjacent, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem tower_error_le (R : ℕ) : (2 * R : ℕ) * (4 * sizeLogCost (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : sizeLogCost (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [sizeLogCost, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem degree_tower_le {z : A.M.F} {R : ℕ} (hfin : A.isFiniteBasic z) (hz : LocalModels.IsIntegerStep z R) (hx : 1 ≤ |x|) :
    d.rationalVolume (stepTensor z R) (laurentEvaluation x R) ≤ z.mean2 * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := degree_tower_row_le d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : FiniteRankModel.size2 (⊤ : A.M.Sub Unit) = 1 := A.mass
  have hR2 := tower_error_le R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, sum_rank_steps_eq hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.rationalVolume (stepTensor z R) (laurentEvaluation x R) ≤ _ at this
  linarith

theorem map_tower_eq_top {z : A.M.F} {R : ℕ} (hz : LocalModels.IsIntegerStep z R) (hx : x ≠ 0) :
    ((stepTensor z R).map (laurentEvaluation x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), mem_sigmaTensor_iff.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact mem_top2 _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [arithmeticAction_apply, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [laurentEvaluation, smul_smul, hx]

end DegreeEstimates2
end AuxiliaryTheory
