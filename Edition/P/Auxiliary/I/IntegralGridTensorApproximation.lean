/- Reading edition
Establishes integrality and exponential coefficient bounds for transformed grid tensor
powers and constructs integral approximations with congruence and valuation bounds.
-/

module

public import P.Auxiliary.G.GridBoundaryTensorPowerConstruction
public import P.Auxiliary.O.OrderedTensorProbabilityBounds
import P.Auxiliary.S.SequentialGridContractionBound
import P.Auxiliary.G.GridPatternThresholdEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {Input2 Wo OtherInput OtherOutput : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Input2 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (OtherInput v)] [∀ v, Fintype (OtherOutput v)]

theorem HasSequentialBound.pairedTensor {S : (∀ v, Input2 v × Wo v) → ℚ} {T : (∀ v, OtherInput v × OtherOutput v) →
    ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : HasSequentialBound S ord h) (hT : HasSequentialBound T ord h') : HasSequentialBound (pairedTensor S T) ord (h + h') :=
  PrefixMass.sequential_bound_tensor hS hT

theorem HasSequentialBound.pairedTensorPow {T : (∀ v, Input2 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT :
    HasSequentialBound T ord h) (n : ℕ) :
    HasSequentialBound (pairedTensorPow n T) ord (n * h) :=
  PrefixMass.sequential_bound_tensor_pow hT n

theorem sequential_bound_of_fiber_mass {T : (∀ v, Input2 v × Wo v) → ℚ} {ord : V → ℕ} (hOrdInjective : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (Input2 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : HasSequentialBound T ord h :=
  PrefixMass.sequential_bound_of_fiber_mass hOrdInjective t ht hW hh

variable {T : (∀ v, Input2 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, Input2 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, Input2 v) × Fin R) → ℚ}

theorem grid_pow_transform_integral (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((gridFamily T m R).scale2 ν).weightedContraction u θ) := fun x => by
  rw [PrefixMass.weightedContraction_eq_grid]
  simpa using PrefixMass.gridContraction_int_multiple (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.scale2 ν w) x

theorem grid_pow_transform_abs_le {ord : V → ℕ} {h : ℝ} (hT : HasSequentialBound T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((gridFamily T m R).scale2 ν).weightedContraction u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [PrefixMass.weightedContraction_eq_grid_split]
  refine (PrefixMass.gridContraction_le_of_sequential (hT.pairedTensorPow ν) (by positivity) _ hθ (fun _ =>
      PrefixMass.sum_prod_replicated_coordinates) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem exists_grid_pow_integral_approx (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v,
    Input2 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (mkLabeled Y y) ≤ F.val (mkLabeled T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : GridBoundary V m, Fin ν → Input2 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((gridFamily T m R).scale2 ν).weightedContraction u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (mkLabeled a fun s => gridLabel y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (mkLabeled T y) + Flat.halfSupportIntegral y * Real.log 4 - κ * η) +
            (Flat.halfSupportIntegral fun s : GridBoundary V m => gridLabel y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have hTEqYAddE : T = Y + E := (add_sub_cancel Y T).symm
  have hEIntegral : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, Input2 v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨PrefixMass.patternTail Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), PrefixMass.integral_patternTail _ hθ hY hEIntegral _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (PrefixMass.abs_patternTail_le _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [PrefixMass.weightedContraction_eq_grid, show scale2 ν T = scale2 ν (Y + E) from congrArg _ hTEqYAddE]
    refine PrefixMass.gridContraction_sub_tail_int_multiple _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg2 y) (Real.log_nonneg one_le_two)
    refine (PrefixMass.val_patternTail_le _ F y (β := F.val (mkLabeled T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (PrefixMass.val_sub_le_of_val_le F.toTensorValuation y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [PrefixMass.flat_g_eq_halfSupportIntegral, PrefixMass.flat_g_eq_halfSupportIntegral, show (4 : ℝ) =
        2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end AuxiliaryTheory.PlanarValuation
