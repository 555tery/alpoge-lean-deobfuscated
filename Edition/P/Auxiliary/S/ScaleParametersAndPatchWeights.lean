/- Reading edition
Bounds lower and upper scale parameters and the logarithmic variance for small η. Defines
patch weights scaling each entry by its lower scale, proves linearity and sum identities,
and shows the resulting tensor satisfies the admissibility structure.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
open MetricCone PrimeCoordinates

section Windows
variable {η x : ℝ}

theorem lo_pos (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem lo_le_upper (hη : 0 < η) (hx : 0 < x) : lo η x ≤ upperWindow η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem log_nonneg2 (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : 0 ≤ dyadicScale η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_variance_le (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : Real.exp (dyadicScale η) ≤ 1 + η := by
  rw [dyadicScale, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem variance_le_one (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : dyadicScale η ≤ 1 := by
  linarith [Real.add_one_le_exp (dyadicScale η), exp_variance_le hη eta_le_one_div_fifty]

theorem upper_sub_lo_le (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (hx : 0 < x) :
    upperWindow η x - lo η x ≤ (1 + η) * lo η x * dyadicScale η := by
  have hl := lo_pos eta_le_one_div_fifty hx
  have hw := log_nonneg2 hη eta_le_one_div_fifty
  have ratio : upperWindow η x = lo η x * Real.exp (dyadicScale η) := by
    rw [dyadicScale, Real.exp_log (div_pos (by linarith) (by linarith)), lo, upperWindow, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (dyadicScale η) - 1 ≤ Real.exp (dyadicScale η) * dyadicScale η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-dyadicScale η)) (Real.exp_pos (dyadicScale η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_variance_le hη eta_le_one_div_fifty) hw
  rw [ratio]
  nlinarith
end Windows

theorem dist_truncate_sq_le_moment {L : Type*} [CompleteValuedLattice L] (x : Filtration2 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.extendedGroupLaw) :
    (A * dist x (x.truncate2 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.extendedGroupLaw := by
  rw [mul_pow, Filtration2.dist_truncate_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def patchState (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem patch_weights_add (a b : σ × Fin n → ℝ≥0) : patchState η Λ (a + b) = patchState η Λ a + patchState η Λ b :=
  funext fun _ => add_mul _ _ _

theorem patch_weights_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : patchState η Λ (t • a) = t • patchState η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem tail_sum_patch_weights (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    level2 (fun j => patchState η Λ a (α, l, j)) m = level2 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [level2, patchState, Finset.sum_mul, ite_mul, zero_mul]

theorem coe_to_nnreal_lo (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (lo_pos hη (hl l l.2)).le

theorem sum_patch_weights_le {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, patchState η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((lo_le_upper hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [patchState, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem triple_form_patch_eq_matrix [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (patchState η Λ a (α, l, j) * patchState η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η =
    ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ n (∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) x y * b y := by
  simp only [Fintype.sum_prod_type, blockMinGram, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [patchState, NNReal.coe_mul, coe_to_nnreal_lo hη hl]
  ring

theorem patch_weighted_sum_eq_mass (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (patchState η Λ a ((), l, j) : ℝ) * (j + 1) * dyadicScale η =
      mass2 n (∑ x ∈ Λ, lo η x * dyadicScale η) fun j => a ((), j) := by
  rw [Finset.sum_comm, mass2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [patchState, NNReal.coe_mul, coe_to_nnreal_lo hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p}

theorem tensor_eq_comb_patch [Fintype σ] (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (E : σ → SampleDomain →
    ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    schemeTensor 𝒥 E a = 𝒥.comb E (patchState η Λ a) := rfl

theorem scheme_tensor_admissible (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧
    η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ l) :
    PrimePowerCombinationLaws (schemeTensor 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) (∑ x ∈ Λ, lo η x * dyadicScale η) l where
  add E a b hE := by rw [tensor_eq_comb_patch, patch_weights_add, 𝒥.weightedGeneratorSum_add E _ _ hE]; rfl
  smul E t a hE := by rw [tensor_eq_comb_patch, patch_weights_smul, 𝒥.weighted_sum_smul E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (triple_form_patch_eq_matrix hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  hEquivariant E a g hE := 𝒥.hEquivariant E _ g hE
  shearMatrix E a α γ β χ hNonzero hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.shearMatrix E (patchState η Λ a) α γ β χ 0 hNonzero hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← tail_sum_patch_weights, ← tail_sum_patch_weights] at this
    simpa [tensor_eq_comb_patch] using this
  independent_shift E Z f a hE hDataZ h := 𝒥.independent_shift E Z f _ l hE hDataZ fun x =>
    (sum_patch_weights_le hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE hRenamed := 𝒥.combination_bound E E' (patchState η Λ a) _ hE hRenamed (sum_patch_weights_le hη.1 hl a ())
  independentZeta E Z a hE hDataZ := by
    rw [component2, one_smul]
    exact (𝒥.independent_combination E Z _ hE hDataZ).trans (patch_weighted_sum_eq_mass hη.2 (fun x hx => (hl x hx).1) a)
  combination_mem E a hE := 𝒥.combination_mem E _ hE
  prod E Z a b y y' hE hDataZ hy hy' := 𝒥.prod E Z _ _ y y' hE hDataZ hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (patchState η Λ a) 2 hE
    refine (dist_truncate_sq_le_moment _ A int).trans (bound.trans_eq ?_)
    norm_num [tensor_eq_comb_patch, Nat.doubleFactorial]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
