/- Reading edition
Expresses theta constants via theta functions with rational characteristics, shows they
are uniformly bounded on reduced regions, and proves frame products of theta constants
decay exponentially in the imaginary part.
-/

module
public import P.AbelianHeights.G.GaussianThetaSumBounds
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem thetaConstant_eq_thetaCharacteristic (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    thetaConstant M τ c = weightedShiftedThetaSum 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  rw [thetaConstant, theta_eq_weightedTheta_zero, weightedThetaSeries2]
  congr 1
  funext j
  simp

private theorem quarter_le_abs_add_div {M' x : ℕ} (hM' : 0 < M') (hx : x % (2 * M') = M') (n : ℤ) :
    1 / 4 ≤ |(n : ℝ) + (x : ℝ) / ((4 * M' : ℕ) : ℝ)| := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 * M' * q + M' :=
    ⟨x / (2 * M'), by have := Nat.div_add_mod x (2 * M'); omega⟩
  have hM : (0 : ℝ) < M' := by exact_mod_cast hM'
  have key : (n : ℝ) + ((2 * M' * q + M' : ℕ) : ℝ) / ((4 * M' : ℕ) : ℝ) =
      ((4 * n + 2 * q + 1 : ℤ) : ℝ) / 4 := by
    push_cast
    field_simp
    ring
  have h1 : (1 : ℤ) ≤ |4 * n + 2 * (q : ℤ) + 1| := Int.one_le_abs (by omega)
  have h2 : (1 : ℝ) ≤ |((4 * n + 2 * q + 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  rw [key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem thetaConstant_norm_bounded (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), IsReducedSiegel c τ → ‖thetaConstant M τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := weightedThetaSum_bounded (0 : Multiset (Fin g)) hc
  refine ⟨max C 0, fun M τ hτ => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun x => ?_⟩
  rw [thetaConstant_eq_thetaCharacteristic]
  exact (hC τ hτ _ _).trans (le_max_left _ _)

theorem thetaProduct_exponential_decay (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
      ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsThetaResidueSelector σ →
        ‖selectedThetaConstantProduct M τ σ‖ ≤ C * Real.exp (-c' * imaginaryTrace2 τ) := by
  obtain ⟨C₀, hC₀⟩ := thetaConstant_norm_bounded g hc
  obtain ⟨C₁, c', hc', hC₁⟩ := thetaSum_exp_decay g hc
  set K := max C₀ 1
  refine ⟨C₁ * K ^ Fintype.card (ThetaCharacteristic g 2), c', hc', fun M hM hMCondition τ hτ σ hσ => ?_⟩
  obtain ⟨M', rfl⟩ := hMCondition
  have hM' : 0 < M' := by omega
  set s₀ : ThetaCharacteristic g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖thetaConstant (4 * M') τ (σ s₀)‖ ≤ C₁ * Real.exp (-c' * imaginaryTrace2 τ) := by
    rw [thetaConstant_eq_thetaCharacteristic]
    refine hC₁ τ hτ _ _ fun j n => ?_
    have h := (hσ s₀ j).1
    rw [show ((s₀.1 j : Fin 2) : ℕ) = 1 from rfl, show 4 * M' / 2 = 2 * M' by omega,
      show 4 * M' / 4 = M' by omega, one_mul] at h
    exact quarter_le_abs_add_div hM' h n
  have h₁ : ∀ s, ‖thetaConstant (4 * M') τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (thetaConstant (4 * M') τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have hErasedProdLe : ∏ s ∈ Finset.univ.erase s₀, ‖thetaConstant (4 * M') τ (σ s)‖ ≤
      K ^ Fintype.card (ThetaCharacteristic g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (ThetaCharacteristic g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [selectedThetaConstantProduct, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ C₁ * Real.exp (-c' * imaginaryTrace2 τ) * K ^ Fintype.card (ThetaCharacteristic g 2) :=
        mul_le_mul h₀ hErasedProdLe (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

end ArithmeticCore.AbelianHeights2
