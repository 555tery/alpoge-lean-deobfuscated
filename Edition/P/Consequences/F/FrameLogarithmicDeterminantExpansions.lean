/- Reading edition
Uses dual coefficients and shifted chart coordinates to express one and individual
logarithmic derivatives as weighted sums of logarithmic Jacobian determinants.
-/

module
public import P.Consequences.G.GenericFramesAndHeightReductions
public import P.Consequences.L.LogDerivativeDeterminantExpansion

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalDerivativeReduction
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K]

theorem rat_scalar_tower_of_char_zero [CharZero k] : IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq fun q => by simp

theorem exists_dual_derivations {n g : ℕ} (e : Fin n → Fin g → k) (he : LinearIndependent k e) :
    ∃ lam : Fin n → Fin g → k, ∀ j m, ∑ a, lam j a * e m a = if j = m then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc))
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun j a => G (Pi.single a 1) j, fun j m => ?_⟩
  have hem : e m = ∑ a, e m a • (Pi.single a 1 : Fin g → k) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : G (e m) = Pi.single m 1 := by
    have : f (Pi.single m 1) = e m := by simp [f, Fintype.linearCombination_apply_single]
    rw [← this, ← LinearMap.comp_apply, hG, LinearMap.id_apply]
  have h2 := congrFun h1 j
  rw [hem, map_sum] at h2
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

def shiftedChartRatio (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  bif β l then 1 + ξ l / ξ b else ξ l / ξ b

def chartLogFormCoeff {n : ℕ} (ω : importedLogForms ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) : K :=
  ∑ a, algebraMap k K (lam j a) * aeval (fun i => ξ i / ξ b) (ω.c a b l) *
    if l ∈ ω.Λ b then 1 else shiftedChartRatio ξ b β l

def augmentedChartCoords (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K) : Fin (r + 2) → K :=
  Fin.cons u₀ (shiftedChartRatio ξ b β)

def augmentedChartCoeff {n : ℕ} (ω : importedLogForms ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) : Fin (n + 1) → Fin (r + 2) → K :=
  Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (chartLogFormCoeff ω lam ξ b β j)

variable {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem weighted_forms_eq_sum_log_derivs {n : ℕ} (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false)
    (D : Derivation k K K) (j : Fin n) :
    ∑ a, algebraMap k K (lam j a) * ω.value2 a o ξ D =
      ∑ l, chartLogFormCoeff ω lam ξ b β j l * (D (shiftedChartRatio ξ b β l) / shiftedChartRatio ξ b β l) := by
  have key : ∀ l, (if l ∈ ω.Λ b then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
      (if l ∈ ω.Λ b then 1 else shiftedChartRatio ξ b β l) * (D (shiftedChartRatio ξ b β l) / shiftedChartRatio ξ b β l) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · simp [hl, shiftedChartRatio, hβ l hl]
    · rw [if_neg hl, if_neg hl]
      have hD : D (shiftedChartRatio ξ b β l) = D (ξ l / ξ b) := by
        unfold shiftedChartRatio
        cases β l <;> simp
      by_cases h0 : shiftedChartRatio ξ b β l = 0
      · rw [← hD, h0]
        simp
      · rw [mul_comm, div_mul_cancel₀ _ h0, hD]
  simp_rw [importedLogForms.value_eq_sum_chart_derivatives hρ Φ.inChart hb, key, Finset.mul_sum, chartLogFormCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem zero_row_eq_log_deriv {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K)
    (D : K → K) :
    ∑ l, augmentedChartCoeff ω lam ξ b β 0 l * (D (augmentedChartCoords ξ b β u₀ l) / augmentedChartCoords ξ b β u₀ l) = D u₀ / u₀ := by
  simp [Fin.sum_univ_succ, augmentedChartCoeff, augmentedChartCoords]

theorem succ_row_eq_weighted_forms {n : ℕ} (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K)
    (D : Derivation k K K) (j : Fin n) :
    ∑ l, augmentedChartCoeff ω lam ξ b β j.succ l * (D (augmentedChartCoords ξ b β u₀ l) / augmentedChartCoords ξ b β u₀ l) =
      ∑ a, algebraMap k K (lam j a) * ω.value2 a o ξ D := by
  rw [weighted_forms_eq_sum_log_derivs hρ Φ lam hb β hβ D j, Fin.sum_univ_succ]
  simp [augmentedChartCoeff, augmentedChartCoords]

theorem succ_row_frame_deriv_eq_delta (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hLamLowerBound : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) (j t : Fin Φ.n) :
    ∑ l, augmentedChartCoeff ω lam ξ b β j.succ l * (Φ.D t (augmentedChartCoords ξ b β u₀ l) / augmentedChartCoords ξ b β u₀ l) =
      if j = t then 1 else 0 := by
  rw [succ_row_eq_weighted_forms hρ Φ lam hb β hβ u₀ (Φ.D t) j]
  simp_rw [Φ.coeffEq t, ← map_mul, ← map_sum, hLamLowerBound j t]
  split_ifs <;> simp

theorem one_eq_sum_log_jacobians [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hLamLowerBound : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) :
    (1 : K) = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmentedChartCoeff ω lam ξ b β m.succ (τ m)) *
      (Matrix.of fun m t => Φ.D t (augmentedChartCoords ξ b β u₀ (τ m)) / augmentedChartCoords ξ b β u₀ (τ m)).det := by
  classical
  haveI := rat_scalar_tower_of_char_zero (k := k) (K := K)
  let shiftDerivation : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have hDerivative : ∀ t x, shiftDerivation t x = Φ.D t x := fun _ _ => rfl
  have h := SimultaneousNonintegrality.det_log_derivative_expansion shiftDerivation
    (fun s D => ∑ l, augmentedChartCoeff ω lam ξ b β s l * (D (augmentedChartCoords ξ b β u₀ l) / augmentedChartCoords ξ b β u₀ l)) 1
    (augmentedChartCoeff ω lam ξ b β) (augmentedChartCoords ξ b β u₀) (fun _ _ => by rw [one_mul]) Fin.succ
  simp only [one_pow, one_mul, hDerivative] at h
  rw [← h]
  have hMapEq2 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, augmentedChartCoeff ω lam ξ b β m.succ l *
      (Φ.D t (augmentedChartCoords ξ b β u₀ l) / augmentedChartCoords ξ b β u₀ l)) = 1 := by
    ext m t
    rw [Matrix.of_apply, succ_row_frame_deriv_eq_delta hρ Φ lam hLamLowerBound hb β hβ u₀ m t, Matrix.one_apply]
  rw [hMapEq2, Matrix.det_one]

theorem log_derivative_eq_sum_mul_log_jacobian [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hLamLowerBound : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u : K) (i : Fin Φ.n) :
    Φ.D i u / u = ∑ τ : Fin Φ.n → Fin (r + 2),
      (∏ m, augmentedChartCoeff ω lam ξ b β (if m = i then 0 else m.succ) (τ m)) *
      (Matrix.of fun m t => Φ.D t (augmentedChartCoords ξ b β u (τ m)) / augmentedChartCoords ξ b β u (τ m)).det := by
  classical
  haveI := rat_scalar_tower_of_char_zero (k := k) (K := K)
  let shiftDerivation : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have hDerivative : ∀ t x, shiftDerivation t x = Φ.D t x := fun _ _ => rfl
  have h := SimultaneousNonintegrality.det_log_derivative_expansion shiftDerivation
    (fun s D => ∑ l, augmentedChartCoeff ω lam ξ b β s l * (D (augmentedChartCoords ξ b β u l) / augmentedChartCoords ξ b β u l)) 1
    (augmentedChartCoeff ω lam ξ b β) (augmentedChartCoords ξ b β u) (fun _ _ => by rw [one_mul])
    (fun m => if m = i then 0 else m.succ)
  simp only [one_pow, one_mul, hDerivative] at h
  rw [← h]
  have hMapEq2 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, augmentedChartCoeff ω lam ξ b β (if m = i then 0 else m.succ) l *
      (Φ.D t (augmentedChartCoords ξ b β u l) / augmentedChartCoords ξ b β u l)) =
      (1 : Matrix (Fin Φ.n) (Fin Φ.n) K).updateRow i (fun t => Φ.D t u / u) := by
    ext m t
    by_cases hm : m = i
    · subst hm
      rw [Matrix.of_apply, if_pos rfl, zero_row_eq_log_deriv, Matrix.updateRow_self]
    · rw [Matrix.of_apply, if_neg hm, succ_row_frame_deriv_eq_delta hρ Φ lam hLamLowerBound hb β hβ u m t,
        Matrix.updateRow_ne hm, Matrix.one_apply]
  rw [hMapEq2, ← Matrix.transpose_one, Matrix.updateRow_transpose, Matrix.det_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_one]
  rfl

end ArithmeticResults.LogCotangent2.LocalDerivativeReduction
