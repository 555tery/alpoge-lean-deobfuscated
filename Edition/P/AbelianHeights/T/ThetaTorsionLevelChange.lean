/- Reading edition
Shows theta functions of level N evaluated at torsion points of level M equal exponential
factors times level-M theta constants, by completing squares and reducing shifted
characteristics modulo M.
-/

module
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def intModFin2 (M : ℕ) (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % (M : ℤ)).toNat, by
    have h0 : 0 ≤ x % (M : ℤ) := Int.emod_nonneg x (by exact_mod_cast hM.ne')
    have h1 : x % (M : ℤ) < M := Int.emod_lt_of_pos x (by exact_mod_cast hM)
    generalize x % (M : ℤ) = t at h0 h1
    omega⟩

private lemma intModFin_cast (M : ℕ) (hM : 0 < M) (x : ℤ) :
    (((intModFin2 M hM x : ℕ)) : ℂ) = ((x % (M : ℤ) : ℤ) : ℂ) := by
  have h0 : 0 ≤ x % (M : ℤ) := Int.emod_nonneg x (by exact_mod_cast hM.ne')
  change (((x % (M : ℤ)).toNat : ℕ) : ℂ) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]

private def thetaSeriesTerm2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma theta_series_eq_tsum (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) : thetaSeries M τ z c = ∑' n, thetaSeriesTerm2 M τ z c n := rfl

private lemma dot_product_mul_vec_comm_of_is_symm3 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

private lemma complete_square_shift {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P w : Fin g → ℂ) :
    (Real.pi : ℂ) * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (τ *ᵥ P + w)) =
      ((Real.pi : ℂ) * I * ((u + P) ⬝ᵥ τ *ᵥ (u + P)) + 2 * Real.pi * I * ((u + P) ⬝ᵥ w)) +
        (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w)) := by
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [dot_product_mul_vec_comm_of_is_symm3 hτ u P]
  ring

private lemma exp_shift_factor {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P w u' s l r : Fin g → ℂ) (hu : u + P = u') (hw : w = s + l)
    (hl : exp (2 * Real.pi * I * (u' ⬝ᵥ l)) = exp (2 * Real.pi * I * (r ⬝ᵥ l))) :
    exp ((Real.pi : ℂ) * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (τ *ᵥ P + w))) =
      exp ((Real.pi : ℂ) * I * (u' ⬝ᵥ τ *ᵥ u') + 2 * Real.pi * I * (u' ⬝ᵥ s)) *
        (exp (2 * Real.pi * I * (r ⬝ᵥ l)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w))) := by
  have hsplit : u' ⬝ᵥ w = u' ⬝ᵥ s + u' ⬝ᵥ l := by rw [hw, dotProduct_add]
  rw [complete_square_shift hτ, hu, ← hl, hsplit]
  simp only [← exp_add]
  congr 1
  ring

private lemma exp_int_dot_eq_one (m l : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (l j : ℂ))) = 1 := by
  have h : ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (l j : ℂ)) = ((∑ j, m j * l j : ℤ) : ℂ) := by
    simp [dotProduct]
  rw [h, show 2 * (Real.pi : ℂ) * I * ((∑ j, m j * l j : ℤ) : ℂ) =
    ((∑ j, m j * l j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact exp_int_mul_two_pi_mul_I _

private lemma char_rescale_identity {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (a : ℕ) (p k R : ℂ)
    (h : (M : ℂ) * k + R = (a : ℂ) * ((M / N : ℕ) : ℂ) + p) :
    (a : ℂ) / N + (M : ℂ)⁻¹ * p = k + R / M := by
  have hN : 0 < N := Nat.pos_of_dvd_of_pos hNM hM
  have hd : (M : ℂ) = N * ((M / N : ℕ) : ℂ) := by exact_mod_cast (Nat.mul_div_cancel' hNM).symm
  have hCastQuotNeZero : ((M / N : ℕ) : ℂ) ≠ 0 := by
    have : 0 < M / N := Nat.div_pos (Nat.le_of_dvd hM hNM) hN
    exact_mod_cast this.ne'
  have hR : R = (a : ℂ) * ((M / N : ℕ) : ℂ) + p - M * k := by linear_combination h
  have hCastNNeZero : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hR, hd]
  field_simp
  ring

private def liftedNumerator (N M : ℕ) (a : ℕ) (p : ℤ) : ℤ := (a : ℤ) * ((M / N : ℕ) : ℤ) + p

private lemma liftedNumerator_div_mod (N M : ℕ) (a : ℕ) (p : ℤ) :
    (M : ℂ) * ((liftedNumerator N M a p / (M : ℤ) : ℤ) : ℂ) +
        ((liftedNumerator N M a p % (M : ℤ) : ℤ) : ℂ) =
      (a : ℂ) * ((M / N : ℕ) : ℂ) + p := by
  have h' : ((((M : ℤ) * (liftedNumerator N M a p / (M : ℤ)) +
      liftedNumerator N M a p % (M : ℤ) : ℤ)) : ℂ) = ((liftedNumerator N M a p : ℤ) : ℂ) := by
    rw [Int.mul_ediv_add_emod]
  push_cast at h'
  rw [h', liftedNumerator, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

private lemma theta_torsion_rescale {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (p q : Fin g → ℤ) :
    ∃ (Φ : ThetaCharacteristic g N → ℂ) (c' : ThetaCharacteristic g N → ThetaCharacteristic g M),
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm → ∀ c,
        thetaSeries N τ (scaledPeriodVector τ M p q) c =
          exp (-((Real.pi : ℂ) * I * (((M : ℂ)⁻¹ • fun j => (p j : ℂ)) ⬝ᵥ
            τ *ᵥ ((M : ℂ)⁻¹ • fun j => (p j : ℂ))))) * (Φ c * thetaConstant M τ (c' c)) := by
  set P : Fin g → ℂ := (M : ℂ)⁻¹ • fun j => (p j : ℂ) with hP
  let A : ThetaCharacteristic g N → Fin g → ℤ := fun c j => liftedNumerator N M (c.1 j) (p j)
  let B : ThetaCharacteristic g N → Fin g → ℤ := fun c j => liftedNumerator N M (c.2 j) (q j)
  let w : ThetaCharacteristic g N → Fin g → ℂ := fun c j => (M : ℂ)⁻¹ * q j + ((c.2 j : ℕ) : ℂ) / N
  let c' : ThetaCharacteristic g N → ThetaCharacteristic g M := fun c =>
    (fun j => intModFin2 M hM (A c j), fun j => intModFin2 M hM (B c j))
  let r : ThetaCharacteristic g N → Fin g → ℂ := fun c j => (((c' c).1 j : ℕ) : ℂ) / M
  let l : ThetaCharacteristic g N → Fin g → ℂ := fun c j => ((B c j / (M : ℤ) : ℤ) : ℂ)
  refine ⟨fun c => exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) * exp (-(2 * Real.pi * I * (P ⬝ᵥ w c))),
    c', fun τ hτ c => ?_⟩
  have hz : (fun j => scaledPeriodVector τ M p q j + ((c.2 j : ℕ) : ℂ) / N) = τ *ᵥ P + w c := by
    funext j
    simp only [scaledPeriodVector, periodVector2, hP, mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, w]
    ring
  have hSummandEq : ∀ n : Fin g → ℤ, thetaSeriesTerm2 N τ (scaledPeriodVector τ M p q) c n =
      thetaSeriesTerm2 M τ 0 (c' c) (n + fun j => A c j / (M : ℤ)) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) := by
    intro n
    simp only [thetaSeriesTerm2]
    rw [hz]
    refine exp_shift_factor hτ _ P (w c) _ _ (l c) (r c) ?_ ?_ ?_
    · funext j
      have hs := char_rescale_identity hM hNM (c.1 j) _ _ _ (liftedNumerator_div_mod N M (c.1 j) (p j))
      simp only [Pi.add_apply, hP, Pi.smul_apply, smul_eq_mul, Int.cast_add, c', A]
      rw [intModFin_cast]
      linear_combination hs
    · funext j
      have hs := char_rescale_identity hM hNM (c.2 j) _ _ _ (liftedNumerator_div_mod N M (c.2 j) (q j))
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, w, l, c', B]
      rw [intModFin_cast]
      linear_combination hs
    · show exp (2 * Real.pi * I *
          (((fun j => (((n + fun j => A c j / (M : ℤ)) j : ℤ) : ℂ)) + r c) ⬝ᵥ
            fun j => ((B c j / (M : ℤ) : ℤ) : ℂ))) = _
      rw [add_dotProduct, mul_add, exp_add, exp_int_dot_eq_one, one_mul]
  calc thetaSeries N τ (scaledPeriodVector τ M p q) c
      = ∑' n, thetaSeriesTerm2 N τ (scaledPeriodVector τ M p q) c n := rfl
    _ = ∑' n, thetaSeriesTerm2 M τ 0 (c' c) (n + fun j => A c j / (M : ℤ)) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) :=
        tsum_congr hSummandEq
    _ = (∑' n, thetaSeriesTerm2 M τ 0 (c' c) (n + fun j => A c j / (M : ℤ))) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) :=
        tsum_mul_right
    _ = thetaConstant M τ (c' c) *
        (exp (2 * Real.pi * I * (r c ⬝ᵥ l c)) *
          exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ w c))) :=
        congrArg (· * _) ((Equiv.addRight fun j => A c j / (M : ℤ)).tsum_eq _)
    _ = _ := by
        rw [sub_eq_add_neg, exp_add]
        ring

public theorem theta_torsion_projective_invariance : ThetaTorsionProjectiveInvariance := by
  intro g N M τ τ' p q hM hNM hτ hτ' hExistsKappa
  obtain ⟨κ, hκ, hθ⟩ := hExistsKappa
  obtain ⟨Φ, c', h⟩ := theta_torsion_rescale (g := g) hM hNM p q
  set P : Fin g → ℂ := (M : ℂ)⁻¹ • fun j => (p j : ℂ)
  refine ⟨κ * exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ' *ᵥ P))) /
      exp (-((Real.pi : ℂ) * I * (P ⬝ᵥ τ *ᵥ P))),
    div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (exp_ne_zero _), ?_⟩
  funext c
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [h τ hτ c, h τ' hτ' c, hθ, Pi.smul_apply, smul_eq_mul]
  field_simp

end ArithmeticCore.AbelianHeights2
