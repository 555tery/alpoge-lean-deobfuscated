/- Reading edition
Uses a halving argument and monotonicity in J to show controlled lattice pairs give
integral spanning bases with J ≲ B plus size, and conditionally linear in size alone.
-/

module
public import P.Arithmetic.I.IntegralSpanningBasisExistence

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain StatementData Module

theorem exists_le_of_halving_step {P : ℝ → Prop} {B : ℝ} (hB : 0 < B) (h₀ : ∃ J, P J)
    (h : ∀ J, P J → B ≤ J → P (J / 2)) : ∃ J ≤ B, P J := by
  obtain ⟨J₀, hJ₀⟩ := h₀
  have key : ∀ k : ℕ, (∃ J ≤ B, P J) ∨ P (J₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hJ₀)
    | succ k ih =>
      rcases ih with hex | hk
      · exact Or.inl hex
      rcases le_or_gt (J₀ / 2 ^ k) B with hle | hlt
      · exact Or.inl ⟨_, hle, hk⟩
      · right
        have := h _ hk hlt.le
        rwa [div_div, ← pow_succ] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (J₀ / B)
  rcases key k with hex | hP
  · exact hex
  refine ⟨_, ?_, hP⟩
  have hTwoK : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hB] at hk
  nlinarith

theorem Datum3.IsIntegralSpanningBasis.mono {g d : ℕ} {X : Datum3 g d} {J J' : ℝ} {e : Fin (gridDimension g d) → X.K}
    (h : X.IsIntegralSpanningBasis J e) (hIndexJ : J ≤ J') : X.IsIntegralSpanningBasis J' e :=
  ⟨⟨h.span_eq, h.sizeBound7.mono hIndexJ⟩, h.unitSublatticeEq⟩

theorem exists_basis_of_controlled_lattice (g d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : Datum3 g d) (B : ℝ), 0 ≤ B →
    X.hasControlledLatticePair B → ∃ e, X.IsIntegralSpanningBasis (C * (B + X.size)) e := by
  obtain ⟨uniformThetaSelfBound, hCMul, hgen⟩ := exists_small_height_lattice_generators d
  obtain ⟨MinimalLieDomainGaloisTransport, hCAux3, hcomp⟩ := uniform_product_height_linear_comb (8 * g - 8) (7 * (g - 1))
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨MinimalLieDomainGaloisTransport * (2 * m + 8 + uniformThetaSelfBound + 1) + 1, by positivity, ?_⟩
  intro X B hB ⟨Λ, Λ', N, N', n', f, lam, f', alpha2, hf, hf', hloc, hΛ, hN, hmul, hLamBound, hLamEq⟩
  have hEvalEq4 := product_height_of_integral_basis_pairs hB hf hf' hΛ hN hmul hLamBound hLamEq
  obtain ⟨N₀, hN₀, hSpanEq16, hidx⟩ := hf.index
  obtain ⟨P, hP, hSpan, hMemSpan3⟩ :=
    hgen X.F X.K X.finrank_eq _ f Λ N₀ hf.linearIndependent hf.mem hN₀ hidx
  have hsize : 1 ≤ X.size := one_le_conductor_size _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := one_add_log_discr_le_conductor_size _
  have hlog : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact hSpanEq16
  set B₁ := (2 * m + 8) * B + uniformThetaSelfBound * (B + X.size)
  have hBLe8 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have hHeightBound31 : ∀ i a, ht (P i a) ≤ B₁ := fun i a =>
    (hP i a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) hCMul])
  have he := hcomp X.F X.K (Fin ((d + 1) * (7 * (g - 1)))) f P B₁ (by positivity)
    (hEvalEq4.mono hBLe8) hHeightBound31
  refine ⟨fun i => ∑ a, P i a • f a, ⟨⟨hMemSpan3.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ (2 * m + 8 + uniformThetaSelfBound + 1) * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 8) (by linarith : (0 : ℝ) ≤ X.size)]
    calc MinimalLieDomainGaloisTransport * (B₁ + 1) ≤ MinimalLieDomainGaloisTransport * ((2 * m + 8 +
        uniformThetaSelfBound + 1) * (B + X.size)) := mul_le_mul_of_nonneg_left h1 hCAux3
      _ ≤ _ := by nlinarith
  · obtain ⟨hle, hLocalMax⟩ := hloc l hl
    exact local_integral_span_eq_of_clearing hSpan hle (fun c hc h hh => (X.place l hl).smul_mem_unitSublattice hc hh) hLocalMax

theorem UniformSmallSizeEstimate.exists_basis_of_controlled_size (h : UniformSmallSizeEstimate) {g d : ℕ} (hg :
    2 ≤ g) : ∃ (c : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : Datum3 g d, X.hasNoSmallResidueChars c → (∃ J e, X.IsIntegralSpanningBasis J e) →
        ∃ e, X.IsIntegralSpanningBasis (C * X.size) e := by
  obtain ⟨C₀, hC₀, hMeasurable⟩ := exists_basis_of_controlled_lattice g d
  obtain ⟨c, ρ, hρ, hc⟩ := h g d hg (1 / (4 * C₀)) (by positivity)
  refine ⟨c, max (1 / ρ) (4 * C₀), by positivity, fun X hX ⟨J, e, he⟩ => ?_⟩
  have hsize : 1 ≤ X.size := one_le_conductor_size _
  obtain ⟨J', hJ', e', hOneLeE4⟩ := exists_le_of_halving_step (P := fun J => ∃ e, X.IsIntegralSpanningBasis J e)
    (B := max (1 / ρ) (4 * C₀) * X.size) (by positivity) ⟨J, e, he⟩ fun J ⟨e, he⟩ hIndexJ => by
      have h1 : 1 / ρ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hIndexJ
      have h2 : 4 * C₀ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hIndexJ
      have hJNonneg : 0 ≤ J := le_trans (by positivity) h2
      have hsBound : X.size ≤ ρ * J := by
        rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hρ] at h1
        linarith
      obtain ⟨e', hOneLeE4⟩ := hMeasurable X _ (by positivity) (hc X hX J e he hsBound)
      refine ⟨e', hOneLeE4.mono ?_⟩
      have : C₀ * (1 / (4 * C₀) * J) = J / 4 := by field_simp
      nlinarith
  exact ⟨e', hOneLeE4.mono hJ'⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
