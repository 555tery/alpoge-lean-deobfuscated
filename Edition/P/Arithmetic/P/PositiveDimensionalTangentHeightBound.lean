/- Reading edition
Combines homogeneous spanning and determinant selection with local estimates to derive a
family of weighted tangent minor height inequalities over number fields.
-/

import P.Arithmetic.T.TangentMinorHeightBoundStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module Height AmpleCotangent2.TangentHeightLowerBound

private theorem multiindex_card_pos {q : ℕ} (hq : 0 < q) (N : ℕ) : 0 < Fintype.card (HomogeneousExponent2 q N) := by
  refine Fintype.card_pos_iff.mpr ⟨⟨fun i => if i = ⟨0, hq⟩ then Fin.last N else 0, ?_⟩⟩
  simp [apply_ite (fun x : Fin (N + 1) => (x : ℕ))]

private theorem mixed_product_is_homogeneous {K α π : Type} [Field K] {q m a N₀ : ℕ}
    {ω : α → MvPolynomial (Fin q) K} {l : π → MvPolynomial (Fin q) K} (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (formProduct ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

private theorem log_auxiliary_factor_eq {n q m a N₀ R : ℕ} (hq : 0 < q) :
    Real.log ((((2 * n + 1) ^ (2 * n) * q ^ m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) =
      (q * a * R : ℕ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) + (q * N₀ * R : ℕ) * Real.log (2 * q) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h₁ : ((2 * n + 1 : ℝ) ^ (2 * n) * (q : ℝ) ^ m) ≠ 0 := by positivity
  have h₂ : (2 * q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂), Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem normalize_tangent_height_inequality {q a k N₀ m R h rowJet cH d C₁ C₂ : ℝ} (hD : 0 < N₀ + a * m) (hR : 0 < R)
    (hyp : (q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h ≤
      q * a * R * cH + (N₀ + a * m) * R * rowJet + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂)) :
    ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h ≤
      rowJet + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂) := by
  have hDAux8 : 0 < (N₀ + a * m) * R := mul_pos hD hR
  have e : ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h -
      (rowJet + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂)) =
      ((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * rowJet + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R) := by
    field_simp
    ring
  have : (((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * rowJet + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hDAux8.le
  linarith

theorem tangent_height_bound_of_local_bounds : TangentHeightBoundFromLocalEstimates2 := by
  intro hAssume hHomog hHomExt hCardIter hProductBound27 hTorsionProd hLocal8 hSumAux F ι τ _ _ _ n Λ ρ s z q y hq hcard hm hW hΛ hCommonCondition
    hWittDegree hIndependence
  have hz : z ≠ 0 := by simpa using hIndependence.ne_zero 0
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hz
  obtain ⟨N₀, hN₀⟩ := hAssume F q s.m (Fin s.N) (tangentFormPolynomial s z y b₀) (hHomog F τ Λ s z q y b₀)
    (hHomExt F ι τ Λ ρ s z q y b₀ hCommonCondition hWittDegree hIndependence hb₀)
  refine ⟨N₀, fun a ha => ?_⟩
  obtain ⟨hl, hIterSpec3⟩ := hCardIter F τ q z y
  have hSpan := hProductBound27 F q (Fin s.N) (τ × τ) (tangentFormPolynomial s z y b₀) (tangentWedgeForm z y) s.m N₀ s.pos
    (hHomog F τ Λ s z q y b₀) hl (hIterSpec3 hIndependence) hN₀ a
  obtain ⟨selectionMatrix, hRep⟩ := hTorsionProd F q (N₀ + a * s.m) ((Fin a → Fin s.N) × (Fin N₀ → τ × τ))
    (fun AB => formProduct (tangentFormPolynomial s z y b₀) (tangentWedgeForm z y) AB.1 AB.2)
    (fun AB => mixed_product_is_homogeneous (hHomog F τ Λ s z q y b₀) hl AB.1 AB.2) hSpan
  have hloc := fun v => hLocal8 F ι τ v n Λ ρ s z q y b₀ a N₀ selectionMatrix hq hcard hm hW hΛ hCommonCondition hWittDegree hIndependence hb₀
  set R := Fintype.card (HomogeneousExponent2 q (N₀ + a * s.m))
  have hL : (1 : ℝ) ≤ ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := hSumAux F _ q (q * a * R * s.k + (N₀ + a * s.m) * R * (q + 1)) (q * a * R * (s.W + s.k)) (q * a * R)
    ((N₀ + a * s.m) * R) (2 * q * N₀ * R) τ (Σ i, (s.σ i).support)
    ((Fin (q + 1) → τ) × (Fin (q + 1) → τ)) τ _ (z b₀) z (fun p => (s.σ p.1).coeff p.2)
    (fun p => weightedMinor Λ z (Fin.cons z y) p.1 p.2) z hL hRep hb₀ hz (fun v _ => (hloc v).1)
    (fun v hWitness => (hloc v).2 (AdmissibleAbsValues.isNonarchimedean v hWitness))
  rw [log_auxiliary_factor_eq hq] at key
  change _ ≤ _ * coeffHeight2 s.σ + _ * weightedTangentMinorHeight Λ z y + _ + _ at key
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (multiindex_card_pos hq _)
  have hD : (0 : ℝ) < N₀ + a * s.m := by
    have : (0 : ℝ) < a * s.m := mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr s.pos)
    positivity
  push_cast at key
  exact normalize_tangent_height_inequality hD hR (by linarith)

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
