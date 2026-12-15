/- Reading edition
Derives uniform coordinate bounds from estimates for every admissible leading choice,
treating systems with an empty coordinate type separately.
-/

module
public import P.Arithmetic.U.UniformBoundsFromCompatibleLeads

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
open HeightFunctions StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.MatrixHeightBoundExists

private theorem uniform_bounds_of_isEmpty (S : System) (hσ : IsEmpty S.σ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (e : ℕ) {C : ℝ}
    (hC : 0 ≤ C) : UniformCoordinateBounds S d ε e C := by
  intro F _ _ _ x v _
  refine Or.inr ?_
  have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
    ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
  rw [logHeight_eq_zero_of_subsingleton]
  simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _))
    (add_nonneg (log_abs_discr_nonneg36 F) hC)

open BlockScaling in
theorem uniform_bounds_of_lead_bounds : UniformBoundsOfCompatibleLeads2 := by
  intro S d ε e C hε he hC hN
  by_cases hσ : IsEmpty S.σ
  · exact uniform_bounds_of_isEmpty S hσ d hε e hC
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.IsCompatibleLead lead := fun s => hlead _ ⟨s, rfl⟩
  have hB := hN lead hL
  intro F _ _ hd x v hx
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, small_X3 _ he s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with hcEq8
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have hPderivScale : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (blockPowerProduct c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aeval_pderiv_block_scale (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hScaledSol : S.satisfiesStageHypotheses (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [aeval_block_smul_of_weighted_homogeneous (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => blockPowerProduct c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hPderivScale]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => block_power_product_ne_zero hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have hTermScale : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * blockPowerProduct c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [hPderivScale]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => hTermScale l, ← Finset.mul_sum, h4, mul_zero]
  have hLeadScaled : S.isNormalized lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, hcEq8]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ hScaledSol hLeadScaled with hE | hle
  ·
    obtain ⟨H, hHNonneg, hHs, hEstimate11⟩ := hE
    refine Or.inl ⟨H, hHNonneg, hHs, ?_⟩
    obtain ⟨hHsLeft, hHsRight⟩ := hHs.1
    have hs := aeval_block_smul_of_weighted_homogeneous (β := S.β ∘ Sum.inl) hHsRight c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = blockPowerProduct c hHsLeft * aeval (x ∘ Sum.inl) H := hs
    rw [hEstimate11] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (block_power_product_ne_zero hc _)
  · right
    have hP : S.restrictedTuple (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.restrictedTuple v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.restrictedTuple]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, blockLogHeight S.β (fun l => c (S.β l) * x l) b = blockLogHeight S.β x b := fun b => by
      simp only [blockLogHeight]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
