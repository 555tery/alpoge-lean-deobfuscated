/- Reading edition
Parametrizes symmetric matrices by upper-triangular coordinates, shows the Siegel region
is open, convex and nonempty there, and proves weighted shifted theta series are smooth
via termwise differentiation of exponential sums.
-/

module
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

def symmetricMatrixOfCoords (t : SymmetricIndex g → ℂ) : Matrix (Fin g) (Fin g) ℂ := ∑ p, t p • symmetricDirection p

theorem symmetricMatrixOfCoords_apply (t : SymmetricIndex g → ℂ) (i j : Fin g) :
    symmetricMatrixOfCoords t i j =
      (if h : i ≤ j then t ⟨(i, j), h⟩ else 0) + (if h : j ≤ i then t ⟨(j, i), h⟩ else 0) := by
  have key : ∀ i j : Fin g, (∑ p : SymmetricIndex g, t p * if p.1.1 = i ∧ p.1.2 = j then 1 else 0) =
      if h : i ≤ j then t ⟨(i, j), h⟩ else 0 := by
    intro i j
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨(i, j), h⟩]
      · simp
      · intro p hp
        split_ifs with hc
        · exact absurd (Subtype.ext (Prod.ext hc.1 hc.2)) hp
        · rw [mul_zero]
    · refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hc
      · exact (h (by rw [← hc.1, ← hc.2]; exact p.2)).elim
      · rw [mul_zero]
  have hSumIndicator : ∀ i j : Fin g, (∑ p : SymmetricIndex g, t p * if p.1.2 = i ∧ p.1.1 = j then 1 else 0) =
      if h : j ≤ i then t ⟨(j, i), h⟩ else 0 := by
    intro i j
    rw [← key j i]
    exact Finset.sum_congr rfl fun p _ => congrArg (t p * ·) (if_congr and_comm rfl rfl)
  rw [← key, ← hSumIndicator]
  simp only [symmetricMatrixOfCoords, Matrix.sum_apply, Matrix.smul_apply, symmetricDirection, Matrix.add_apply, Matrix.single,
    Matrix.of_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]

theorem symmetricMatrixOfCoords_isSymm (t : SymmetricIndex g → ℂ) : (symmetricMatrixOfCoords t).IsSymm :=
  IsSymm.ext fun i j => by rw [symmetricMatrixOfCoords_apply, symmetricMatrixOfCoords_apply, add_comm]

theorem exists_coords_of_isSymm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) : ∃ t, symmetricMatrixOfCoords t = τ := by
  refine ⟨fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.2 / 2 else τ p.1.1 p.1.2, ?_⟩
  ext i j
  rw [symmetricMatrixOfCoords_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le.2 h, h.ne]
  · simp only [le_refl, dite_true, ite_true]
    ring
  · simp [h.le, not_le.2 h, h.ne, hτ.apply i j]

theorem symmetricMatrixOfCoords_injective : Function.Injective (symmetricMatrixOfCoords (g := g)) := by
  intro t t' h
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' := congrArg (fun A : Matrix (Fin g) (Fin g) ℂ => A i j) h
  simp only [symmetricMatrixOfCoords_apply] at hij'
  have hle : i ≤ j := hij
  rcases hle.eq_or_lt with heq | hlt
  · subst heq
    simp only [le_refl, dite_true] at hij'
    linear_combination hij' / 2
  · simpa [hlt.le, not_le.2 hlt] using hij'

theorem quadForm_symmetricMatrixOfCoords (t : SymmetricIndex g → ℂ) (x : Fin g → ℂ) :
    x ⬝ᵥ symmetricMatrixOfCoords t *ᵥ x = ∑ p, t p * (2 * (x p.1.1 * x p.1.2)) := by
  simp only [symmetricMatrixOfCoords, Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    quadForm_pairMatrix, smul_eq_mul]

theorem imQuadForm_symmetricMatrixOfCoords (t : SymmetricIndex g → ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (symmetricMatrixOfCoords t).map Complex.im *ᵥ x = ∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) := by
  have h1 : x ⬝ᵥ (symmetricMatrixOfCoords t).map Complex.im *ᵥ x =
      ((fun j => (x j : ℂ)) ⬝ᵥ symmetricMatrixOfCoords t *ᵥ fun j => (x j : ℂ)).im := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  rw [h1, quadForm_symmetricMatrixOfCoords, Complex.im_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : (2 * ((x p.1.1 : ℂ) * x p.1.2)) = ((2 * (x p.1.1 * x p.1.2) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

theorem siegel_coords_iff_quadForm_pos (t : SymmetricIndex g → ℂ) :
    sourceSiegel (symmetricMatrixOfCoords t) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) := by
  refine ⟨fun h x hx => ?_, fun h => ⟨symmetricMatrixOfCoords_isSymm t, ?_⟩⟩
  · rw [← imQuadForm_symmetricMatrixOfCoords]
    simpa using h.2.dotProduct_mulVec_pos hx
  · refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_
    · simp only [map_apply, star_trivial]
      rw [(symmetricMatrixOfCoords_isSymm t).apply i j]
    · simpa [imQuadForm_symmetricMatrixOfCoords] using h x hx

private theorem sum_sq_pos_of_ne_zero {x : Fin g → ℝ} (hx : x ≠ 0) : 0 < ∑ j, x j ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj' : 0 < x j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
  exact hj'.trans_le (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))

theorem isOpen_siegel_coords : IsOpen {t : SymmetricIndex g → ℂ | sourceSiegel (symmetricMatrixOfCoords t)} := by
  rw [Metric.isOpen_iff]
  intro t₀ ht₀
  obtain ⟨δ, hδ, hY⟩ := (show sourceSiegel (symmetricMatrixOfCoords t₀) from ht₀).exists_coercive_bound
  set N : ℝ := (Fintype.card (SymmetricIndex g) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set ε := δ / (2 * (N + 1))
  have hε : 0 < ε := by positivity
  have hEpsSmall : 2 * N * ε < δ := by
    have : 2 * N * ε = δ * (N / (N + 1)) := by simp only [ε]; field_simp
    rw [this]
    have : N / (N + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  refine ⟨ε, hε, fun t ht => ?_⟩
  show sourceSiegel (symmetricMatrixOfCoords t)
  rw [siegel_coords_iff_quadForm_pos]
  intro x hx
  have hS := sum_sq_pos_of_ne_zero hx
  set S := ∑ j, x j ^ 2
  have h₀ : δ * S ≤ ∑ p, (t₀ p).im * (2 * (x p.1.1 * x p.1.2)) := by
    rw [← imQuadForm_symmetricMatrixOfCoords]
    exact hY x
  have hdist : ‖t - t₀‖ < ε := by simpa [dist_eq_norm] using ht
  have hdiff : |∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) - ∑ p, (t₀ p).im * (2 * (x p.1.1 * x p.1.2))| ≤
      N * (ε * (2 * S)) := by
    have hTermDiff : ∀ p : SymmetricIndex g,
        |(t p).im * (2 * (x p.1.1 * x p.1.2)) - (t₀ p).im * (2 * (x p.1.1 * x p.1.2))| ≤ ε * (2 * S) := by
      intro p
      have hImDiff : |(t p).im - (t₀ p).im| ≤ ε := by
        rw [← Complex.sub_im]
        exact ((abs_im_le_norm _).trans (norm_le_pi_norm (t - t₀) p)).trans hdist.le
      have hxx : |x p.1.1 * x p.1.2| ≤ S := by
        rw [abs_mul]
        exact abs_mul_abs_le_sum_sq x p.1.1 p.1.2
      rw [← sub_mul, abs_mul, abs_mul, abs_two]
      gcongr
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ p, |(t p).im * (2 * (x p.1.1 * x p.1.2)) - (t₀ p).im * (2 * (x p.1.1 * x p.1.2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : SymmetricIndex g, ε * (2 * S) := Finset.sum_le_sum fun p _ => hTermDiff p
      _ = N * (ε * (2 * S)) := by simp [N]
  have hlt : N * (ε * (2 * S)) < δ * S := by nlinarith
  have := neg_abs_le (∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) - ∑ p, (t₀ p).im * (2 * (x p.1.1 * x p.1.2)))
  nlinarith

theorem convex_siegel_coords : Convex ℝ {t : SymmetricIndex g → ℂ | sourceSiegel (symmetricMatrixOfCoords t)} := by
  intro t₁ h₁ t₂ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
  rw [siegel_coords_iff_quadForm_pos] at h₁ h₂ ⊢
  intro x hx
  have hsum : ∑ p, ((a • t₁ + b • t₂) p).im * (2 * (x p.1.1 * x p.1.2)) =
      a * ∑ p, (t₁ p).im * (2 * (x p.1.1 * x p.1.2)) + b * ∑ p, (t₂ p).im * (2 * (x p.1.1 * x p.1.2)) := by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul,
      Complex.im_ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum]
  have A := h₁ x hx
  have B := h₂ x hx
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' A) (mul_nonneg hb B.le)

theorem siegel_coords_nonempty : {t : SymmetricIndex g → ℂ | sourceSiegel (symmetricMatrixOfCoords t)}.Nonempty := by
  obtain ⟨t, ht⟩ := exists_coords_of_isSymm (isSymm_one.smul I : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).IsSymm)
  refine ⟨t, ?_⟩
  show sourceSiegel (symmetricMatrixOfCoords t)
  rw [ht]
  refine ⟨isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  rw [h1]
  exact PosDef.one

section Estimates27

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem le_inv_mul_exp {r x : ℝ} (hr : 0 < r) : x ≤ r⁻¹ * Real.exp (r * x) := by
  rw [inv_mul_eq_div, le_div_iff₀ hr]
  nlinarith [Real.add_one_le_exp (r * x)]

private theorem summable_norm_mul_exp_half {F : Type} [NormedAddCommGroup F] (ℓ : ι → E →L[ℂ] ℂ) (c : ι → F)
    (x : E) {r : ℝ} (hr : 0 < r) (h : Summable fun i => ‖c i‖ * Real.exp ((ℓ i x).re + r * ‖ℓ i‖)) :
    Summable fun i => ‖c i‖ * ‖ℓ i‖ * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖) := by
  refine (h.mul_left (r / 2)⁻¹).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have h1 := le_inv_mul_exp (x := ‖ℓ i‖) (by positivity : (0 : ℝ) < r / 2)
  calc ‖c i‖ * ‖ℓ i‖ * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖) ≤
        ‖c i‖ * ((r / 2)⁻¹ * Real.exp (r / 2 * ‖ℓ i‖)) * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖) := by gcongr
    _ = (r / 2)⁻¹ * ‖c i‖ * (Real.exp (r / 2 * ‖ℓ i‖) * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖)) := by ring
    _ = (r / 2)⁻¹ * (‖c i‖ * Real.exp ((ℓ i x).re + r * ‖ℓ i‖)) := by
      rw [← Real.exp_add, show r / 2 * ‖ℓ i‖ + ((ℓ i x).re + r / 2 * ‖ℓ i‖) = (ℓ i x).re + r * ‖ℓ i‖ by ring]
      ring

private theorem hasFDerivAt_tsum_exp_linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (ℓ : ι → E →L[ℂ] ℂ) (c : ι → F) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (h : Summable fun i => ‖c i‖ * Real.exp ((ℓ i x₀).re + r * ‖ℓ i‖)) :
    HasFDerivAt (fun x => ∑' i, exp (ℓ i x) • c i) (∑' i, exp (ℓ i x₀) • (ℓ i).smulRight (c i)) x₀ := by
  have hHalfPos : (0 : ℝ) < r / 2 := by positivity
  refine hasFDerivAt_tsum_of_isPreconnected (f := fun i x => exp (ℓ i x) • c i)
    (f' := fun i x => exp (ℓ i x) • (ℓ i).smulRight (c i)) (summable_norm_mul_exp_half ℓ c x₀ hr h)
    Metric.isOpen_ball (convex_ball x₀ (r / 2)).isPreconnected (fun i x _ => ?_) (fun i x hx => ?_)
    (Metric.mem_ball_self hHalfPos) ?_ (Metric.mem_ball_self hHalfPos)
  · have := (((ℓ i).hasFDerivAt (x := x)).cexp).smul_const (c i)
    convert this using 1
    ext v
    simp [smul_smul]
  · rw [norm_smul, Complex.norm_exp, ContinuousLinearMap.norm_smulRight_apply]
    have hx' : ‖x - x₀‖ < r / 2 := by simpa [dist_eq_norm] using hx
    have hReBound2 : (ℓ i x).re ≤ (ℓ i x₀).re + r / 2 * ‖ℓ i‖ := by
      have h1 : (ℓ i x).re = (ℓ i x₀).re + (ℓ i (x - x₀)).re := by simp [map_sub]
      have h2 : (ℓ i (x - x₀)).re ≤ ‖ℓ i‖ * ‖x - x₀‖ := (re_le_norm _).trans ((ℓ i).le_opNorm _)
      have h3 : ‖ℓ i‖ * ‖x - x₀‖ ≤ ‖ℓ i‖ * (r / 2) := mul_le_mul_of_nonneg_left hx'.le (norm_nonneg _)
      linarith
    calc Real.exp (ℓ i x).re * (‖ℓ i‖ * ‖c i‖) ≤
          Real.exp ((ℓ i x₀).re + r / 2 * ‖ℓ i‖) * (‖ℓ i‖ * ‖c i‖) := by gcongr
      _ = _ := by ring
  · refine Summable.of_norm_bounded h fun i => ?_
    rw [norm_smul, Complex.norm_exp, mul_comm]
    gcongr
    exact le_add_of_nonneg_right (by positivity)

private theorem contDiffAt_tsum_exp_linear (ℓ : ι → E →L[ℂ] ℂ) {U : Set E} (hU : IsOpen U) (m : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (c : ι → F),
      (∀ x ∈ U, ∃ r > 0, Summable fun i => ‖c i‖ * Real.exp ((ℓ i x).re + r * ‖ℓ i‖)) →
      ∀ x ∈ U, ContDiffAt ℂ m (fun x => ∑' i, exp (ℓ i x) • c i) x := by
  induction m with
  | zero =>
    intro F _ _ _ c hc x hx
    refine contDiffAt_zero.2 ⟨U, hU.mem_nhds hx, fun y hy => ?_⟩
    obtain ⟨r, hr, h⟩ := hc y hy
    exact (hasFDerivAt_tsum_exp_linear ℓ c hr h).continuousAt.continuousWithinAt
  | succ m ih =>
    intro F _ _ _ c hc x hx
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => ∑' i, exp (ℓ i y) • (ℓ i).smulRight (c i), ⟨U, hU.mem_nhds hx, fun y hy => ?_⟩,
      ih (E →L[ℂ] F) (fun i => (ℓ i).smulRight (c i)) (fun y hy => ?_) x hx⟩
    · obtain ⟨r, hr, h⟩ := hc y hy
      exact hasFDerivAt_tsum_exp_linear ℓ c hr h
    · obtain ⟨r, hr, h⟩ := hc y hy
      refine ⟨r / 2, by positivity, (summable_norm_mul_exp_half ℓ c y hr h).congr fun i => ?_⟩
      rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm ‖ℓ i‖]

end Estimates27

private def thetaExponentLinear (u : Fin g → ℝ) : ((SymmetricIndex g → ℂ) × (Fin g → ℂ)) →L[ℂ] ℂ :=
  (∑ p : SymmetricIndex g, ((Real.pi : ℂ) * I * (2 * ((u p.1.1 : ℂ) * u p.1.2))) •
      (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℂ (SymmetricIndex g → ℂ) (Fin g → ℂ))) +
    ∑ j, (2 * Real.pi * I * u j) •
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) (Fin g → ℂ))

private theorem thetaExponentLinear_apply (u : Fin g → ℝ) (x : (SymmetricIndex g → ℂ) × (Fin g → ℂ)) :
    thetaExponentLinear u x = ∑ p : SymmetricIndex g, (Real.pi : ℂ) * I * (2 * ((u p.1.1 : ℂ) * u p.1.2)) * x.1 p +
      ∑ j, 2 * Real.pi * I * u j * x.2 j := by
  simp [thetaExponentLinear]

private theorem thetaTerm_eq_exp_linear (u : Fin g → ℝ) (x : (SymmetricIndex g → ℂ) × (Fin g → ℂ)) :
    thetaExpTerm (symmetricMatrixOfCoords x.1) x.2 u = exp (thetaExponentLinear u x) := by
  rw [thetaExpTerm, thetaExponentLinear_apply, quadForm_symmetricMatrixOfCoords, dotProduct, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> refine Finset.sum_congr rfl fun _ _ => by ring

private theorem norm_thetaExponentLinear_le (u : Fin g → ℝ) :
    ‖thetaExponentLinear u‖ ≤ 2 * Real.pi * Fintype.card (SymmetricIndex g) * ∑ j, u j ^ 2 + 2 * Real.pi * ∑ j, |u j| := by
  have hK : ∑ p : SymmetricIndex g, 2 * Real.pi * (|u p.1.1| * |u p.1.2|) + ∑ j, 2 * Real.pi * |u j| ≤
      2 * Real.pi * Fintype.card (SymmetricIndex g) * ∑ j, u j ^ 2 + 2 * Real.pi * ∑ j, |u j| := by
    have h1 : ∑ p : SymmetricIndex g, 2 * Real.pi * (|u p.1.1| * |u p.1.2|) ≤
        2 * Real.pi * Fintype.card (SymmetricIndex g) * ∑ j, u j ^ 2 :=
      calc ∑ p : SymmetricIndex g, 2 * Real.pi * (|u p.1.1| * |u p.1.2|) ≤
            ∑ _p : SymmetricIndex g, 2 * Real.pi * ∑ j, u j ^ 2 :=
            Finset.sum_le_sum fun p _ => by gcongr; exact abs_mul_abs_le_sum_sq u p.1.1 p.1.2
        _ = 2 * Real.pi * Fintype.card (SymmetricIndex g) * ∑ j, u j ^ 2 := by simp; ring
    have h2 : ∑ j, 2 * Real.pi * |u j| = 2 * Real.pi * ∑ j, |u j| := by rw [Finset.mul_sum]
    linarith
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans hK
  rw [thetaExponentLinear_apply, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  · have hc : ‖(Real.pi : ℂ) * I * (2 * ((u p.1.1 : ℂ) * u p.1.2))‖ = 2 * Real.pi * (|u p.1.1| * |u p.1.2|) := by
      simp [abs_of_pos Real.pi_pos]
      ring
    rw [norm_mul, hc]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.1 p).trans (norm_fst_le v)) (by positivity)
  · have hd : ‖2 * (Real.pi : ℂ) * I * u j‖ = 2 * Real.pi * |u j| := by
      simp [abs_of_pos Real.pi_pos]
    rw [norm_mul, hd]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.2 j).trans (norm_snd_le v)) (by positivity)

private theorem exists_summable_weighted_theta (s : Multiset (Fin g)) (a : Fin g → ℝ)
    {x : (SymmetricIndex g → ℂ) × (Fin g → ℂ)} (hx : sourceSiegel (symmetricMatrixOfCoords x.1)) :
    ∃ r > 0, Summable fun n : Fin g → ℤ => ‖multisetMonomial s (fun j => (n j : ℝ) + a j)‖ *
      Real.exp ((thetaExponentLinear (fun j => (n j : ℝ) + a j) x).re + r * ‖thetaExponentLinear fun j => (n j : ℝ) + a j‖) := by
  obtain ⟨δ, hδ, hY⟩ := hx.exists_coercive_bound
  set N : ℝ := (Fintype.card (SymmetricIndex g) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set r := δ / (4 * (N + 1))
  have hr : 0 < r := by positivity
  have hrN : r * N ≤ δ / 4 := by
    simp only [r]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨r, hr, (summable_weighted_thetaTerm s hδ hY a x.2 (2 * Real.pi * r)).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_⟩
  set u : Fin g → ℝ := fun j => (n j : ℝ) + a j
  have hL := norm_thetaExponentLinear_le u
  have hS : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hReBound2 : Real.exp (thetaExponentLinear u x).re = ‖thetaExpTerm (symmetricMatrixOfCoords x.1) x.2 u‖ := by
    rw [thetaTerm_eq_exp_linear, Complex.norm_exp]
  have hNormBound : r * ‖thetaExponentLinear u‖ ≤ Real.pi * δ / 2 * ∑ j, u j ^ 2 + 2 * Real.pi * r * ∑ j, |u j| := by
    calc r * ‖thetaExponentLinear u‖ ≤ r * (2 * Real.pi * N * ∑ j, u j ^ 2 + 2 * Real.pi * ∑ j, |u j|) :=
          mul_le_mul_of_nonneg_left hL hr.le
      _ = 2 * Real.pi * (r * N) * ∑ j, u j ^ 2 + 2 * Real.pi * r * ∑ j, |u j| := by ring
      _ ≤ 2 * Real.pi * (δ / 4) * ∑ j, u j ^ 2 + 2 * Real.pi * r * ∑ j, |u j| := by gcongr
      _ = _ := by ring
  rw [Real.exp_add, hReBound2, ← mul_assoc]
  gcongr

theorem contDiffOn_weightedShiftedTheta (s : Multiset (Fin g)) (a : Fin g → ℝ) :
    ContDiffOn ℂ ∞ (fun x : (SymmetricIndex g → ℂ) × (Fin g → ℂ) => weightedShiftedThetaSum s (symmetricMatrixOfCoords x.1) a x.2)
      {x | sourceSiegel (symmetricMatrixOfCoords x.1)} := by
  have hU : IsOpen {x : (SymmetricIndex g → ℂ) × (Fin g → ℂ) | sourceSiegel (symmetricMatrixOfCoords x.1)} :=
    isOpen_siegel_coords.preimage continuous_fst
  have hF : (fun x : (SymmetricIndex g → ℂ) × (Fin g → ℂ) => weightedShiftedThetaSum s (symmetricMatrixOfCoords x.1) a x.2) =
      fun x => ∑' n : Fin g → ℤ, exp (thetaExponentLinear (fun j => (n j : ℝ) + a j) x) •
        multisetMonomial s (fun j => (n j : ℝ) + a j) := by
    funext x
    refine tsum_congr fun n => ?_
    rw [thetaTerm_eq_exp_linear, smul_eq_mul, mul_comm]
  rw [hF]
  exact contDiffOn_infty.2 fun m x hx => (contDiffAt_tsum_exp_linear _ hU m ℂ _
    (fun y hy => exists_summable_weighted_theta s a hy) x hx).contDiffWithinAt

end ArithmeticCore.AbelianHeights2
