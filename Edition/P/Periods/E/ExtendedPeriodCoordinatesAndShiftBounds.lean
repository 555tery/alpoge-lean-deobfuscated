/- Reading edition
Parametrizes symmetric period matrices together with complex vectors, establishes openness
and preconnectedness of the domain, and controls quadratic lower bounds under uniform
shifts.
-/

import P.Periods.T.ThetaJetFramesAndReducedPeriods
import P.Periods.S.SymmetricPeriodDomainGeometry

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem theta_point_of_coords_add_smul (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    thetaPointOfCoords M (ξ + t • v) = thetaPointOfCoords M ξ + t • thetaPointOfCoords M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change periodMatrixOfCoords M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [period_matrix_add_smul]
    ext i j
    simp only [thetaPointOfCoords, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply, diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [thetaPointOfCoords, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem theta_point_period_is_symm (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (thetaPointOfCoords M ξ).1.IsSymm := by
  exact (period_matrix_is_symm _).add (isSymm_diagonal _)

private noncomputable def thetaPointLinearMap (g M : ℕ) : (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] ThetaEvaluationPoint g where
  toFun := thetaPointOfCoords M
  map_add' ξ v := by simpa using theta_point_of_coords_add_smul ξ v 1
  map_smul' t v := by
    have h0 : thetaPointOfCoords M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [thetaPointOfCoords, periodMatrixOfCoords]
    simpa [h0] using theta_point_of_coords_add_smul (M := M) 0 v t

private theorem posDef_iff_quadForm_pos :
    CellAssignment (thetaPointOfCoords M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < imaginaryQuadForm (thetaPointOfCoords M ξ).1 x := by
  refine ⟨fun h x hx => by simpa [imaginaryQuadForm] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨theta_point_period_is_symm ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [imaginaryQuadForm] using h x hx
  exact isHermitian_iff_isSymm.2 ((theta_point_period_is_symm ξ).map _)

private theorem imaginary_form_add_const (t : ℂ) (x : Fin g → ℝ) :
    imaginaryQuadForm (thetaPointOfCoords M fun j => ξ j + t).1 x = imaginaryQuadForm (thetaPointOfCoords M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (thetaPointOfCoords M fun j => ξ j + t).1.map Complex.im = (thetaPointOfCoords M ξ).1.map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [thetaPointOfCoords, periodMatrixOfCoords, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [imaginaryQuadForm, imaginaryQuadForm, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem shifted_imaginary_form_add_const (t : ℂ) (x : Fin g → ℝ) :
    shiftedImaginaryQuadraticForm (thetaPointOfCoords M fun j => ξ j + t) x = shiftedImaginaryQuadraticForm (thetaPointOfCoords M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [shiftedImaginaryQuadraticForm, shiftedImaginaryQuadraticForm, imaginary_form_add_const]
  simp only [thetaPointOfCoords, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem coords_eq_zero_of_theta_point_zero (hM : M ≠ 0) (h : thetaPointOfCoords M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 := fun i => by simpa [thetaPointOfCoords, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : periodMatrixOfCoords M (ξ ∘ .inl) = 0 := by simpa [thetaPointOfCoords, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (eq_zero_of_period_matrix_eq_zero hM h1) j
  · exact h2 i

theorem exists_theta_coords_of_is_symm (hM : M ≠ 0) {P : ThetaEvaluationPoint g} (h : P.1.IsSymm) : ∃ ξ, thetaPointOfCoords M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := exists_period_coords_of_is_symm hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [thetaPointOfCoords, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη, sub_add_cancel]

theorem isOpen_posDef_coords : IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | CellAssignment (thetaPointOfCoords M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => imaginaryQuadForm (thetaPointOfCoords M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => (thetaPointOfCoords M z.1).1 :=
      ((thetaPointLinearMap g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < imaginaryQuadForm (thetaPointOfCoords M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (posDef_iff_quadForm_pos.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine posDef_iff_quadForm_pos.2 fun x hx => ?_
  have hInvNormPos : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [imaginaryQuadForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left hInvNormPos).1 ((mul_pos_iff_of_pos_left hInvNormPos).1 h3)

theorem isPreconnected_posDef_coords : IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | CellAssignment (thetaPointOfCoords M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => posDef_iff_quadForm_pos.2 fun x hx => ?_
  have e : (thetaPointOfCoords M (a • ξ + b • η)).1.map Complex.im =
      a • (thetaPointOfCoords M ξ).1.map Complex.im + b • (thetaPointOfCoords M η).1.map Complex.im := by
    have e1 : thetaPointOfCoords M (a • ξ + b • η) = (a : ℂ) • thetaPointOfCoords M ξ + (b : ℂ) • thetaPointOfCoords M η := by
      have := (thetaPointLinearMap g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [imaginaryQuadForm, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (posDef_iff_quadForm_pos.1 hξ x hx) (posDef_iff_quadForm_pos.1 hη x hx) ha hb hab

theorem is_compact_theta_point_preimage (hM : M ≠ 0) {K : Set (ThetaEvaluationPoint g)} (hK : IsCompact K) :
    IsCompact {ξ | thetaPointOfCoords M ξ ∈ K} := by
  exact ((thetaPointLinearMap g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => coords_eq_zero_of_theta_point_zero hM h)).isCompact_preimage hK

theorem posDef_add_upper_half (h : CellAssignment (thetaPointOfCoords M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    CellAssignment (thetaPointOfCoords M fun j => ξ j + t).1 := by
  refine posDef_iff_quadForm_pos.2 fun x hx => ?_
  rw [imaginary_form_add_const]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (posDef_iff_quadForm_pos.1 h x hx) (by positivity)

theorem ThetaPointLowerBound.isSiegel_of_lowerBound {R : ℕ} (hR : R ≠ 0) (h : ThetaPointLowerBound M R (thetaPointOfCoords M ξ)) : CellAssignment (thetaPointOfCoords M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine posDef_iff_quadForm_pos.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.hReduced17 x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem ThetaPointLowerBound.double_radius {R : ℕ} (hR : R ≠ 0) {P : ThetaEvaluationPoint g} (h : ThetaPointLowerBound M R P) : ThetaPointLowerBound M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.hReduced17 x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem ThetaPointLowerBound.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B) (h : ThetaPointLowerBound M R (thetaPointOfCoords M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : ThetaPointLowerBound M (2 * R) (thetaPointOfCoords M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have hHalf2 : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have hQuadBound := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ imaginaryQuadForm (thetaPointOfCoords M ξ).1 x := h.hReduced17 x
    change _ ≤ imaginaryQuadForm _ x
    rw [imaginary_form_add_const]
    rw [one_div_mul_eq_div, hHalf2] at h7
    rw [add_zero] at hQuadBound
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have hAuxBound : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have hQuadBound := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have hGrowth : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, hHalf2] at h7
    rw [add_div] at hQuadBound
    rw [e, shifted_imaginary_form_add_const]
    push_cast
    linarith

end PeriodLatticeRealization
