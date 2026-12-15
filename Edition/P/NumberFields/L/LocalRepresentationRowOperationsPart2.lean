/- Reading edition
Shows that local representations are preserved by unit row scalings, simultaneous swaps of
rows and weights, and row additions satisfying an order condition.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable ModApprox)

private theorem is_frame_scale_rows_iff {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (ResidueClosureWittVectors p)) (c : σ → ResidueClosureWittVectors p) (hc : ∀ α, IsUnit (c α)) :
    IsFrame2 (Matrix.of fun α l => c α * w α l) ↔ IsFrame2 w := by
  let v : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold IsFrame2
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold IsFrame2
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem local_frame_scale_rows_iff (w : σ → 𝒜 → A.CoordPolynomial) (u : σ → A.CoordPolynomial)
    (hu : ∀ α, IsUnit (P.2 (u α))) : IsFrameAtPrime P (scaleRows u w) ↔ IsFrameAtPrime P w := by
  have h := is_frame_scale_rows_iff (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [IsFrameAtPrime, scaleRows, map_mul] using h

omit [DecidableEq σ] in
private theorem local_rep_scale_rows_iff (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (u : σ → A.CoordPolynomial)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.IsFrameApproximationAtPrime P Z (scaleRows u w) a y e p ↔ S.IsFrameApproximationAtPrime P Z w a y e p := by
  have hTransfer : IsFrameAtPrime P w → ∀ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) Z E p →
      S.point2 (scaleRows u w) a P E = S.point2 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).spanningFamily.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [IntervalDimensionModel.point2, scaleRows, map_mul] using h
  rw [IntervalDimensionModel.IsFrameApproximationAtPrime, IntervalDimensionModel.IsFrameApproximationAtPrime, local_frame_scale_rows_iff P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← hTransfer hw E hE]
    exact h E hE
  · rw [hTransfer hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_zero_row_add (w : σ → 𝒜 → A.CoordPolynomial) (c : A.CoordPolynomial) (α γ β : σ) (l : 𝒜) :
    (P.2 (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [addRowsWithCoefficients, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem local_frame_row_add [Finite σ] (w : σ → 𝒜 → A.CoordPolynomial) (c : A.CoordPolynomial) {α γ : σ} (hαγ : α ≠ γ)
    (hw : IsFrameAtPrime P w) : IsFrameAtPrime P (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [IsFrameAtPrime, IsFrame2, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_zero_row_add,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem local_rep_swap_rows (hPK : ModelPointGeometry) (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.IsFrameApproximationAtPrime P Z w a y e p) :
    S.IsFrameApproximationAtPrime P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem local_rep_row_add_of_tail_le (hPK : ModelPointGeometry) (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.CoordPolynomial) {α γ : σ} (hαγ : α ≠ γ)
    (hIndexLe8 : ∀ l, level2 (fun j => a (α, j)) l ≤ level2 (fun j => a (γ, j)) l)
    (h : S.IsFrameApproximationAtPrime P Z w a y e p) :
    S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨local_frame_row_add P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).shearMatrix _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hIndexLe8]
  exact h E hE

theorem local_row_operations_of_inputs : swapAtStep := by
  intro hPK hPrime A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => local_rep_scale_rows_iff S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ hGammaSpec hM hMCoprime h
  have hNvUnit : IsUnit ((N : ResidueClosureWittVectors P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact hMCoprime
  have hN : IsUnit (P.2 (-(N : A.CoordPolynomial))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left hNvUnit).neg
  have hPvUnit : IsUnit (P.2 (v : A.CoordPolynomial)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right hNvUnit
  have hIndexLe8 : ∀ l, level2 (fun j => orderIndicator (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      level2 (fun j => orderIndicator (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (hPrime S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hGammaSpec) h2
    · exact zero_le
    · exact le_rfl
  have h2 := local_rep_swap_rows S P hPK hP Z _ _ y e p α γ h
  have h3 := (local_rep_scale_rows_iff S P hP Z _ (Function.update 1 α (-(N : A.CoordPolynomial)))
    (orderIndicator (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := local_rep_row_add_of_tail_le S P hPK hP Z _ _ y e p 1 hαγ hIndexLe8 h3
  have h5 := (local_rep_scale_rows_iff S P hP Z _ (Function.update 1 γ (v : A.CoordPolynomial))
    (orderIndicator (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using hPvUnit
      · simp [hβ]).2 h4
  convert h5 using 2
  have hMCastEq : ((M : ℤ) : A.CoordPolynomial) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [addRowsWithCoefficients, scaleRows, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hBetaNeGamma : β = γ
    · subst hBetaNeGamma
      simp [hαγ, hβα, Equiv.swap_apply_right, hMCastEq]
      ring
    · simp [hβα, hBetaNeGamma, Ne.symm hβα, Ne.symm hBetaNeGamma, Equiv.swap_apply_of_ne_of_ne hβα hBetaNeGamma]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
