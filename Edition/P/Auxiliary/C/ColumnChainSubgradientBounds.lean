/- Reading edition
Uses an integral estimate for decreasing functions and a chain formed by adjoining matrix
columns to bound subgradient coordinates by filtration dimensions and dimension
increments.
-/

module

public import P.Auxiliary.C.ColumnSpanAndDimensionBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalEnvelopeEstimates
open SubmoduleModel SubmoduleModel.Sub

theorem integral_le_shift_mul_bound {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (hStepAux5 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => hStepAux5 a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def towerSpan (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  span_bounded_elements_eq_top (intMatrixCast K v) fun i => (y i).step (a - β i)

theorem integrand_eq_dim_sub_rank (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    normalizedStepDimension v y β a = FiniteRankModel.size2 (towerSpan v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [normalizedStepDimension, columnSpan_eq_span_cast, towerSpan]

theorem antitone_shifted_span (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (towerSpan v y β) :=
  fun _ _ h => shift_span_mono _ fun i => (y i).anti (sub_le_sub_right h _)

theorem column_step_le_shifted_span (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).mapVector (fun j => (v j i : K)) ≤ towerSpan v y β a :=
  mapVector_le_columnSpan (intMatrixCast K v) (fun i => (y i).step (a - β i)) i

theorem shift_bound_of_subgradient [DecidableEq ρ] (hm : M.mass2 = 1) {v : Matrix ρ κ ℤ} (hWitness :
    HasStandardBasisColumns v) {y : κ → M.F}
    {β sh : κ → ℝ} (hShiftLift2 : ∀ β', integratedStepDimension v y β + ∑ i, sh i * (β' i - β i) ≤
        integratedStepDimension v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (hStepAux5 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).mapVector (fun j => (v j k : K)) ≤ towerSpan v y β a)
    (h₂ : ∀ a, c < a → FiniteRankModel.size2 (M := M) (towerSpan v y β a ⊔ ((y k).step (a - δ - β k)).mapVector fun j => (v j k : K)) -
      FiniteRankModel.size2 (towerSpan v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, towerSpan v y β' a ≤ towerSpan v y β a ⊔ ((y k).step (a - δ - β k)).mapVector fun j => (v j k : K) :=
    fun a => shift_span_le fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (column_step_le_shifted_span v y β a i).trans le_sup_left
  have hint := integrable_centered_column_dim hm hWitness y
  have key := integral_le_shift_mul_bound ((hint β').sub (hint β)) hg hStepAux5 hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := hShiftLift2 β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, integratedStepDimension, integratedStepDimension] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := FiniteRankModel.dim_mono ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, integrand_eq_dim_sub_rank]
    linarith
  · have := FiniteRankModel.dim_mono (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, integrand_eq_dim_sub_rank]
    linarith

structure ColumnChain [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = span_bounded_elements_eq_top 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ mapVector (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def scaledExtendedFiltrations (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def importedMixedShimuraHeightsProof (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem fromCols_one_has_basis_columns [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    HasStandardBasisColumns (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem fromCols_one_cast_left [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace ColumnChain
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : ColumnChain y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (hTheta13 : 0 < ϑ)
include h

theorem le_succ2 (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.le_succ2 ⟨k, hk⟩)

theorem column_le_succ (i : Fin n) : mapVector (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem sum_dims_and_increments_eq_card (hm : M.mass2 = 1) :
    ∑ k, Sum.elim (fun j => FiniteRankModel.size2 ((y j).step (b j)))
      (fun i : Fin n => FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i)),
    Finset.sum_range_sub (fun i => FiniteRankModel.size2 (S i)), h.zero, h.last, dim_columnSpan_one, FiniteRankModel.dim_top, hm]
  ring

include hξ hTheta13

theorem chain_le_shifted_span {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ towerSpan (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) (importedMixedShimuraHeightsProof n b ξ ϑ) a := by
  have hXiNonzero : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine shift_span_le fun j => le_trans ?_ (column_step_le_shifted_span _ _ _ a (.inl j))
    rw [fromCols_one_cast_left]
    refine vectorImage_mono _ ?_
    simp only [scaledExtendedFiltrations, importedMixedShimuraHeightsProof, Sum.elim_inl, Filtration2.smul_step_of_ne_zero hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ hXiNonzero]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (column_step_le_shifted_span _ _ _ a (.inr ⟨k, hk⟩)))
    refine vectorImage_mono _ ?_
    simp only [scaledExtendedFiltrations, importedMixedShimuraHeightsProof, Sum.elim_inr, Filtration2.zero_step]
    rw [ite_eq_left (by linarith)]

variable (hm : M.mass2 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hShiftLift2 : ∀ β', integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ)
      (importedMixedShimuraHeightsProof n b ξ ϑ) + ∑ i, sh i * (β' i - importedMixedShimuraHeightsProof n b ξ ϑ i) ≤
    integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) β')
include hm hShiftLift2

theorem right_subgradient_le_dim_increment (i : Fin n) : sh (.inr i) ≤ FiniteRankModel.size2 (S (i + 1)) -
    FiniteRankModel.size2 (S i) := by
  have hC : 0 ≤ FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i) := sub_nonneg.2 (FiniteRankModel.dim_mono (h.le_succ2 i))
  set C := FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i) with hSum14
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' haLe => by
    by_cases h' : a' ≤ c
    · simp [h', haLe.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := shift_bound_of_subgradient hm (fromCols_one_has_basis_columns v) hShiftLift2 (.inr i) hg
      (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) hTheta13 (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (vectorImage_mono _ le_top).trans ((h.column_le_succ i).trans (h.chain_le_shifted_span hξ hTheta13 i.2
      (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [scaledExtendedFiltrations, Sum.elim_inr, Filtration2.zero_step,
        show importedMixedShimuraHeightsProof n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (dim_sup_sub_antitone (h.chain_le_shifted_span hξ hTheta13 i.2.le (by linarith)) _).trans ?_
      rw [hSum14, h.succ i]
      exact le_rfl
    · rw [mapVector, SubmoduleModel.Sub.map_bot2, sup_bot_eq, sub_self]

theorem left_subgradient_le_shifted_dim (j : ρ) : sh (.inl j) ≤ FiniteRankModel.size2 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have hXiNonzero : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (scaledExtendedFiltrations n y ξ (.inl j)).step (a -
      importedMixedShimuraHeightsProof n b ξ ϑ (.inl j)) :=
    fun _ _ haLe => (scaledExtendedFiltrations n y ξ (.inl j)).anti (sub_le_sub_right haLe _)
  have key := shift_bound_of_subgradient hm (fromCols_one_has_basis_columns v) hShiftLift2 (.inl j)
    (g := fun a => FiniteRankModel.size2 ((scaledExtendedFiltrations n y ξ (.inl j)).step (a -
        importedMixedShimuraHeightsProof n b ξ ϑ (.inl j))))
    (fun _ _ haLe => FiniteRankModel.dim_mono (hanti haLe)) (fun _ => FiniteRankModel.dim_nonneg _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.chain_le_shifted_span hξ hTheta13 le_rfl ha))
    fun a _ => dim_sup_mapVector_sub_le _ (hanti (sub_le_self a zero_le_one)) (column_step_le_shifted_span _ _ _ a _)
  simp only [scaledExtendedFiltrations, importedMixedShimuraHeightsProof, Sum.elim_inl, Filtration2.smul_step_of_ne_zero hξ] at key
  convert key using 3
  field_simp
  ring
end ColumnChain

theorem tendsto_dim_step_sub_div_exp (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => FiniteRankModel.size2 (y.step (b - c / Real.exp t))) atTop (𝓝 (FiniteRankModel.size2 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ CompleteValuedLattice.tendsto_val_iInf hanti

end LocalEnvelopeEstimates
end AuxiliaryTheory
