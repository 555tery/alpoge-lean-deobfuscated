/- Reading edition
Combines multiplicativity of pairings with limiting estimates to establish Kronecker
product identities and sufficient conditions for comparing rows of tagged matrix
functionals.
-/

module

public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks
import P.Auxiliary.M.MatrixPairingKroneckerBounds
import P.Auxiliary.C.ControlledTensorSubstitutionBounds
import P.Auxiliary.T.TaggedRankDualityAndScaling

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem mul_exp_pi_le_mul_exp_seven {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem matrix_pair_kronecker_estimate {s R G : ℝ} (hG : 0 < G) (b : κ → Compatibility A) (a : ι →
    Compatibility A) (m : Matrix κ ι ℚ) (b' : κ' → Compatibility B)
    (a' : ι' → Compatibility B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).radius2 ≤ R) (ha : ∀ i, (a i).radius2 ≤ R)
    (hb' : ∀ k, (b' k).radius2 ≤ R) (ha' : ∀ i, (a' i).radius2 ≤ R) [Nonempty A] [Nonempty B] :
    let P := (matrixPair s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (matrixPair s b a m).ex F G * (matrixPair s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨ControlledTensorSubstitution.mul_ex_le_kronecker_ex F b a m b' a' m' hG,
      (ControlledTensorSubstitution.kronecker_ex_le_mul_ex_error F b a m b' a' m' hG hR
    (fun k l => ((b k).norm_le_radius l).trans (hb k)) (fun i l => ((a i).norm_le_radius l).trans (ha i))
    (fun k l => ((b' k).norm_le_radius l).trans (hb' k)) fun i l => ((a' i).norm_le_radius l).trans (ha' i)).trans
    (mul_exp_pi_le_mul_exp_seven (mul_nonneg (WeightedTensor.ex_nonneg ..) (WeightedTensor.ex_nonneg ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem pair_ex_mul (s G : ℝ) (t u : Compatibility A) (t' u' : Compatibility B) :
    (pair2 s (t.mul t') (u.mul u')).ex F G = (pair2 s t u).ex F G * (pair2 s t' u').ex F G :=
  ControlledTensorSubstitution.pair_ex_mul F s G t u t' u'
theorem matrix_pair_ex_up2 (s G c d : ℝ) (b : κ → Compatibility A) (a : ι → Compatibility A) (m : Matrix κ ι ℚ) :
    (matrixPair s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (matrixPair s b a m).ex F G := add_comm d c ▸ matrix_pair_ex_up F b a m d c
theorem pair_ex_stack {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, Compatibility (A p)) :
    (pair2 s (Compatibility.stack t) (Compatibility.stack u)).ex F G = ∏ p, (pair2 s (t p) (u p)).ex F G :=
        ControlledTensorSubstitution.pair_ex_stack F s G t u
theorem matrix_pair_ex_pow_le_stack {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : Compatibility A)
    (a : ι → Compatibility A) : (matrixPair s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (matrixPair s (fun _ : Unit => Compatibility.stack fun _ : P => t) (fun f : P → ι => Compatibility.stack fun p => a (f p))
        fun _ _ => 1).ex F G := ControlledTensorSubstitution.matrix_pair_ex_pow_le_stack F hG t a
theorem pair_add_reaches_product (s s' : ℝ) (t u : Compatibility A) :
    (pair2 (s + s') t u).Reaches ((pair2 s (Compatibility.basis2 A) u).mul ((pair2 s' t (Compatibility.basis2 A)).shift !₂[0, s])) :=
  ControlledTensorSubstitution.pair_add_reaches_product s s' t u

theorem pair_reaches_product_zero_shift (s : ℝ) (τ u : Compatibility A) : (pair2 s τ u).Reaches ((pair2 s (Compatibility.basis2 A) u).mul
    ((pair2 0 τ (Compatibility.basis2 A)).shift !₂[0, s])) := by
  simpa only [add_zero] using pair_add_reaches_product s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R → ∀ σ, Compatibility (𝒜 σ)} {u' : C' →
      ∀ σ, Compatibility (ℬ σ)} {t' : R' → ∀ σ, Compatibility (ℬ σ)}

theorem ConvergesToForm.mul (hs : 0 < s) {r : TaggedMatrixRank C R} {r' : TaggedMatrixRank C' R'} {r₂ :
    TaggedMatrixRank (C × C') (R × R')} (h : ConvergesToForm F 𝒰 s u t r)
    (h' : ConvergesToForm F 𝒰 s u' t' r')
    (h₂ : ConvergesToForm F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : VanishingRadius 𝒰 u) (ht : VanishingRadius 𝒰 t) (hu' : VanishingRadius 𝒰 u') (ht' : VanishingRadius 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := TaggedMatrixLimits.exists_common_vanishing_bound hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', hRhoPrimeAux, hRhoPrimeSpec, ha', hb'⟩ := TaggedMatrixLimits.exists_common_vanishing_bound hu' ht' (fun i =>
      (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← TaggedRankDuality.up_mul_up] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (TaggedMatrixLimits.tendsto_mul_exp_of_tendsto_zero (s :=
      s) hQ (by simpa using hρ.add hRhoPrimeAux)
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ControlledTensorSubstitution.kronecker_ex_le_mul_ex_error F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (hRhoPrimeSpec σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (hRhoPrimeSpec σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (hRhoPrimeSpec σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ControlledTensorSubstitution.mul_ex_le_kronecker_ex F _ _ m _ _ m' hs

private theorem ConvergesToForm.row_le_of_vanishing_auxiliary (hs : 0 < s) {r : TaggedMatrixRank C R} (h :
    ConvergesToForm F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : WeightedTensor, Y.T ≠ 0 ∧ Y.eval3 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).Reaches (ControlledTensorSubstitution.extendByTensor (t t₀ σ) Y)) : r.RowDominatedBy τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (TaggedMatrixLimits.tendsto_mul_exp_of_tendsto_zero (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, hWitness, hq, hi⟩
  rw [e, e]
  refine (ControlledTensorSubstitution.ex_matrix_pair_replace_row_le F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((matrix_pair_mono ?_ (fun _ => Compatibility.Reaches.refl2 _) m).ex_le F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(Compatibility.Reaches.refl2 _).up (add_le_of_nonpos_right hWitness), Compatibility.Reaches.refl2 _]

omit [𝒰.NeBot] in
private theorem eventually_exists_row_auxiliary {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (Compatibility.basis2 _).Reaches (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).auxiliary_structure_of_components F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : WeightedTensor, Y.T ≠ 0 ∧ Y.eval3 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).radius2) ∧ (t τ σ).Reaches (ControlledTensorSubstitution.extendByTensor (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, hWitness, hq, h⟩ := ControlledTensorSubstitution.exists_bounded_tensor_same_eval F (t τ σ)
      (t τ σ).radius_nonneg (t τ σ).norm_le_radius
  exact ⟨Y, hY, hWitness.trans_le hg, hq, h.trans (ControlledTensorSubstitution.extendByTensor_mono h₀ Y)⟩

theorem ConvergesToForm.row_le_of_nonpos_score (hs : 0 < s) {r : TaggedMatrixRank C R} (h : ConvergesToForm F 𝒰 s u t r)
    (ht : VanishingRadius 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (Compatibility.basis2 _).Reaches (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰,
        (t τ σ).auxiliary_structure_of_components F ≤ 0) : r.RowDominatedBy τ t₀ :=
  h.row_le_of_vanishing_auxiliary F hs (ht τ) (fun σ => (t τ σ).radius_nonneg) (eventually_exists_row_auxiliary F h₀ hg)

theorem ConvergesToForm.product_row_le_left (hs : 0 < s) {secondVolume : C → ∀ σ, Compatibility (𝒜 σ × ℬ σ)}
    {r₂ : TaggedMatrixRank C (R × R')}
    (h : ConvergesToForm F 𝒰 s secondVolume (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : VanishingRadius 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (Compatibility.basis2 _).Reaches (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰,
        (t τ σ).auxiliary_structure_of_components F ≤ 0) (k : R') :
    r₂.RowDominatedBy (τ, k) (t₀, k) :=
  h.row_le_of_vanishing_auxiliary F hs (ht τ) (fun σ => (t τ σ).radius_nonneg) ((eventually_exists_row_auxiliary F h₀ hg).mono
    fun _ ⟨Y, hY, hWitness, hq, hi⟩ => ⟨Y, hY, hWitness, hq, (hi.mul (Compatibility.Reaches.refl2 _)).trans
        (ControlledTensorSubstitution.extendByTensor_mul_rel ..)⟩)
theorem ConvergesToForm.product_row_le_right (hs : 0 < s) {secondVolume : C → ∀ σ, Compatibility (𝒜 σ × ℬ σ)}
    {r₂ : TaggedMatrixRank C (R × R')}
    (h : ConvergesToForm F 𝒰 s secondVolume (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : VanishingRadius 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (Compatibility.basis2 _).Reaches (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰,
        (t' τ σ).auxiliary_structure_of_components F ≤ 0) (k : R) :
    r₂.RowDominatedBy (k, τ) (k, t₀) :=
  h.row_le_of_vanishing_auxiliary F hs (ht τ) (fun σ => (t' τ σ).radius_nonneg) ((eventually_exists_row_auxiliary F h₀ hg).mono
    fun _ ⟨Y, hY, hWitness, hq, hi⟩ => ⟨Y, hY, hWitness, hq, ((Compatibility.Reaches.refl2 _).mul hi).trans
        (ControlledTensorSubstitution.mul_extendByTensor_rel ..)⟩)

theorem OrderedMatrixRank.RowDominatedBy.column_le_of_reflected_row_le {r : TaggedMatrixRank C R} {u u₀ :
    C} (h : r.reflect2.RowDominatedBy u u₀) : r.ColumnDominatedBy u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [TaggedRankDuality.dual_dual_rank_apply] using TaggedRankDuality.dual_column_dominated_of_row h b a m c

end AuxiliaryTheory.PlanarValuation
