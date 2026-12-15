/- Reading edition
Constructs prime-indexed scheme functionals from bounded valuation families and combines
transport estimates with limiting arguments to bound their weighted defects by transport
entropy.
-/

module

public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms
import P.Auxiliary.S.SchemeTransportEntropyDeficit

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open SchemeTransport
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem BoundedValuationFamily.exists_shift_of_standard_local (Φ : BoundedValuationFamily F I E) {ρ κ :
    Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : Scheme2 BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) : ∃ sh w, IsTransport s.v sh w ∧ IsSubgradient Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.withShifts β) = 0 :=
      tendsto_nhds_unique (Φ.tendsto_score_q (isStandard_withShifts hs β)) (by simp only [normalizedValue_eq_zero_of_isEmpty,
          tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in ingredientsUltrafilter, ∃ x : ℕ × (SchemeVertex E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      NearOptimalSlice (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ IsSliceTransport s.v x.2.1 x.2.2 := by
    filter_upwards [scheme_ultrafilter_le (eventually_scale_and_size_bounds (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := exists_nearOptimalSlice (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := exists_sliceTransport ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, hWeightBound15, -⟩ := exists_transport_entropy_approximation F hs Φ.Φ Φ.le Φ.q (fun β =>
      Φ.tendsto_score_q (isStandard_withShifts hs β)) hx
  exact ⟨_, w, hw, hWeightBound15⟩

private theorem is_standard_sum2 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop}
    {s : Scheme2 BinaryIndex ρ κ} {s' : Scheme2 BinaryIndex ρ' κ'} (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) :
        (s.sum2 s').IsStandard Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [Scheme2.sum2, Scheme2.glue2, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [Scheme2.sum2, Scheme2.glue2, hi]⟩

private theorem transport_left_mass_eq_card {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : Scheme2 BinaryIndex ρ κ} {s' : Scheme2 BinaryIndex ρ' κ'} {sh w} (h : IsTransport (s.sum2 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem BoundedValuationFamily.q_add_card_mul_le_shift_left (Φ : BoundedValuationFamily F I E) {ρ κ ρ' κ' :
    Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : Scheme2 BinaryIndex ρ κ} {s' : Scheme2 BinaryIndex ρ' κ'} (c : ℝ)
    (hs : s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E)) :
    Φ.q (s.sum2 s') + Fintype.card ρ * c ≤ Φ.q ((s.withShifts fun i => s.β i + c).sum2 s') := by
  obtain ⟨sh, w, hw, hWeightBound15⟩ := Φ.exists_shift_of_standard_local (is_standard_sum2 hs hs')
  refine le_of_eq_of_le ?_ (hWeightBound15 (Sum.elim (fun i => s.β i + c) s'.β))
  simp [Scheme2.sum2, Scheme2.glue2, ← sum_mul, transport_left_mass_eq_card hw]

theorem BoundedValuationFamily.q_shift_left (Φ : BoundedValuationFamily F I E) : IsShiftCovariant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.q_add_card_mul_le_shift_left c hs hs')
  have h := Φ.q_add_card_mul_le_shift_left (-c) (isStandard_withShifts hs fun i => s.β i + c) hs'
  have e : ((s.withShifts fun i => s.β i + c).withShifts fun i => (s.withShifts fun i => s.β i + c).β i + -c) = s := by
    simp [Scheme2.withShifts]
  rw [e] at h
  linarith

theorem BoundedValuationFamily.q_le_integrated_column_dimension (Φ : BoundedValuationFamily F I E) (Z :
    SchemeDimensionModel F) : IsBoundedAboveBy I E Φ.q (integratedColumnDimension Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendsto_score_q hs) ((Z.link s I E hs).mono_left scheme_ultrafilter_le) ?_
  filter_upwards [scheme_ultrafilter_le (eventually_scale_and_size_bounds (I := I))] with p hp
  exact normalizedValue_mono hs hp.2 _ (Φ.le p)

variable (C : MinimalFlatLiouvilleData) {ℓ : ℕ} (hℓ : ℓ.Prime)

def primeValuation (E : Finset ℝ) (p : ℕ × ℕ) : WeightedValuationBounds (SchemeVertex E) :=
  if h : 0 < Flat.halfSupportIntegral (schemeLabels E p.2 p.1) then C.primeLocalFunctional hℓ _ h else ofFlat
      C.F.toTensorValuation (schemeLabels E p.2 p.1)

theorem prime_valuation_G (p : ℕ × ℕ) : (primeValuation C hℓ E p).G = Flat.halfSupportIntegral (schemeLabels E p.2 p.1) := by
  unfold primeValuation; split_ifs
  · rfl
  · exact C.F.g_eq_half_support_integral _

theorem prime_valuation_g (p : ℕ × ℕ) (S : Finset (SchemeVertex E)) :
    (primeValuation C hℓ E p).g S = C.F.g fun v : S => schemeLabels E p.2 p.1 v := by
  unfold primeValuation; split_ifs <;> rfl

theorem prime_valuation_le_flat (p : ℕ × ℕ) {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (primeValuation C hℓ E p).val T ≤ C.F.val (mkLabeled T (schemeLabels E p.2 p.1)) := by
  unfold primeValuation; split_ifs with h
  · exact stabilized_cost_le_val hℓ (C.F.g_eq_half_support_integral _).le h (pairModel_property C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem half_support_integral_pos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.halfSupportIntegral
    (schemeLabels E j L) := by
  have h1 : F.g ![(0 : EuclideanPlane), !₂[0, L]] ≤ F.g (schemeLabels E j L) := F.g_mono_of_range_subset <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : EuclideanPlane) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.distEq _ _ ▸ h2).trans_le (h1.trans_eq (F.g_eq_half_support_integral _))

private theorem prime_valuation_eq_stabilized (p : ℕ × ℕ) (hp : 0 < p.1) {X : SchemeVertex E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (primeValuation C hℓ E p).val T =
      diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (schemeLabels E p.2 p.1)) T (schemeLabels E p.2 p.1) := by
  rw [primeValuation, dite_eq_left (half_support_integral_pos C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem prime_valuation_smul_prime (p : ℕ × ℕ) (hp : 0 < p.1) {X : SchemeVertex E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (primeValuation C hℓ E p).val ((ℓ : ℚ) • T) = (primeValuation C hℓ E p).val T - 1 := by
  have h := half_support_integral_pos (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [prime_valuation_eq_stabilized C hℓ p hp, prime_valuation_eq_stabilized C hℓ p hp]
  exact stabilized_cost_smul_prime hℓ (C.F.g_eq_half_support_integral _).le h (pairModel_property C hℓ _ le_rfl h) h0

private theorem eventually_weighted_defect_bound (Z : SchemeDimensionModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : Scheme2 BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → WeightedValuationBounds (SchemeVertex E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = primeValuation C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in slope_one_ingredients, ∃ x : ℕ × (SchemeVertex E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (NearOptimalSlice (ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
          IsSliceTransport s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)) s I p.2 p.1 -
          normalizedSchemeValue (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (transportEntropy s.v (normalizeTransport x.2.2 x.1) - rowEntropy (normalizeTransport x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := exists_slice_prime_loss_bound C hs (1 - integratedColumnDimension Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_scale_and_size_bounds (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ affine_height_le_projection_add_const
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, prime_valuation_eq_stabilized C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem prime_score_eventually_bounded (Z : SchemeDimensionModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : Scheme2 BinaryIndex ρ κ)
    (hs : s.IsStandard (Local2 I E)) : ∃ K : ℝ, ∀ᶠ p in slope_one_ingredients, |normalizedSchemeValue
        (primeValuation C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [normalizedValue_eq_zero_of_isEmpty]⟩
  obtain ⟨K, hK⟩ := eventually_weighted_defect_bound C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => primeValuation C hℓ E)
    fun elt h => by obtain rfl := mem_singleton.1 h; rfl
  have hLogPos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|integratedColumnDimension Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, eventually_scale_and_size_bounds (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL,
        hj⟩ affine_height_le_projection_add_const affine_height_linear_forms_le_add_const
  have h1 := normalizedValue_mono (ψ := ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)) hs hj p.1 (prime_valuation_le_flat C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.normalized_isProbabilityTransport ht.pos ht.ne).entropy_sub_rowEntropy_le
      (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' hLogPos).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (integratedColumnDimension Z.F s),
      neg_abs_le (integratedColumnDimension Z.F s)]

def primeValuationFamily (Z : SchemeDimensionModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) : BoundedValuationFamily C.F I E where
  Φ := primeValuation C hℓ E
  flatOfPos p _ := prime_valuation_G C hℓ p
  labelRestriction := prime_valuation_g C hℓ
  le := prime_valuation_le_flat C hℓ
  bdd := prime_score_eventually_bounded C hℓ Z

open Classical in
def primeFunctional (Z : SchemeDimensionModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) (ℓ : ℕ) : Functional BinaryIndex :=
  if h : ℓ.Prime then (primeValuationFamily C h Z I E).q else fun _ => 0

theorem prime_functional_eq_q (Z : SchemeDimensionModel C.F) : @primeFunctional C Z I E ℓ =
    @BoundedValuationFamily.q _ _ _ (primeValuationFamily C hℓ Z I E) := by
  funext ρ κ s
  simp only [primeFunctional, hℓ, dite_true]

theorem prime_functional_entropy_bound (Z : SchemeDimensionModel C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    HasDefectEntropyBound I E (integratedColumnDimension Z.F) P (primeFunctional C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → WeightedValuationBounds (SchemeVertex E) := fun ℓ p =>
    if h : ℓ.Prime then primeValuation C h E p else ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = primeValuation C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have hLink (β : κ → ℝ) := (Z.link _ I E (isStandard_withShifts hs β)).mono_left scheme_ultrafilter_le
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)) s I p.2 p.1 -
          normalizedSchemeValue (ψ ℓ p) s I p.2 p.1)) ingredientsUltrafilter
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnDimension Z.F s - primeFunctional C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((hLink s.β).sub ?_).const_mul _
    rw [hψ ℓ h, prime_functional_eq_q C (hP ℓ h)]
    exact (primeValuationFamily C (hP ℓ h) Z I E).tendsto_score_q hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : integratedColumnDimension Z.F (s.withShifts β) = 0 :=
      tendsto_nhds_unique (hLink β) (by simp only [normalizedValue_eq_zero_of_isEmpty, tendsto_const_nhds])
    have hs0 : integratedColumnDimension Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [normalizedValue_eq_zero_of_isEmpty])]
    simpa [transportEntropy] using hε.le
  obtain ⟨K, hK⟩ := eventually_weighted_defect_bound C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono scheme_ultrafilter_le).choice
  obtain ⟨w, hw, hWeightBound15, hwSpec⟩ := exists_transport_entropy_approximation C.F hs (fun p =>
      ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (integratedColumnDimension Z.F) hLink (hx.mono fun _ h => h.1)
  refine ⟨_, w, hWeightBound15, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (hwSpec.add (tendsto_const_div_fst K)) (hx.mono fun _ h => h.2)
  linarith

end AuxiliaryTheory.PlanarValuation
