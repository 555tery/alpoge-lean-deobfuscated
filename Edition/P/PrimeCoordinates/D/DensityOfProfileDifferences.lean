/- Reading edition
Shows that differences of related profiles form a lattice of functions containing
point-separating rounding scores and proves density on the circle of period p − 1.
-/

module

public import P.PrimeCoordinates.G.GeometricCeilingScoreEstimates

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRoundingAnalysis
open BoundedProfile

section Periodic2
variable {T a : ℝ} [Fact (0 < T)]
theorem exists_circle_approx_sq_integral_lt (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set F : AddCircle T → ℝ := AddCircle.liftIco T a f
  have hF : Measurable F := (hf.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco T a).measurable
  set n : Measure (AddCircle T) := m.map (↑)
  have hF₂ : MemLp F 2 n := .of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _ (AddCircle.equivIco T a z).2)
  have dense := (ContinuousMap.toLp_denseRange ℝ n (p := 2) ℝ ENNReal.ofNat_ne_top).dense_image
    (ContinuousMap.toLp 2 n ℝ).continuous (dense_iff_closure_eq.2 hL)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hd⟩ := dense.exists_dist_lt (hF₂.toLp F) (Real.sqrt_pos.2 hε)
  refine ⟨θ, hθ, ?_⟩
  have e₁ : ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ z, (F z - θ z) ^ 2 ∂n := by
    rw [integral_map (f := fun z => (F z - θ z) ^ 2) AddCircle.measurable_mk'.aemeasurable
      ((hF.sub θ.continuous.measurable).pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from h).mono fun μ hμ => ?_)
    simp only [F, AddCircle.liftIco_coe_apply hμ]
  have e₂ : ∫ z, (F z - θ z) ^ 2 ∂n = dist (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ), hF₂.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) n θ] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e₁, e₂]
  exact (Real.lt_sqrt dist_nonneg).1 hd
end Periodic2

variable {p : ℕ} (R : BoundedProfile (p := p) → BoundedProfile (p := p) → Prop)
def DegreeCompatible (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure Closed2 [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.fourth_supplement_of_torsion_coords γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).roundingExcess.add (const l).roundingDeficit) (.const 0)
variable {R} [Fact p.Prime] (H : Closed2 R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem DegreeCompatible.congr (h : DegreeCompatible R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : DegreeCompatible R θ' :=
  let ⟨γ, γ', hR, h⟩ := h
  ⟨γ, γ', hR, fun μ hμ => (e μ hμ).trans (h μ hμ)⟩
namespace Closed2
include H
theorem represents_add (h : DegreeCompatible R θ) (h' : DegreeCompatible R θ') : DegreeCompatible R fun μ => θ μ + θ' μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  obtain ⟨δ, δ', hR', h'⟩ := h'
  refine ⟨_, _, H.add _ _ _ _ hR hR', fun μ hμ => ?_⟩
  change θ μ + θ' μ = (γ.1 μ + δ.1 μ : ℝ) - (γ'.1 μ + δ'.1 μ : ℝ)
  rw [h μ hμ, h' μ hμ]
  ring
theorem represents_neg (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => -θ μ :=
  let ⟨_, _, hR, h⟩ := h
  ⟨_, _, H.neg _ _ hR, fun μ hμ => (congrArg Neg.neg (h μ hμ)).trans (neg_sub _ _)⟩
theorem represents_nnreal_smul (c : ℝ≥0) (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => c * θ μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.smul c _ _ hR, fun μ hμ => ?_⟩
  change c * θ μ = (c * γ.1 μ : ℝ) - (c * γ'.1 μ : ℝ)
  rw [h μ hμ, mul_sub]
theorem represents_real_smul (c : ℝ) (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact H.represents_nnreal_smul ⟨c, hc⟩ h
  · exact (H.represents_nnreal_smul ⟨-c, neg_nonneg.2 hc⟩ (H.represents_neg h)).congr fun μ _ => (neg_mul_neg c (θ μ)).symm
theorem represents_positive_part (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.pos _ _ hR, fun μ hμ => ?_⟩
  change max (θ μ) 0 = ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) - 0
  rw [h μ hμ, sub_zero, NNReal.coe_sub_def]
theorem represents_max (h : DegreeCompatible R θ) (h' : DegreeCompatible R θ') : DegreeCompatible R fun μ => max (θ μ) (θ' μ) :=
  (H.represents_add (H.represents_positive_part (H.represents_add h (H.represents_neg h'))) h').congr fun μ _ => by
    rw [← max_add_add_right, neg_add_cancel_right, zero_add]
theorem represents_min (h : DegreeCompatible R θ) (h' : DegreeCompatible R θ') : DegreeCompatible R fun μ => min (θ μ) (θ' μ) :=
  (H.represents_neg (H.represents_max (H.represents_neg h) (H.represents_neg h'))).congr fun μ _ => by rw [max_neg_neg, neg_neg]
theorem represents_const (c : ℝ) : DegreeCompatible R fun _ => c :=
  (H.represents_real_smul c (θ := fun _ => 1) ⟨_, _, H.one, fun _ _ => (sub_zero _).symm⟩).congr fun _ _ => (mul_one c).symm
theorem represents_pair_score {l : ℝ} (hl : 0 < l) : DegreeCompatible R (pairScore p l) := by
  lift l to ℝ≥0 using hl.le
  refine ⟨_, _, H.star l hl, fun μ hμ => ?_⟩
  have hc : 0 ≤ geometricCeil p l μ := hl.le.trans (geometricCeil_bounds_strict2 hl (one_pos.trans_le hμ.1)).1
  change pairScore p l μ = (((geometricCeil p l μ).toNNReal - (p + 1) / 2 * l : ℝ≥0) : ℝ) +
    (((p + 1) / 2 * l - (geometricCeil p l μ).toNNReal : ℝ≥0) : ℝ) - 0
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def, Real.coe_toNNReal _ hc, sub_zero, pairScore]
  push_cast
  rw [mul_div_right_comm, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, add_comm]
end Closed2

instance prime_sub_one_pos : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 one_lt_prime_cast2⟩
def circlePairScore {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (pairScore p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, pairScore, pairScore, ← geometricCeil_mul_prime_scale one_pos hl, mul_one])
    ((continuousOn_pair_score hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem circlePairScore_apply {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) : circlePairScore (p := p) hl μ = pairScore p l μ :=
  AddCircle.liftIco_coe_apply (a := (1 : ℝ)) (p := (p : ℝ) - 1) (f := pairScore p l) (by rwa [add_sub_cancel])
theorem pair_score_eq_zero_iff {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    pairScore p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := one_lt_prime_cast2
  have hμ₀ : 0 < μ := one_pos.trans_le hμ.1
  have hl : 0 < 2 * μ / (p + 1) := by positivity
  rw [pairScore, abs_eq_zero, sub_eq_zero, show (p + 1) * (2 * μ / (p + 1)) / 2 = μ by field_simp]
  constructor
  · intro e
    rw [geometricCeil_of_pos hl] at e
    have h₀ := GeometricRounding.unique2 hp (one_pos.trans_le hν.1) (t := 1) (m := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉)
      (n := 0) (by rw [← e, mul_one]; exact hμ) ⟨by simpa using hν.1, by simpa using hν.2⟩
    rw [e, h₀, zpow_zero, mul_one]
  · rintro rfl
    refine (geometricCeil_eq_scale hl ?_ ?_).symm
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith

theorem Closed2.closure_representable_eq_top (H : Closed2 R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | DegreeCompatible R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨.const _ 0, H.represents_const 0⟩ (fun f hf g hg => H.represents_min hf hg)
    (fun f hf g hg => H.represents_max hf hg) fun v x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.const _ (v x), H.represents_const _, rfl, rfl⟩
  have lift : ∀ z : AddCircle ((p : ℝ) - 1), ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle ((p : ℝ) - 1)) = z := fun z =>
    ⟨_, by simpa using (AddCircle.equivIco _ 1 z).2, (AddCircle.equivIco _ 1).symm_apply_apply z⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := div_pos (by linarith [hμ.1]) (by positivity)
  have hScaledValueNeZero : pairScore p (2 * μ / (p + 1)) ν ≠ 0 := fun e => hxy (by rw [(pair_score_eq_zero_iff hμ hν).1 e])
  refine ⟨.const _ (v μ) + ((v ν - v μ) / pairScore p (2 * μ / (p + 1)) ν) • circlePairScore hl.le,
    H.represents_add (H.represents_const _) (H.represents_real_smul _ ((H.represents_pair_score hl).congr fun _ h =>
        circlePairScore_apply _ h)), ?_, ?_⟩
  · change v μ + _ * circlePairScore hl.le μ = _
    rw [circlePairScore_apply _ hμ, (pair_score_eq_zero_iff hμ hμ).2 rfl, mul_zero, add_zero]
  · change v μ + _ * circlePairScore hl.le ν = _
    rw [circlePairScore_apply _ hν, div_mul_cancel₀ _ hScaledValueNeZero, add_sub_cancel]

theorem Closed2.exists_approx_energy (H : Closed2 R) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    (γ γ' : BoundedProfile (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', hR, hθ⟩, hε⟩ := exists_circle_approx_sq_integral_lt (a := 1) _ H.closure_representable_eq_top (m := m)
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real) (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have h₁ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
      have h₂ : (γ'.1 μ : ℝ) ≤ C' := hC' ⟨μ, hμ, rfl⟩
      refine (abs_sub _ _).trans ?_
      rw [NNReal.abs_eq, NNReal.abs_eq]
      exact add_le_add h₁ h₂) hε
  refine ⟨δ, δ', hR, lt_of_eq_of_lt (integral_congr_ae ?_) hε⟩
  exact (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ => by simp only [← hθ μ hμ, Pi.sub_apply]

end AuxiliaryTheory.PrimeCoordinates.ProfileRoundingAnalysis
