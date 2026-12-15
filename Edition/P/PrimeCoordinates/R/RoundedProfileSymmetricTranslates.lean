/- Reading edition
Rounds profiles to values μ·pⁿ, translates a base vector across the projective line by
transport elements, and combines defect estimates to show the resulting excess vanishes
for constant rounded profiles.
-/

module

public import P.PrimeCoordinates.M.MixedProfileUniformBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

section Prime2
variable {p : ℕ} [Fact p.Prime]
theorem geometricCeil_bounds_strict {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ BoundedProfile.geometricCeil p t μ ∧
    BoundedProfile.geometricCeil p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [BoundedProfile.geometricCeil, ite_eq_right ht.ne']
  constructor <;> linarith
theorem roundedProfile_coe (γ : BoundedProfile (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.roundedProfile.1 μ : ℝ) = BoundedProfile.geometricCeil p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [BoundedProfile.geometricCeil]
  split_ifs <;> positivity
theorem roundedProfile_isRounded (γ : BoundedProfile (p := p)) : IsRoundedProfile γ.roundedProfile := fun μ hμ => by
  have h := roundedProfile_coe γ hμ
  rw [BoundedProfile.geometricCeil] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem f_box_h_scale_eq_principal (γ : BoundedProfile (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.roundedProfile.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.roundedProfile.1 μ := by
  rw [smul_apply3]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.roundedProfile.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [roundedProfile_coe γ hμ, h, BoundedProfile.geometricCeil]; simp)
    simp [h, h₀]
  · have h₁ := geometricCeil_bounds_strict (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← roundedProfile_coe γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end Prime2

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {B : ProfileRealization X}
theorem ae_strict_between_const {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) : ∀ᵐ μ ∂B.m,
    (BoundedProfile.const (p := p) l).roundedProfile.1 μ < ((BoundedProfile.const (p := p) l).smul p).1 μ ∧
      ((BoundedProfile.const (p := p) l).smul p).1 μ < p * (BoundedProfile.const (p := p) l).roundedProfile.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [ae_mem_Ico B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hNonzero
  have h₁ := geometricCeil_bounds_strict (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := roundedProfile_coe (BoundedProfile.const (p := p) l) hμ
  change _ = BoundedProfile.geometricCeil p l μ at h₂
  have h₃ : (l : ℝ) < (BoundedProfile.const (p := p) l).roundedProfile.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm hNonzero)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def quartic_symmetries (a : GroupAction2 (finitaryGL p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F :=
    a.toFiltration3 (transportElement s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem gram_symmetric_translate (W : EquivariantFiltrationPair a) (s) : pairing2 (quartic_symmetries a z₀ s)
    (W.F (projectiveVector s)) = pairing2 z₀ (W.f 0) ∧
    pairing2 (quartic_symmetries a z₀ s) (W.F (exists_rel_prime_companion s)) = pairing2 z₀ (W.f 1) ∧
        pairing2 (quartic_symmetries a z₀ s) (W.H (projectiveForm2 s)) = pairing2 z₀ (W.h 1) := by
  rw [← transport_e0, ← transport_e1, ← transport_dual, ← W.F_equivariant _ _ (e_ne_zero2 0), ← W.F_equivariant _ _ (e_ne_zero2 1),
    ← W.G_equivariant _ _ (admissible_coordForm 1)]
  exact ⟨gram_mapFiltration _ _ _ _, gram_mapFiltration _ _ _ _, gram_mapFiltration _ _ _ _⟩
def OffCoordinateLift (B : ProfileRealization X) (z₀ : M.F) : Prop := ∀ δ, pairing2 z₀ ((B.weight3 δ).f 1) = 0 ∧
    pairing2 z₀ ((B.weight3 δ).h 1) = 0
theorem OffCoordinateLift.to_classWord (h : OffCoordinateLift B z₀) : AdmissibleFamily B (quartic_symmetries a z₀) := fun δ s =>
  ⟨(gram_symmetric_translate _ s).2.1.trans (h δ).1, (gram_symmetric_translate _ s).2.2.trans (h δ).2⟩
theorem OffCoordinateLift.defect_init_eq (h : OffCoordinateLift B z₀) (c ψ) : defect2 (quartic_symmetries a z₀) c
    (SumProductState.init (oppositePairs_opposite B)) ψ =
    (p + 1) * (pairing2 z₀ ((B.weight3 ψ).f 0) - pairing4 (B.weight3 ψ) (B.weight3 c)) := by
  have h₁ := fun s => h.to_classWord.vectorJet_gram_V_and_orthogonal (SumProductState.init (oppositePairs_opposite B)) ψ s
  have h₂ : ∀ s, pairing2 ((SumProductState.init (oppositePairs_opposite B)).d.toFiltration3 (quartic_symmetries a z₀ s))
      ((SumProductState.init (oppositePairs_opposite B)).d.toFiltration3 ((B.weight3 ψ).F (projectiveVector s))) =
          pairing2 z₀ ((B.weight3 ψ).f 0) := fun s => by
    rw [SumProductState.init_toFiltration, SumProductState.init_toFiltration]
    exact (gram_symmetric_translate (B.weight3 ψ) s).1
  rw [defect2, totalVGram, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_prime_projective_line, mul_sub]
theorem mix_bound_symmetric (c) : independence_transfer B (quartic_symmetries a z₀) c =
    ((p + 1) ^ 2 * norm2 z₀ ^ 2 - projectiveStarNorm (quartic_symmetries a z₀) ^ 2) / 2 - p * norm2 ((B.weight3 c).f 0) ^ 2 := by
  have h : ∀ s, norm2 (quartic_symmetries a z₀ s) = norm2 z₀ := fun s => norm_mapFiltration _ (a.size2 _ Unit) _
  simp only [independence_transfer, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prime_projective_line]
  ring

variable [IsAlgClosed K] (hM : M.mass2 = 1) (h : OffCoordinateLift B z₀)
include hM h
theorem OffCoordinateLift.scaled_defect_le (γ : BoundedProfile (p := p)) :
    p * ((p + 1) * (pairing2 z₀ ((B.weight3 γ).f 0) - pairing4 (B.weight3 γ) (B.weight3 γ.roundedProfile))) ≤
        independence_transfer B (quartic_symmetries a z₀) γ.roundedProfile := by
  have h₁ := uniform_bound_of_between hM h.to_classWord (roundedProfile_isRounded γ) (f_box_h_scale_eq_principal γ)
      (SumProductState.init (oppositePairs_opposite B))
  rwa [defect_smul, h.defect_init_eq, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) {E : ℝ}
  (hE : E ≤ pairing2 z₀ ((B.weight3 (.const l)).f 0) - pairing4 (B.weight3 (.const l)) (B.weight3
      (BoundedProfile.const l).roundedProfile))
  (hcap : independence_transfer B (quartic_symmetries a z₀) (BoundedProfile.const l).roundedProfile ≤ p * ((p + 1) * E))
include hl hE hcap
theorem OffCoordinateLift.excess_nonpos : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((uniform_bound_of_strict_between hM h.to_classWord (roundedProfile_isRounded _)
      (f_box_h_scale_eq_principal (.const l)) (ae_strict_between_const hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have hLe3 : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((BoundedProfile.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [hLe3]; ring, abs_of_pos hε₀]) (SumProductState.init (oppositePairs_opposite B))
  rw [defect_smul, h.defect_init_eq, show η / l * ε = t * η by rw [hLe3]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem OffCoordinateLift.defect_rounded_nonneg :
    0 ≤ defect2 (quartic_symmetries a z₀) (BoundedProfile.const l).roundedProfile (SumProductState.init
        (oppositePairs_opposite B)) (BoundedProfile.const l).roundedProfile := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((uniform_bound_of_strict_between hM h.to_classWord (roundedProfile_isRounded _)
      (f_box_h_scale_eq_principal (.const l)) (ae_strict_between_const hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have hLe3 : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (BoundedProfile.const (p := p) l).roundedProfile with hc
  set scaledConst := (BoundedProfile.const (p := p) l).smul p with hLiftMem7
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ scaledConst.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (f_box_h_scale_eq_principal _ μ hμ).1
  have h₁ := (hε (scaledConst.fourth_supplement_of_torsion_coords (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (f_box_h_scale_eq_principal _ μ hμ).1
    rw [sub_apply2, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, smul_apply3, NNReal.coe_mul,
      abs_of_nonneg (by positivity), hLe3]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).le_of_sum_certificate
    (sum_certificate_of_pointwise_add B (ψ := scaledConst) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm)
        (SumProductState.init (oppositePairs_opposite B))
  rw [hLiftMem7, defect_smul, defect_smul, h.defect_init_eq _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [hLe3, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem OffCoordinateLift.norm_sq_le_and_excess_eq_zero :
    norm2 ((B.weight3 (BoundedProfile.const l).roundedProfile).f 0) ^ 2 ≤ pairing2 z₀ ((B.weight3
        (BoundedProfile.const l).roundedProfile).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.defect_rounded_nonneg hM hl hE hcap
  have h₂ := uniform_bound_of_between hM h.to_classWord (roundedProfile_isRounded (.const l)) (ψ :=
      (BoundedProfile.const l).roundedProfile)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (SumProductState.init (oppositePairs_opposite B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.defect_init_eq, pairing4, inner_self] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.excess_nonpos hM hl hE hcap) h₃⟩

end AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
