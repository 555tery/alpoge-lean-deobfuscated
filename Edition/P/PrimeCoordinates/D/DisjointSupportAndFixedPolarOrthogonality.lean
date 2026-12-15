/- Reading edition
Uses square root bounds for sums of disjoint translates to derive vanishing moments and
orthogonality to filtrations generated away from a fixed support.
-/

module

public import P.PrimeCoordinates.S.SignedDigitSplittingAndCancellation
public import P.PrimeCoordinates.F.FiltrationDegreesOnSubmoduleSystems

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace FiniteRankModel

theorem nonpos_of_nat_mul_le_sqrt {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem norm_box_sum_of_orthogonal {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, norm2 (z i) = c)
    (h : ∀ N, pairing2 (boxSum z N) (z N) = 0) (N : ℕ) : norm2 (boxSum z N) = c * √N := by
  have sq : norm2 (boxSum z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [boxSum]
    | succ N ih => rw [boxSum, normOf_box_sq, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (normOf_nonneg _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem IsBoxCone.boxSum {𝒦 : Set X} (h : IsBoxCone 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : boxSum z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]
theorem in_fixed_polar_of_orthogonal_orbit {x : X} (g : ℕ → RenamingGroup) (h : ∀ N, pairing2 (boxSum (fun i =>
    g i • x) N) (g N • x) = 0) : InFixedPolar x := by
  intro p hp
  refine nonpos_of_nat_mul_le_sqrt (D := norm2 p * norm2 x) fun N _ => ?_
  have hn : ∀ i, norm2 (g i • x) = norm2 x := fun i => by rw [norm2, ← action_zero (g i), _root_.dist_smul, norm2]
  have h₁ := sum_inner_le_inner_sum p (fun i => g i • x) N
  have h₂ : ∀ i, pairing2 p (g i • x) = pairing2 x p := fun i => by rw [← hp (g i), inner_smul_smul2, hp, inner_comm]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← norm_box_sum_of_orthogonal (normOf_nonneg x) hn h]
  exact h₁.trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _))

theorem norm_box_sum_swaps_le {I σ J} (h : DisjointSupportSwaps ∅ I σ J) {x : X} (hN : InFixedPolar x) (hx : SupportedOn I x) {N : ℕ}
    (pos : 0 < N) : norm2 (boxSum (fun i => σ i • x) N) ≤ norm2 x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := dist_swap_average_sq_le h (u := x) (by simpa using hx) pos
  rw [support_proj_empty_eq_fixed_proj hx, (fixed_polar_iff_fixed_proj_eq_zero x).1 hN, ← norm2, boxAverage,
      normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (normOf_nonneg _) (mul_nonneg (normOf_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} [Fintype ι]

theorem first_moment_eq_zero_of_fixed_polar {x : W.M.F} (h : InFixedPolar x) : x.mean2 = 0 := by
  have inv : ∀ c, GloballyFixed (Filtration2.const c : W.M.F) := fun c g =>
    Filtration2.map_const2 _ (W.hActDim g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [inner_comm, Filtration2.inner_const_left] at h₁ h₂
  linarith

theorem sum_degree_le_degree_box_sum (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, degree5 (z i) S ≤ degree5 (boxSum z N) S := by
  induction N with
  | zero =>
    have e : degreeIntegrand2 (0 : W.M.F) S = 0 := funext fun a => by
      rw [degreeIntegrand2, Filtration2.zero_step]; split_ifs <;> simp [dim_bot]
    simp [boxSum, degree5, e]
  | succ N ih => rw [Finset.sum_range_succ, boxSum]; linarith [add_degree_le_degree_box (boxSum z N) (z N) S]

theorem degree_smul_map (g : RenamingGroup) (x : W.M.F) (S : W.M.Sub ι) : degree5 (g • x) ((W.act.hom g).app ι S) = degree5 x S := by
  simp only [degree5, degreeIntegrand2, W.smul_eq_actOn, W.actOn_step, ← SubmoduleModel.Hom.app_pow,
      ← SubmoduleModel.Hom.app_inf, W.hActDim]

theorem supported_on_of_adapted {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.Adapted2 I) :
    SupportedOn I (W.F x) := fun g _ hg hd => by
  rw [W.smul_eq_actOn, W.actOn_embed g ⟨I, h⟩, h.move_eq_of_disjoint_support hg hd.symm]

theorem exists_disjoint_support_of_generated {I : Finset CoordSlot} {S : W.M.Sub ι} (hS :
    SubmoduleModel.Generated (disjointGenerators W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : RenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : RenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : RenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : RenamingGroup) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg hIndexJ => congrArg (Filtration2.step · a) (supported_on_of_adapted hx g J hg hIndexJ)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => SubmoduleModel.Hom.app_bot _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [SubmoduleModel.Hom.app_inf, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [SubmoduleModel.Hom.app_sup, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [SubmoduleModel.Hom.mapComm, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [SubmoduleModel.Hom.comapComm, h.2 g J hg hd]⟩

theorem degree_nonpos_of_disjoint_generated {I : Finset CoordSlot} {x : W.M.F} (hN : InFixedPolar x) (hx :
    SupportedOn I x) {S : W.M.Sub ι}
    (hS : SubmoduleModel.Generated (disjointGenerators W I) ι S) : degree5 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := exists_disjoint_support_of_generated hS
  obtain ⟨σ, J, hσ, hIndexJ⟩ := exists_disjoint_support_swaps (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := exists_degree_le_mul_norm S
  refine nonpos_of_nat_mul_le_sqrt (D := C * norm2 x) fun N pos => ?_
  have e : ∀ i, degree5 (σ i • x) S = degree5 x S := fun i => by
    rw [← degree_smul_map (σ i) x S,
      fix (σ i) _ (hσ.swapSupport i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (hIndexJ i).symm⟩)]
  have h₁ := sum_degree_le_degree_box_sum (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (norm_box_sum_swaps_le hσ hN hx pos) hC))

theorem degree_zero_of_disjoint_generated {I : Finset CoordSlot} {x : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x)
    (ind : ∀ U ∈ disjointGenerators W I, pairing2 (Filtration2.indicator2 U) x = 0) {S : W.M.Sub ι} (hS :
        SubmoduleModel.Generated (disjointGenerators W I) ι S) :
    degree5 x S = 0 :=
  degree_zero_of_generated (first_moment_eq_zero_of_fixed_polar hN) (fun _ _ _ h =>
      degree_nonpos_of_disjoint_generated hN hx h) (fun U hU => by rw [degree_eq_gram_indicator, ind U hU]) hS

theorem gram_zero_of_steps_disjoint_generated {I : Finset CoordSlot} {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x)
    (ind : ∀ U ∈ disjointGenerators W I, pairing2 (Filtration2.indicator2 U) x = 0) (hy : StepsDisjointGenerated W I y) :
        pairing2 x y = 0 :=
  gram_zero_of_steps_in_approx_closure (first_moment_eq_zero_of_fixed_polar hN) (fun _ hS =>
      degree_zero_of_disjoint_generated hN hx ind hS) hy

theorem gram_indicator_of_dim_inf_mul {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, size2 (U ⊓ x.step a) = size2 U * size2 (x.step a)) :
    pairing2 (Filtration2.indicator2 U) x = size2 U * x.mean2 := by
  have top : size2 (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.mean2, ← Filtration2.inner_const_left, ← Filtration2.indicator_top,
      Filtration2.inner_indicator_eq_integral, Filtration2.inner_indicator_eq_integral,
    ← integral_const_mul]
  simp only [val_eq_dim, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end AuxiliaryTheory.PrimeCoordinates
