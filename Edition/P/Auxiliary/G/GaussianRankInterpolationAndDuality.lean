/- Reading edition
Defines tagged matrix ranks with exponential scaling, log-convexity, and Gaussian pair
values, then derives interpolation and opposite-shift inequalities in their lattice
representations.
-/

module

public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
import P.Auxiliary.M.MeasuredRealizationIdentities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure IsGaussianRank (r : TaggedMatrixRank E E) : Prop where
  symmetry2 : r.IsEigen
  extra_column : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ compositeMap : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • compositeMap, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨compositeMap, β'⟩ a) m : ℝ) ^ θ
  extra_row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.one2 ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace IsGaussianRank
variable {r : TaggedMatrixRank E E} (h : IsGaussianRank r) (ρ : RankRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem reflect2 : IsGaussianRank r.reflect2 where
  symmetry2 := h.symmetry2.reflect2
  extra_column b a m ξ compositeMap β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.neg2 ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.neg2 (Tag.neg2 ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.extra_row (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose ξ compositeMap (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [OrderedMatrixRank.dual_rank_apply, e]
    exact this
  extra_row b a m ξ compositeMap β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.neg2 ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.neg2 (Tag.neg2 ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.extra_column (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose ξ compositeMap (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [OrderedMatrixRank.dual_rank_apply, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, OrderedMatrixRank.one2, OrderedMatrixRank.dual_rank_apply, Matrix.transpose_one]
    simp only [OrderedMatrixRank.one2, Function.comp_def, Tag.neg2, neg_zero]

theorem one_eq_exp (ξ ζ : E) (c d : ℝ) : r.one2 ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.symmetry2.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.symmetry2.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [OrderedMatrixRank.one2, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem U_interpolate_le_sup (ξ compositeMap : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • compositeMap, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨compositeMap, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨compositeMap, c'⟩]
  have hN : r.onesRank b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.onesRank b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.onesRank b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.extra_column b a (fun _ _ => 1) ξ compositeMap c c' θ hθ
  rw [LatticeInterpolation.rank_repeat_column ρ, LatticeInterpolation.rank_repeat_column ρ,
      ← Real.rpow_add' (LatticeInterpolation.rank_nonneg3 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_high_low_eq_ofReal, ← ρ.rel_high_low_eq_ofReal, LatticeInterpolation.high_option] at hrel
  rw [← LatticeInterpolation.high_pair]
  exact (LatticeInterpolation.unitRelativeMeasure ρ.M).le_sup_of_rel_sup_le hrel ((ρ.rel_high_low_eq_ofReal _
      _).trans_ne ENNReal.ofReal_ne_top)

theorem inf_le_K_interpolate (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.onesRank (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.onesRank (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.onesRank (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.extra_row b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [LatticeInterpolation.rank_repeat_row ρ, LatticeInterpolation.rank_repeat_row ρ,
      ← Real.rpow_add' (LatticeInterpolation.rank_nonneg3 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_high_low_eq_ofReal, ← ρ.rel_high_low_eq_ofReal, LatticeInterpolation.low_option] at hrel
  rw [← LatticeInterpolation.low_pair]
  exact (LatticeInterpolation.unitRelativeMeasure ρ.M).dualValuation.le_sup_of_rel_sup_le (A := OrderDual.toDual _) (B :=
      OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.rel_high_low_eq_ofReal a b).trans_ne ENNReal.ofReal_ne_top)

private def gaussianLattice : LatticeInterpolation.TaggedLatticeModel E (ρ.Sub Unit) where
  __ := LatticeInterpolation.unitRelativeMeasure ρ.M
  U := ρ.U
  K := ρ.K
  monoLeft := ρ.monoLeft
  monoRight := ρ.monoRight
  pair ξ ζ c d := (ρ.rel_U_K_eq_one _ _).trans (by rw [h.one_eq_exp])
  U_interpolate_le_sup ξ compositeMap c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.U_interpolate_le_sup ρ ξ compositeMap c c' hθ b
  inf_le_K_interpolate ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.inf_le_K_interpolate ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := LatticeInterpolation.rel_high_shift h.symmetry2 ρ c (fun _ : Unit => u) b
    simp only [RankRealization.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    LatticeInterpolation.rel_inf_sup_eq_of_row_le (LatticeInterpolation.pull_shift_both_N h.symmetry2 c) ρ
        (ρ.pull (LatticeInterpolation.tagShiftOrderHom E c) (LatticeInterpolation.tagShiftOrderHom E c)) u₀ u₁ u k b i hi

private def dualGaussianLattice : LatticeInterpolation.TaggedLatticeModel E (ρ.Sub Unit)ᵒᵈ where
  __ := (LatticeInterpolation.unitRelativeMeasure ρ.M).dualValuation
  U t := OrderDual.toDual (ρ.K t.neg2)
  K t := OrderDual.toDual (ρ.U t.neg2)
  monoLeft _ _ h := ρ.monoRight ⟨h.1.symm, neg_le_neg h.2⟩
  monoRight _ _ h := ρ.monoLeft ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_U_K_eq_one _ _).trans (by rw [Tag.neg2, Tag.neg2, h.one_eq_exp, norm_sub_rev]; congr 2; ring)
  U_interpolate_le_sup ξ compositeMap c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.inf_le_K_interpolate ρ ξ compositeMap (-c) (-c') hθ (Tag.neg2 ∘ b)).trans (ρ.monoRight
        ⟨rfl, by simp only [Tag.neg2]; linarith⟩)
  inf_le_K_interpolate ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.U_interpolate_le_sup ρ ζ ζ' (-d) (-d') hθ (Tag.neg2 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := LatticeInterpolation.rel_low_shift h.symmetry2 ρ (-c) (Tag.neg2 ∘ b) (fun _ : Unit => u.neg2)
    simp only [RankRealization.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
        ← LatticeInterpolation.neg_up_eq_up_neg] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := LatticeInterpolation.rel_sup_inf_eq_of_column_le (LatticeInterpolation.pull_shift_both_N h.symmetry2
        (-c)) ρ (ρ.pull (LatticeInterpolation.tagShiftOrderHom E (-c)) (LatticeInterpolation.tagShiftOrderHom E (-c)))
      u₀.neg2 u₁.neg2 u.neg2 k.neg2 (Tag.neg2 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, LatticeInterpolation.neg_up_eq_up_neg]
    exact this

theorem tendsto_rel_interpolation (ξ compositeMap : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨compositeMap, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨compositeMap, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • compositeMap, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.gaussianLattice ρ).interpolation_rel_tendsto_zero ξ compositeMap c c' hθ ⟨_, _, b, rfl⟩

theorem U_le_sup_opposite_shifts (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.gaussianLattice ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem inf_opposite_shifts_le_K (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : LatticeInterpolation.IsFiniteInf (h.dualGaussianLattice ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.neg2 ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.dualGaussianLattice ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end IsGaussianRank
end AuxiliaryTheory.PlanarValuation
