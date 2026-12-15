/- Reading edition
Shows that for all large D an approximate lift yields a coarse graded lift, using floor
digit vectors, measurability of digit match sets and comparisons between projections and
translated cells.
-/

import P.PrimeSelection.U.UniformLengthBoundAssembly
import P.CoordinateModels.G.GaussianIntervalGradingAndLift
import P.CoordinateModels.A.ActionOnSubquotientIntervals
import P.Auxiliary.E.EndomorphismGraphsAndRankCompleteness
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
import P.Auxiliary.T.TransfersChainsAndIntervalQuotients

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}

private theorem cell_mono3 (X : GeometricPoint2 p Ω j κ) {E F : Set (logT B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.cell_mono_ae hE hF h.eventuallyLE

private theorem translate_witt_cell_mono_on_strip (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) {E F :
    Set (logT B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.boundedStrip ⊆ F) : X.translateWitt P (X.C.cell E) ≤ X.translateWitt P (X.C.cell F) := by
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have hK := hM.diff P.measurableSet_truncated_strip
  rw [IntervalAction.quotient_image_le_iff, GeometricPoint2.M, GeometricPoint2.baseKernel, ← X.C.cellInter _ _ hE hM,
    ← X.C.cellInter _ _ hF hM, ← X.C.cellUnion _ _ (hF.inter hM) hK]
  refine cell_mono3 X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.boundedStrip
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_digit_match [Finite B] (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : logT B | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β} := by
  have m : Measurable (GeometricPoint2.dependsOn (p := p) P D : logT B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exists_digit_vector (P : Orthogonal2) (D : ℕ) {ω : logT B} (hω : ω ∈ P.boundedStrip) :
    ∃ h : B → ℕ, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (GeometricPoint2.dependsOn (p := p) P D ω β).toNat, fun β => ?_⟩
  have hFst := hω.1 β
  have hx := hω.2 β
  simp only [lowerUnit] at hFst
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hFst.2, hx.1]) hq)
  simp only [GeometricPoint2.dependsOn]
  omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem abs_scaled_digit_lt_one (P : Orthogonal2) (D : ℕ) {ω : logT B} {β : B} {h : ℕ}
    (e : GeometricPoint2.dependsOn (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [GeometricPoint2.dependsOn, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', Orthogonal2.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem digit_le_gain_scaled (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [CoordinateModels.AuxiliaryEstimate.relativeDimensionGain, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem digit_gain_close (P : Orthogonal2) {D s : ℕ} (hs : s ≤ p ^ D) {ω : logT B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : GeometricPoint2.dependsOn (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D + s :=
    digit_le_gain_scaled D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [CoordinateModels.AuxiliaryEstimate.relativeDimensionGain, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (abs_scaled_digit_lt_one P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

namespace ApproxGradedLift
variable {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c s : ℕ} {w : IntervalDimensionModel M j c} {η :
    ℝ} (g : ApproxGradedLift w s η)

omit [Fintype B] in
private theorem lift_monotone : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot2 : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [dim_bot, mul_zero]))
end ApproxGradedLift

private theorem dim_translate_le_one (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) (S : Ω.Sub Unit) :
    size2 (X.translateWitt P S) ≤ 1 := by
  have top : size2 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUniv, ← val_eq_dim, X.C.valCell _ .univ, X.law, probReal_univ]
  have h₁ : size2 (S ⊓ X.M P) ≤ size2 (⊤ : Ω.Sub Unit) := dim_strictMono.monotone le_top
  have h₂ : 0 ≤ size2 (S ⊓ X.baseKernel P) := ENNReal.toReal_nonneg
  rw [IntervalAction.val_subquotientMap]
  linarith

private theorem ratio_indicator_eq_sum (T : Finset B) (ω : logT B) : ratio_scalar_descends (ratIndicator T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [ratio_scalar_descends, ratIndicator, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Module
variable {X : GeometricPoint2 p Ω j κ} {P : Orthogonal2} {D c s : ℕ} {η : ℝ} {w : IntervalDimensionModel (X.SquareMatrix P) j (c + 1)}
  (g : ApproxGradedLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub2 H = X.translateWitt P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurable_set_strip_inter_coord_box [Finite B] (d : B → ℕ) :
    MeasurableSet (P.boundedStrip ∩ {ω : logT B | ∀ β,
        |P.y ω β - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.measurableSet_truncated_strip.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs
      measurable_const

include hw

private theorem cell_le_of_digit_subset {H : Set (B → ℕ)} {F : Set (logT B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β} ∩ P.boundedStrip ⊆ F) :
    w.G.sub2 H ≤ X.translateWitt P (X.C.cell F) :=
  (hw H).trans_le (translate_witt_cell_mono_on_strip X P (measurableSet_digit_match P D H) hF h)

private theorem proj_le_lift_cell (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub2 {d} ≤
      g.lift (X.translateWitt P (X.C.cell
        (P.boundedStrip ∩ {ω | ∀ β, |P.y ω β - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.lift_monotone (cell_le_of_digit_subset hw (measurable_set_strip_inter_coord_box d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => digit_gain_close P hs (e β) (hh β)⟩

private theorem lift_cell_le_proj (hs : s ≤ p ^ D) (E : Set (logT B)) (hE : MeasurableSet E) :
    g.lift (X.translateWitt P (X.C.cell E)) ≤
      g.a.G.sub2 {d | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, |P.y ω β - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain
          p j D d β| ≤ 2} := by
  have cover : X.translateWitt P (X.C.cell E) ≤
      w.G.sub2 {h | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β} := by
    rw [hw]
    refine translate_witt_cell_mono_on_strip X P hE (measurableSet_digit_match P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := exists_digit_vector (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.lift_monotone cover).trans ((g.lift_le _).trans (g.a.G.sub_mono_on_support ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => digit_gain_close P hs (e β) (hd β)⟩

private theorem gain_le_of_proj_ne_zero (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.boundedStrip ∩ {ω : logT B | ∀ β, |P.y ω β - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain
      p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, hOtherMem⟩ => ?_
    have h₁ := (abs_le.1 (hOtherMem β)).1
    have h₂ := (hω.1 β).1
    simp only [Orthogonal2.y, lowerUnit] at h₁ h₂
    linarith [(hω.2 β).2]
  have := proj_le_lift_cell g hw hs d
  rw [empty, X.C.cell_empty, GeometricPoint2.translateWitt, interval_map_bot, ApproxGradedLift.lift_bot2,
      le_bot_iff, respectsWeights.sub2,
    respectsWeights.setProj_singleton, EndomorphismTheory.endoMap_top_eq_bot_iff] at this
  exact hd this

private theorem point_image_le_lift_translate (u : ApproximateWittAction X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.translateWitt P S).mapEnd (w.U ξ).1 = X.translateWitt P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β)) :
    (g.a.G.sub2 {d}).mapEnd (evaluate2 g.a.T (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)) ≤
      g.lift (X.translateWitt P (X.Y z (ratIndicator T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (ratIndicator ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [ratIndicator], X.zero_eq_cell, ← X.C.cellUniv]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [ratio_indicator_eq_sum] using ha)
    rw [this, GeometricPoint2.translateWitt, interval_map_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have hL : MeasurableSet {ω : logT B | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω} :=
    measurableSet_le measurable_const (measurable_weightedSum _ _)
  have cover : w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      X.translateWitt P (X.M P ⊓ X.Y 0 (ratIndicator T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (ratIndicator T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.admissibleRegion ∩ {ω | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω}) := by
      rw [X.zero_eq_cell]
      exact (X.C.cellInter _ _ hM hL).symm
    rw [cut]
    refine cell_le_of_digit_subset hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (abs_scaled_digit_lt_one P D (e β))).2
      have h₂ : (h β : ℝ) ≤ CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D + s :=
        digit_le_gain_scaled D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [Orthogonal2.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, ratio_indicator_eq_sum]
    linarith
  refine (g.move _ d).trans (g.lift_monotone ((EndomorphismTheory.map_end_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (intervalMap _ Unit).mono
    ((EndomorphismTheory.map_end_mono _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

theorem assembleApproximateLifts : approxToCoarseLift := by
  intro hExists trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := hExists p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := nonempty_interval_dimension_model u P
  obtain ⟨g⟩ := hs _ w
  have blockOfSubmodules := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.translateWitt P S)
      mono := g.lift_monotone.comp (intervalMap (X.baseKernel_le_main P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, GeometricPoint2.translateWitt, quotient_inf_of_le _ ((Sub.pow_unit _).trans_le h)]
      liftEq S := congrArg g.lift (IntervalAction.interval_map_inf_sup_eq _ S)
      length S := by
        rw [← IntervalAction.val_subquotientMap (X.baseKernel_le_main P)]
        have h₁ := g.length (X.translateWitt P S)
        have h₂ := dim_translate_le_one X P S
        have h₃ : 0 ≤ size2 (X.translateWitt P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      blockOfSubmodules S hS := g.blockOfSubmodules _ (blockOfSubmodules S hS)
      top := gain_le_of_proj_ne_zero g hw hs0
      le_lift := proj_le_lift_cell g hw hs0
      lift_le := lift_cell_le_proj g hw hs0 }
    move := point_image_le_lift_translate g hw u hs1 hc hU }⟩

end ArithmeticCore.PrimeBounds
