/- Reading edition
Combines measurability of digit fibers, bounded digit boxes and cell comparisons to
establish the asymptotic transport statement relating Witt actions to lifted cells over
large exponents.
-/

import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart2

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate FiniteRankModel SubmoduleModel

namespace asymptoticWittTransportStatement
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteRankModel.{0}
    (PrimeFieldClosure2 p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurable_fst_coord (β : B) : Measurable fun ω : logT B => (ω β).1 := (measurable_pi_apply β).fst

private theorem translate_witt_cell_le_of_inter_subset (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) {E F :
    Set (logT B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.boundedStrip ⊆ F) : X.translateWitt P (X.C.cell E) ≤ X.translateWitt P (X.C.cell F) := by
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have hK := hM.diff P.measurableSet_truncated_strip
  rw [IntervalAction.quotient_image_le_iff, GeometricPoint2.M, GeometricPoint2.baseKernel, ← X.C.cellInter _ _ hE hM,
      ← X.C.cellInter _ _ hF hM,
    ← X.C.cellUnion _ _ (hF.inter hM) hK]
  refine X.C.cell_mono_ae (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.boundedStrip
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def dependencePatternSet (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) : Set (logT B) :=
  {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_fiber (P : Orthogonal2) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (dependencePatternSet p P D H) := by
  have m : Measurable (GeometricPoint2.dependsOn (p := p) P D : logT B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_fst_coord β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def digitBox (P : Orthogonal2) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_fiber_digitBox (P : Orthogonal2) (D : ℕ) {ω : logT B} (hω : ω ∈ P.boundedStrip) :
    ω ∈ dependencePatternSet p P D (digitBox B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have hFloorBounds : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hFst := hω.1 β
    have hx := hω.2 β
    simp only [lowerUnit] at hFst
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hFst.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hFst.2, hx.1]) hq)⟩
  refine ⟨fun β => (GeometricPoint2.dependsOn (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := hFloorBounds β
    rw [Finset.mem_range, GeometricPoint2.dependsOn]
    omega
  · have := hFloorBounds β
    simp only [GeometricPoint2.dependsOn]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem dependsOn_eq_imp (P : Orthogonal2) (D : ℕ) {ω : logT B} {β : B} {h : ℕ} (e :
    GeometricPoint2.dependsOn (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [GeometricPoint2.dependsOn, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', Orthogonal2.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem nat_le_relativeDimensionGain_mul (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [AuxiliaryEstimate.relativeDimensionGain, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem depends_on_of_le_pow (P : Orthogonal2) {D s : ℕ} (hs : s ≤ p ^ D) {ω : logT B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : GeometricPoint2.dependsOn (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D := by
    simpa using nat_le_relativeDimensionGain_mul (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : AuxiliaryEstimate.relativeDimensionGain p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [AuxiliaryEstimate.relativeDimensionGain, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (dependsOn_eq_imp P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c s : ℕ} {w : IntervalDimensionModel M j c} {η :
    ℝ} (g : GradedRepresentationLift w s η)
omit [Fintype B] in
private theorem lift_monotone2 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot2 : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (L := g.N.Sub Unit) ((g.upperBound5 ⊥).trans_eq (by rw [dim_bot, mul_zero]))
end Lift

private theorem dim_translateWitt_le_one (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2) (S : Ω.Sub Unit) :
    size2 (X.translateWitt P S) ≤ 1 := by
  have top : size2 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUniv, ← val_eq_dim, X.C.valCell _ .univ, X.law, probReal_univ]
  have h₁ : size2 (S ⊓ X.M P) ≤ size2 (⊤ : Ω.Sub Unit) := dim_strictMono.monotone le_top
  have h₂ : 0 ≤ size2 (S ⊓ X.baseKernel P) := ENNReal.toReal_nonneg
  rw [IntervalAction.val_subquotientMap]
  linarith

private theorem sum_first_coords (T : Finset B) (ω : logT B) : ratio_scalar_descends (ratIndicator T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [AuxiliaryEstimate.ratio_scalar_descends, AuxiliaryEstimate.ratIndicator, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : GeometricPoint2 p Ω j κ} {P : Orthogonal2} {D c s : ℕ} {η : ℝ} {w : IntervalDimensionModel
    (X.SquareMatrix P) j (c + 1)} (g : GradedRepresentationLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub2 H = X.translateWitt P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_strip_inter_near (d : B → ℕ) :
    MeasurableSet (P.boundedStrip ∩ {ω : logT B | ∀ β, |P.y ω β - AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2}) := by
  refine P.measurableSet_truncated_strip.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs measurable_const

include hw
private theorem sub_le_translate_witt_of_fiber_inter_subset {H : Set (B → ℕ)} {F : Set (logT B)} (hF : MeasurableSet F)
    (h : dependencePatternSet p P D H ∩ P.boundedStrip ⊆ F) : w.G.sub2 H ≤ X.translateWitt P (X.C.cell F) :=
  (hw H).trans_le (translate_witt_cell_le_of_inter_subset X P (measurableSet_fiber P D H) hF h)

private theorem le_lift_strip_cell (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub2 {d} ≤ g.lift (X.translateWitt P (X.C.cell (P.boundedStrip ∩ {ω | ∀ β,
        |P.y ω β - AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2}))) := by
  refine (g.graded_piece_le_lift d).trans (lift_monotone2 g (sub_le_translate_witt_of_fiber_inter_subset hw
      (measurableSet_strip_inter_near d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => depends_on_of_le_pow P hs (e β) (hh β)⟩

private theorem lift_cell_le_sub2 (hs : s ≤ p ^ D) (E : Set (logT B)) (hE : MeasurableSet E) : g.lift (X.translateWitt P (X.C.cell E)) ≤
    g.a.G.sub2 {d | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, |P.y ω β - AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2} := by
  have cover : X.translateWitt P (X.C.cell E) ≤ w.G.sub2 {h | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β,
      GeometricPoint2.dependsOn (p := p) P D ω β = h β} := by
    rw [hw]
    refine translate_witt_cell_le_of_inter_subset X P hE (measurableSet_fiber (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := mem_fiber_digitBox (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (lift_monotone2 g cover).trans ((g.lift_graded_le _).trans (g.a.G.sub_mono_on_support ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => depends_on_of_le_pow P hs (e β) (hd β)⟩

private theorem relativeDimensionGain_le_of_ne_zero (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    AuxiliaryEstimate.relativeDimensionGain p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.boundedStrip ∩ {ω : logT B | ∀ β, |P.y ω β - AuxiliaryEstimate.relativeDimensionGain p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, hOtherMem⟩ => ?_
    have h₁ := (abs_le.1 (hOtherMem β)).1
    have h₂ := (hω.1 β).1
    simp only [Orthogonal2.y, lowerUnit] at h₁ h₂
    linarith [(hω.2 β).2]
  have := le_lift_strip_cell g hw hs d
  rw [empty, X.C.cell_empty, GeometricPoint2.translateWitt, interval_map_bot, lift_bot2 g, le_bot_iff,
      AuxiliaryEstimate.respectsWeights.sub2, AuxiliaryEstimate.respectsWeights.setProj_singleton,
    EndomorphismTheory.endoMap_top_eq_bot_iff] at this
  exact hd this

private theorem pointPower_le_lift_cell (u : ApproximateWittAction X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.translateWitt P S).mapEnd (w.U ξ).1 = X.translateWitt P (S.mapEnd (u.U ξ).1))
    (x : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (ratIndicator T) 0 a).mapEnd (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AuxiliaryEstimate.relativeDimensionGain p j D d β)) :
    (g.a.G.sub2 {d}).mapEnd (evaluate2 g.a.T x) ≤ g.lift (X.translateWitt P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.admissibleRegion : Set (logT B)) := P.measurableSet_lower_region
  have hL : MeasurableSet {ω : logT B | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω} :=
    measurableSet_le measurable_const (measurable_weightedSum _ _)
  have cover : w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.translateWitt P (X.M P ⊓ X.Y 0 (ratIndicator T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (ratIndicator T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.admissibleRegion ∩ {ω | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω}) := by
      rw [X.zero_eq_cell]
      exact (X.C.cellInter _ _ hM hL).symm
    rw [cut]
    refine sub_le_translate_witt_of_fiber_inter_subset hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - AuxiliaryEstimate.relativeDimensionGain p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (dependsOn_eq_imp P D (e β))).2
      have h₂ := nat_le_relativeDimensionGain_mul (j := j) D (hh β)
      have h₃ : P.y ω β ≤ AuxiliaryEstimate.relativeDimensionGain p j D d β + 1 :=
          le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [Orthogonal2.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sum_first_coords]
    linarith
  refine (g.move _ d).trans (lift_monotone2 g ((EndomorphismTheory.map_end_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (intervalMap _ Unit).mono ((EndomorphismTheory.map_end_mono _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem integerPoint_le_lift_cell (u : ApproximateWittAction X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.translateWitt P S).mapEnd (w.U ξ).1 = X.translateWitt P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 -
        AuxiliaryEstimate.relativeDimensionGain p j D d β)) :
    (g.a.G.sub2 {d}).mapEnd (evaluate2 g.a.T (WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)) ≤
        g.lift (X.translateWitt P (X.Y z (ratIndicator T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (ratIndicator ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [ratIndicator], X.zero_eq_cell, ← X.C.cellUniv]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sum_first_coords] using ha)
    rw [this, GeometricPoint2.translateWitt, interval_map_top, g.lift_top]
    exact le_top
  exact pointPower_le_lift_cell g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end asymptoticWittTransportStatement

open asymptoticWittTransportStatement in
theorem asymptotic_witt_transport : asymptoticWittTransportStatement := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.hundred_le_lam])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := exists_uniform_interval_model_bound (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D hDLarge hComputable5 u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := nonempty_interval_dimension_model u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.translateWitt P S)
    mono := (lift_monotone2 g).comp (intervalMap (X.baseKernel_le_main P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, GeometricPoint2.translateWitt, quotient_inf_of_le _ ((Sub.pow_unit _).trans_le h)]
    liftEq S := congrArg g.lift (IntervalAction.interval_map_inf_sup_eq _ S)
    lift_top := by rw [GeometricPoint2.translateWitt, interval_map_top, g.lift_top]
    lowerBound5 S := (IntervalAction.val_subquotientMap _ S).ge.trans (g.lowerBound5 _)
    upperBound5 S := by
      rw [← IntervalAction.val_subquotientMap (X.baseKernel_le_main P)]
      refine (g.upperBound5 _).trans ?_
      nlinarith [dim_translateWitt_le_one X P S]
    top := relativeDimensionGain_le_of_ne_zero g hw (hDLarge.trans pow)
    singleton_le_lift_cell := le_lift_strip_cell g hw (hDLarge.trans pow)
    lift_cell_le_sub := lift_cell_le_sub2 g hw (hDLarge.trans pow)
    move := integerPoint_le_lift_cell g hw u (hComputable5.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact pointPower_le_lift_cell g hw u (hComputable5.trans pow) hU x hT hY d a ha

end ArithmeticCore.NumberFields
