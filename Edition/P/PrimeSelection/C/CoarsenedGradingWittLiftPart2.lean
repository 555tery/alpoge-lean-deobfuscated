/- Reading edition
Coarsens a grading by dividing indices by p^D, checks the coarsened grading respects
projections and shifts, and uses it with graded piece vanishing to build lifted Witt data
from coarse lifts.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2
import P.CoordinateModels.G.GaloisImageLiftExistence
import P.CoordinateModels.P.PolynomialEvaluationInCommutingAlgebras
import P.CoordinateModels.P.ProjectorFamilyTransport

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 logT ratIndicator respectsWeights
    GradedWittRepresentation GeometricPoint2 Orthogonal2 evaluate2 coordLevel)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.CommutingPolynomialEvaluation
    (set_proj_empty set_proj_mul_set_proj_of_maps_to set_proj_mul_eq_zero_of_maps_out
  eq_zero_of_mul_proj_eq_zero map_sub_le_of_maps_to transporterSpace graded_pieces_commute weighted_degree_eq_of_single_eq)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial integerWittPoint
    dualIndexWeight affineHeight2 indicatorWeight2 Lift gradedPiece scaledGradedPiece slotDegree val)

section Basis3
variable {K : Type} [Field K] {N : FiniteRankModel.{0} K} {B : Type}

private def coarsenIndex (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem coarsenIndex_add_pow_smul {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    coarsenIndex p D (d + p ^ D • s) = coarsenIndex p D d + s :=
  funext fun β => by
    simp only [coarsenIndex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem mapDomain_sum_indicator (p : ℕ) (G : respectsWeights N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (coarsenIndex p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.prob (coarsenIndex p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem finsupp_sum_singleton_indicator {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem mapDomain_coarsen_apply (p : ℕ) (G : respectsWeights N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (coarsenIndex p D) G.π t = G.prob (coarsenIndex p D ⁻¹' {t}) := by
  rw [← mapDomain_sum_indicator]
  classical
  convert (finsupp_sum_singleton_indicator _ t).symm

private def coarsenGrading (p : ℕ) (G : respectsWeights N (B → ℕ)) (D : ℕ) : respectsWeights N (B → ℕ) where
  π := Finsupp.mapDomain (coarsenIndex p D) G.π
  idem t := by rw [mapDomain_coarsen_apply, G.setProj_mul_setProj, Set.inter_self]
  trace_zero_on_real_span t t' h := by
    rw [mapDomain_coarsen_apply, mapDomain_coarsen_apply, G.setProj_mul_setProj, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      set_proj_empty]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem coarsenGrading_proj (p : ℕ) (G : respectsWeights N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (coarsenGrading p G D).π t = G.prob (coarsenIndex p D ⁻¹' {t}) :=
  mapDomain_coarsen_apply p G D t

private theorem coarsenGrading_sub (p : ℕ) (G : respectsWeights N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (coarsenGrading p G D).sub2 H = G.sub2 (coarsenIndex p D ⁻¹' H) := by
  change Sub.mapEnd ((coarsenGrading p G D).prob H) ⊤ = Sub.mapEnd (G.prob _) ⊤
  rw [← mapDomain_sum_indicator]
  rfl

private theorem proj_image_le_of_respects {ι : Type} {G : respectsWeights N ι} {S : N.Sub Unit} (h : G.weightedCoeffBound S)
    (s : Set ι) : S.mapEnd (G.prob s) ≤ S := by
  classical
  unfold respectsWeights.prob Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g S).trans (sup_le hf hg))
    ((Sub.mapEnd_zero S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.mapEnd_zero S).trans_le bot_le

private theorem coarsen_respects {p D : ℕ} {G : respectsWeights N (B → ℕ)} {S : N.Sub Unit} (h : G.weightedCoeffBound S) :
    (coarsenGrading p G D).weightedCoeffBound S :=
  fun t => by rw [coarsenGrading_proj]; exact proj_image_le_of_respects h _

private theorem coarsen_shift_commute {p : ℕ} (hp : 0 < p) {G : respectsWeights N (B → ℕ)} {D : ℕ} {f :
    N.toSubmoduleModel.endomorphismAlgebra}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (coarsenGrading p G D).π t = (coarsenGrading p G D).π (t + s) * f := by
  rw [coarsenGrading_proj, coarsenGrading_proj]
  set A := coarsenIndex p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ coarsenIndex p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, coarsenIndex_add_pow_smul hp]
    exact add_left_inj s
  have split : G.prob A + G.prob Aᶜ = 1 := by
    rw [← G.setProj_union_of_disjoint disjoint_compl_right, Set.union_compl_self, G.setProj_univ]
  calc f * G.prob A = G.prob (coarsenIndex p D ⁻¹' {t + s}) * f * G.prob A :=
        (set_proj_mul_set_proj_of_maps_to G h fun d hd => (mem d).2 hd).symm
    _ = G.prob (coarsenIndex p D ⁻¹' {t + s}) * f * (G.prob A + G.prob Aᶜ) := by
        rw [mul_add, set_proj_mul_eq_zero_of_maps_out (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end Basis3

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem scaledCoord_coarsen_bounds (D : ℕ) (d : CoordIndex dep → ℕ) (β : CoordIndex dep) :
    scaledCoord2 p (coarsenIndex p D d) β ≤ CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D d β ∧
      CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D d β ≤ scaledCoord2 p (coarsenIndex p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have hPPowPos : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [CoordinateModels.AuxiliaryEstimate.relativeDimensionGain, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one hPPowPos).2 hk
  simp only [scaledCoord2, coarsenIndex]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo hPPowPos.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi hPPowPos.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem abs_sub_scaledCoord_le {D : ℕ} {d : CoordIndex dep → ℕ} {β : CoordIndex dep} {y r : ℝ}
    (h : |y - CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D d β| ≤ r) :
    |y - scaledCoord2 p (coarsenIndex p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := scaledCoord_coarsen_bounds (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem relGain_add_le {D : ℕ} {d w : CoordIndex dep → ℕ} {β : CoordIndex dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D (d + w) β ≤
      CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D (d + w) β =
      CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [CoordinateModels.AuxiliaryEstimate.relativeDimensionGain, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measurable_set_coord_box (P : Orthogonal2) (a : CoordIndex dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : logT (CoordIndex dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs) measurable_const

variable {N : FiniteRankModel.{0} (PrimeFieldClosure2 p)}

omit [Finite ι] in
private theorem gradedPiece_mono {E : Type} [Ring E] [Algebra (PrimeFieldClosure2 p) E] {C : CoordIndex dep → ℕ}
    {t : WittMultiIndex C →₀ E} {Q Q' : (CoordIndex dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    gradedPiece p (PrimeFieldClosure2 p) t Q ≤ gradedPiece p (PrimeFieldClosure2 p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem scaledPiece_shift_commute (a : GradedWittRepresentation N (coordLevel dep)) {D : ℕ} {s :
    WittMultiIndex dep} {f : N.toSubmoduleModel.endomorphismAlgebra}
    (h : f ∈ scaledGradedPiece p (PrimeFieldClosure2 p) D a.T s) (d : CoordIndex dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show slotDegree p I = p ^ D • (s : CoordIndex dep → ℕ) from funext hI]
    exact a.shiftDegree I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem gradedPiece_image_le (a : GradedWittRepresentation N (coordLevel dep)) {Q : (CoordIndex dep → ℕ) → Prop}
    {f : N.toSubmoduleModel.endomorphismAlgebra} (h : f ∈ gradedPiece p (PrimeFieldClosure2 p) a.T Q) (H : Set (CoordIndex dep → ℕ)) :
    (a.G.sub2 H).mapEnd f ≤ a.G.sub2 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := transporterSpace _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact map_sub_le_of_maps_to _ (a.shiftDegree I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem gradedPiece_eq_zero (a : GradedWittRepresentation N (coordLevel dep)) {Q : (CoordIndex dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.toSubmoduleModel.endomorphismAlgebra} (h : f ∈ gradedPiece p
        (PrimeFieldClosure2 p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (PrimeFieldClosure2 p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (PrimeFieldClosure2 p)).2
    (eq_zero_of_mul_proj_eq_zero a.G fun d => by rw [a.shiftDegree, hQ d _ hI, zero_mul])

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} {X : GeometricPoint2 p Ω (coordLevel dep) κ}
    {P : Orthogonal2} {D : ℕ} {η : ℝ}

private theorem tensor_vanishes_high_degree (g : CoarseGradedLift X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : WittMultiIndex (AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.slotLengths (coordLevel dep))) (β : CoordIndex dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ slotDegree p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine eq_zero_of_mul_proj_eq_zero g.a.G fun d => ?_
  have zero : g.a.G.π (d + slotDegree p I) = 0 := by
    by_contra hNonzero
    have top := g.L.top _ hNonzero β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + slotDegree p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [CoordinateModels.AuxiliaryEstimate.relativeDimensionGain, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.shiftDegree, zero, zero_mul]

private theorem high_weight_piece_zero (g : CoarseGradedLift X P D η)
    (hp : Fintype.card (CoordIndex dep) * (P.R + P.Δ + 2) < p) {f : g.N.toSubmoduleModel.endomorphismAlgebra}
    (h : f ∈ gradedPiece p (PrimeFieldClosure2 p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine gradedPiece_eq_zero g.a (fun d w hw => ?_) h
  by_contra hNonzero
  have up : ∑ β, CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D (d + w) β ≤
      Fintype.card (CoordIndex dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D (d + w) β ≤ ∑ _β :
        CoordIndex dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ hNonzero β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, CoordinateModels.AuxiliaryEstimate.relativeDimensionGain p (coordLevel dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def coarsenStripLift (g : CoarseGradedLift X P D η) :
    StripLift X P η (coarsenGrading p g.a.G D) (scaledCoord2 p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  liftEq := g.L.liftEq
  length := g.L.length
  blockOfSubmodules S h := coarsen_respects (g.L.blockOfSubmodules S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(scaledCoord_coarsen_bounds (p := p) D d β).1]
  le_lift t := by
    rw [coarsenGrading_sub]
    refine g.a.G.scheme_sub_le_sum_pair fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.cell_mono_ae
      (P.measurableSet_truncated_strip.inter (measurable_set_coord_box P _ _))
      (P.measurableSet_truncated_strip.inter (measurable_set_coord_box P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : coarsenIndex p D d = t := hd
    rw [← e]
    linarith [abs_sub_scaledCoord_le (p := p) (hy β)]
  lift_le E hE := by
    rw [coarsenGrading_sub]
    refine (g.L.lift_le E hE).trans (g.a.G.sub_mono_on_support fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [abs_sub_scaledCoord_le (p := p) (hy β)]

private theorem point_image_le_lift (g : CoarseGradedLift X P D η) (z : CoordIndex dep → ℤ) (T : Finset (CoordIndex dep))
    {J : g.N.toSubmoduleModel.endomorphismAlgebra}
    (hIndexJ : J ∈ gradedPiece p (PrimeFieldClosure2 p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : CoordIndex dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - scaledCoord2 p t β)) :
    ((coarsenGrading p g.a.G D).sub2 {t}).mapEnd (evaluate2 g.a.T (integerWittPoint p (PrimeFieldClosure2 p) z) * J) ≤
      g.L.lift (X.Y z (ratIndicator T) 0 c) := by
  rw [coarsenGrading_sub, Sub.mapEnd_mul]
  refine ((Sub.gc_mapEnd_comapEnd _).monotone_l (gradedPiece_image_le g.a hIndexJ _)).trans
    (g.a.G.endoMap_sub_le_sup fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : coarsenIndex p D d = t := hd
  have h₁ := relGain_add_le (p := p) (d := d) (hw β hβ)
  have h₂ := (scaledCoord_coarsen_bounds (p := p) D d β).2
  rw [← e]
  linarith

private theorem weight_eq_sum_support {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem support_level_of_height_lt {β : CoordIndex dep} {s : WittMultiIndex dep}
    (hIndexWeightEq : ∀ l, dualIndexWeight p (indicatorWeight2 {l}) s = dualIndexWeight p (indicatorWeight2 {l}) (Finsupp.single β 1))
    (hHeight3 : affineHeight2 p (Finsupp.single β 1) < affineHeight2 p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualIndexWeight p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : CoordIndex dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ indicatorWeight2 {l} l' := fun l l' => by
    simp only [indicatorWeight2]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (indicatorWeight2 {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      indicatorWeight2 {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := hIndexWeightEq l
    rwa [dualIndexWeight, dualIndexWeight, single, weight_eq_sum_support] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [affineHeight2, affineHeight2, single, weight_eq_sum_support] at hHeight3
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have hSupportFirstEq : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra hNonzero
    have h := deg γ.1.1
    have zero : indicatorWeight2 {γ.1.1} β.1.1 = 0 := by simp [indicatorWeight2, Ne.symm hNonzero]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (indicatorWeight2 {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (indicatorWeight2 {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [indicatorWeight2, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨hSupportFirstEq γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : CoordIndex dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (indicatorWeight2 {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : indicatorWeight2 {β.1.1} γ'.1.1 = 1 := by simp [indicatorWeight2, hSupportFirstEq γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : indicatorWeight2 {β.1.1} β.1.1 = 1 := by simp [indicatorWeight2]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have hInvPowLeF : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have hFEqInvPow : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, hFEqInvPow, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [weighted_degree_eq_of_single_eq hIndexWeightEq 1, dualIndexWeight, single]
    simp

omit [Finite ι] in
private theorem exists_generator_decomp [Fintype ι] {E : Type} [Ring E] [Algebra (PrimeFieldClosure2 p) E]
    {T : WittMultiIndex (AuxiliaryTheory.CoordinateModels.WittPolynomials.slotLengths dep) →₀ E} {e : (ι →
        ℤ) → CoordPolynomial (PrimeFieldClosure2 p) dep}
    {ϱ : CoordPolynomial (PrimeFieldClosure2 p) dep →ₐ[PrimeFieldClosure2 p] E} {ν : CoordIndex dep →
        E} (hl : Lift p (PrimeFieldClosure2 p) D T e ϱ ν) (β : CoordIndex dep) :
    ∃ r : WittMultiIndex dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ scaledGradedPiece p (PrimeFieldClosure2 p) D T s ∧ (s ∈ r.support →
        (∀ l, dualIndexWeight p (indicatorWeight2 {l}) s = dualIndexWeight p (indicatorWeight2 {l}) (Finsupp.single β 1)) ∧
          affineHeight2 p (Finsupp.single β 1) < affineHeight2 p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : WittMultiIndex dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' hNonzero _ => by simp [Ne.symm hNonzero],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra hNonzero
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (PrimeFieldClosure2 p)).1 (SetLike.le_def.1 (iSup_le fun h => (hNonzero h).elim) (hr s)))

omit [Finite ι] in
private theorem indicator_singleton_eq (β : CoordIndex dep) : ratIndicator {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [ratIndicator, h]

end Action

theorem constructCellRepresentation : wittLiftExists := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := AuxiliaryTheory.CoordinateModels.WittPolynomials.galois_image_input_of_components p dep (PrimeFieldClosure2 p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : CoordIndex dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (CoordIndex dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toSubmoduleModel.endomorphismAlgebra D g.a.T g.a.rep fun I β hI =>
    tensor_vanishes_high_degree g (cut β) I β hI
  choose r hr using exists_generator_decomp hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := coarsenGrading p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            exists_uniform_gram_eq := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact coarsen_shift_commute hp0 (scaledPiece_shift_commute g.a (hlift.center_mem β)) t
            hCommute := fun β s t => coarsen_shift_commute hp0 (scaledPiece_shift_commute g.a ((hr β).2 s).1) t
            hChain3 := fun β s hs => support_level_of_height_lt (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨graded_pieces_commute g.a.rep (hlift.center_mem β) (hlift.center_mem β'),
                graded_pieces_commute g.a.rep (hlift.center_mem β) ((hr β').2 s').1,
                graded_pieces_commute g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := coarsenStripLift g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, hIndexJ, hPointLift⟩ := hlift.point z
    rw [sub_eq_zero.1 (high_weight_piece_zero g hp hPointLift)]
    exact point_image_le_lift g _ T (gradedPiece_mono (fun w hw β _ => hw β) hIndexJ) t c hc
  · obtain ⟨J, hIndexJ, f, hLiftSpec, hf⟩ := hlift.top β
    refine ⟨f, hLiftSpec, fun t c hc => ?_⟩
    rw [← hf, ← indicator_singleton_eq β]
    refine point_image_le_lift g _ {β} (gradedPiece_mono (fun w hw β' hβ' => ?_) hIndexJ) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end ArithmeticCore.PrimeBounds
