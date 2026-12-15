/- Reading edition
Constructs a place from ultraproduct representatives, proves its filtration images lie in
the closure of represented points, and lifts coordinate renamings to compatible
isometries.
-/

module

public import P.Auxiliary.U.UltralimitRankOnOrderedPresentations
public import P.Auxiliary.P.PlacesAndBusemannFunctions
import P.Auxiliary.U.UltrafilterStageRepresentatives
import P.Auxiliary.S.StageRepresentativeLatticeOperations
import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale} {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem saturated_and_tendsto_val (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Generated (S J)) :
    R.C.isIntegralSaturated (R.U (sub2 S h)) ∧ Tendsto (fun J => FiniteRankModel.size2 (S J)) σ.𝒰 (𝓝 (R.C.growthRate (R.U (sub2 S h)))) :=
  ⟨isIntegralSaturated_U_sub R h, growthRate_U_sub R h ▸ tendsto_eval_dim S⟩
theorem image_le_of_rel_tendsto_zero {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) (h' : ∀ J, A.Generated (S' J))
    (e : Tendsto (fun J => ValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (sub2 S h) ≤ R.U (sub2 S' h') :=
  (U_sub_inf_eq_of_tendsto R h h' e).ge.trans (R.mono (sub_mono _ _ fun _ => inf_le_right))
theorem exists_bounded_sup {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) (l' : StageRepresentative A σ) :
    ∃ l'' : StageRepresentative A σ, l''.BoundedBelowByShift ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨append2 l l', h.mono (le_join_left l l'), realize_join R l l'⟩
theorem exists_bounded_inf {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (h' : l'.BoundedBelowByShift) :
    ∃ l'' : StageRepresentative A σ, l''.BoundedBelowByShift ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨meet2 l l', h.meet2 h', realize_meet R h h'⟩
theorem BoundedBelowByShift.shift2 {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) (ϑ : ℝ) :
    (shift2 ϑ l).BoundedBelowByShift := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (shift_mono2 o (by linarith)).trans ((shift_shift_equiv_shift_add (-φ) ϑ o).2.trans (shift_monotone ϑ hφ))⟩
theorem BoundedBelowByShift.modularAction {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) (g : ℕ →
    finiteRenamingGroup CoordSlot) : (modularAction g l).BoundedBelowByShift := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, modularAction_unit (A := A) (σ := σ) g ▸ modularAction_mono g hφ⟩

def points2 : Set R.C.X := {x | ∃ l : StageRepresentative A σ, l.BoundedBelowByShift ∧ x.pt.1 = R.U l}
private theorem bounded_images_form_sublattice : R.C.BoundedTensorSublattice {n | ∃ l : StageRepresentative A σ,
    l.BoundedBelowByShift ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (exists_bounded_sup R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (exists_bounded_inf R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  scale2 := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.shift2 (-ϑ), (neg_neg ϑ ▸ R.shift4 (-ϑ) l :).symm⟩
  ne := ⟨_, o, unit_boundedBelowByShift, rfl⟩
theorem closure_points_property : ClosedConvexSet (closure (points2 R)) :=
    (bounded_images_form_sublattice R).closure_closed_convex_nonempty
theorem mem_closure_zero_degree_points {x : R.C.X} (hx : x ∈ closure (points2 R)) (h0 : R.C.toMeasuredLattice.volume3 x.pt.1 = 0) :
    x ∈ closure {x' ∈ points2 R | R.C.toMeasuredLattice.volume3 x'.pt.1 = 0} :=
  (bounded_images_form_sublattice R).mem_closure_zero_degree_points hx h0

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (𝔘 : CompleteValuedLattice.UltraLimit σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem mass_eq_one3 : mass2 𝔏 = 1 := by
  rw [mass2, ← 𝔘.class_top]
  exact tendsto_nhds_unique (𝔘.tendsto_val_of_dist_tendsto_zero ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem exists_generated_representative (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.Generated (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word controlled_approx_of_same_point using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (ValuedLattice.eq_of_valDist_eq_zero (tendsto_nhds_unique (𝔘.tendsto_dist S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun J => (controlled_approx_of_same_point J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem exists_val_preserving_lift : ∃ placeImage : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.isIntegralSaturated (placeImage S)) ∧
    (∀ S, R.C.growthRate (placeImage S) = val S) ∧
    ∀ S (h : ∀ J, A.Generated (S J)), placeImage (𝔘.cls S) = R.U (sub2 S h) := by
  choose rep word cls using exists_generated_representative 𝔘
  refine ⟨⟨fun S => R.U (sub2 (rep S) (word S)), fun S S' le => ?_⟩, fun S => (saturated_and_tendsto_val R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact image_le_of_rel_tendsto_zero R _ _ (𝔘.class_le_iff_tendsto_rel_zero.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (saturated_and_tendsto_val R _ (word S)).2 (𝔘.tendsto_val_of_dist_tendsto_zero
      (rep S))).trans (congrArg val (cls S))
  · exact image_le_of_rel_tendsto_zero R _ _ (𝔘.class_le_iff_tendsto_rel_zero.1 (cls _).le)
  · exact image_le_of_rel_tendsto_zero R _ _ (𝔘.class_le_iff_tendsto_rel_zero.1 (cls _).ge)
def ambientPlace : IndexSet 𝔏 := IndexSet.mkUniv R.C (mass_eq_one3 𝔘) (exists_val_preserving_lift R 𝔘).choose
    (exists_val_preserving_lift R 𝔘).choose_spec.1
  (exists_val_preserving_lift R 𝔘).choose_spec.2.1
private theorem exists_shifted_lift_representative (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale2 (-β) ((ambientPlace R 𝔘).placeImage S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := exists_generated_representative 𝔘 S
  exact ⟨shift2 β (sub2 S h), (congrArg (R.C.scale2 (-β)) ((exists_val_preserving_lift R 𝔘).choose_spec.2.2 S h)).trans
      (R.shift4 β _).symm⟩
private theorem finite_step_image_mem_closure {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.SupportedIn r) :
    (ambientPlace R 𝔘).lubMap y ∈ closure (points2 R) := by
  have lub := (ambientPlace R 𝔘).lubMapSpec y hy
  have low : R.U (shift2 (-r) o) ≤ ((ambientPlace R 𝔘).lubMap y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, IndexSet.lift_top2]
    exact (R.shift4 (-r) o).trans (congrArg _ R.origin2)
  refine (bounded_images_form_sublattice R).mem_closure_of_isLUB_below (φ := r) (lub.2 ?_) ⟨_, ⟨_,
      unit_boundedBelowByShift.shift2 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (ambientPlace R 𝔘).pure (y.step β)
      exact ((Closed2.shift_le_shift_iff _ pure.1 Closed2.origin_mem_C).2 (pure.2.1.trans_eq (Closed2.pow_unit _))).trans
        (Closed2.shift_antitone (neg_le_neg h) Closed2.origin_mem_C)
    · simp only [hr.high _ h, IndexSet.lift_bot, Closed2.shift_bot]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := exists_shifted_lift_representative R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := exists_bounded_sup R (unit_boundedBelowByShift.shift2 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem filtration_image_mem_closure (y : Filtration2 𝔏) : (ambientPlace R 𝔘).lubMap y ∈ closure (points2 R) := by
  have dense : y ∈ closure {y : Filtration2 𝔏 | (ambientPlace R 𝔘).lubMap y ∈ closure (points2 R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, controlled_approx_of_same_point⟩ := y.exists_finite_approx hε
      ⟨y', finite_step_image_mem_closure R 𝔘 fin hr, controlled_approx_of_same_point⟩
  exact (isClosed_closure.preimage (ambientPlace R 𝔘).lubContinuous).closure_subset dense
def stageFactor : IndexSet 𝔏 :=
  { ambientPlace R 𝔘 with
    B := closure (points2 R), closed_convex_nonempty := closure_points_property R, lifted_point_mem_C :=
        filtration_image_mem_closure R 𝔘 }
theorem stageFactor_lift_cls (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Generated (S J)) : (stageFactor R 𝔘).placeImage
    (𝔘.cls S) = R.U (sub2 S h) :=
  (exists_val_preserving_lift R 𝔘).choose_spec.2.2 S h

private theorem exists_renaming_orderHom (g : ℕ → finiteRenamingGroup CoordSlot) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have size2 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.hActDim (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.exists_hom_of_kernel_preserving 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [size2, size2, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.regularity2, size2]
  · rw [← 𝔘.class_top, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_top)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_inf _ _)

theorem exists_equivariant_renaming_isometry (a : R.C.GroupAction2 (ℕ → finiteRenamingGroup CoordSlot)) (ha : ∀ g l,
    a.app g (R.U l) = R.U (modularAction g l)) (g : ℕ → finiteRenamingGroup CoordSlot) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : Filtration2 𝔏 → Filtration2 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (stageFactor R 𝔘).nu2 (γ y) = a.actOnChains g ((stageFactor R 𝔘).nu2 y) ∧
        (stageFactor R 𝔘).b (γ y) (a.actOnChains g n) = (stageFactor R 𝔘).b y n := by
  obtain ⟨γ₀, cls, hGamma, ht, hi⟩ := exists_renaming_orderHom 𝔘 g
  have iso : Isometry (Filtration2.map2 γ₀ hGamma ht) := .of_dist_eq (Filtration2.dist_map_of_preserves_inf γ₀ hGamma ht hi)
  have placeImage : ∀ S, (stageFactor R 𝔘).placeImage (γ₀ S) = a.app g ((stageFactor R 𝔘).placeImage S) := fun S => by
    obtain ⟨S, h, rfl⟩ := exists_generated_representative 𝔘 S
    rw [cls, stageFactor_lift_cls R 𝔘 S h, stageFactor_lift_cls R 𝔘 _ fun J => generated_action _ (h J), ha, modularAction_one]
  refine ⟨γ₀, Filtration2.map2 γ₀ hGamma ht, cls, fun _ _ => rfl, iso, (stageFactor R 𝔘).center_equivariant _ (a.isometry_actOnChains g) _
    iso.continuous (Filtration2.map_smul2 γ₀ hGamma ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [Filtration2.center2, Filtration2.center2, Filtration2.degree_map2]
    rfl
  · have lub := (stageFactor R 𝔘).lubMapSpec (Filtration2.map2 γ₀ hGamma ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [Filtration2.step_map, placeImage] at lub
    refine ImportedChain.ext (Subtype.ext (a.app_isLUB_eq g (fun β => R.C.tensorPow_mem _ _ ((stageFactor R 𝔘).pure _).1)
      (R.C.closure3 _ ((stageFactor R 𝔘).lubMap y).pt.2) (R.C.closure3 _ ((stageFactor R 𝔘).lubMap _).pt.2)
          ((stageFactor R 𝔘).lubMapSpec y hy) ?_))
    simp only [a.scale2 g _ _ ((stageFactor R 𝔘).pure _).1]
    exact lub
theorem renaming_mem_closure_points (a : R.C.GroupAction2 (ℕ → finiteRenamingGroup CoordSlot)) (ha : ∀ g l,
    a.app g (R.U l) = R.U (modularAction g l)) (g : ℕ → finiteRenamingGroup CoordSlot)
    {x : R.C.X} (hx : x ∈ closure (points2 R)) : a.actOnChains g x ∈ closure (points2 R) :=
  map_mem_closure (a.isometry_actOnChains g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨modularAction g l, h.modularAction g, (congrArg (a.app g) e).trans (ha g l)⟩

end StageRepresentative
end AuxiliaryTheory
