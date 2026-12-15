/- Reading edition
Uses countable unions of upper rectangles to show that adding filtrations pushes their
joint measure forward by coordinate addition.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureMarginals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_iUnion_eq_val_iSup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (CompleteValuedLattice.tendsto_val_iSup hu)

theorem measure_iInter_eq_val_iInf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (CompleteValuedLattice.tendsto_val_iInf hu)
end Limits

def normalize_to_quadric (x y : Filtration2 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : Filtration2 L)

theorem joint_step_antitone : Antitone (normalize_to_quadric x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem jointMeasure_Ici (p : ℝ × ℝ) : (jointMeasure x y).real (Ici p) = val (normalize_to_quadric x y p) := by
  rw [normalize_to_quadric, ← jointMeasure_Ici_prod_Ici, Ici_prod_Ici]

theorem joint_step_inf_finset_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    normalize_to_quadric x y p ⊓ s.sup (fun i => normalize_to_quadric x y (f i)) = s.sup fun i => normalize_to_quadric x y (p ⊔ f i) := by
  classical
  have h := sup_inf_sup_antitone_prod x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem measure_biUnion_Ici_eq_val_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => normalize_to_quadric x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s _ ih =>
    have measurable_coe_real := measureReal_union_add_inter (μ := jointMeasure x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have val_sup_add_val_inf2 := ValuedLattice.val_sup_add_val_inf2 (normalize_to_quadric x y (f j)) (s.sup fun i =>
        normalize_to_quadric x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at measurable_coe_real
    rw [joint_step_inf_finset_sup] at val_sup_add_val_inf2
    rw [ih, ih, jointMeasure_Ici] at measurable_coe_real
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem measure_iUnion_Ici_eq_val_iSup {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, normalize_to_quadric x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine measure_iUnion_eq_val_iSup (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [measure_biUnion_Ici_eq_val_sup, Finset.sup_eq_iSup]

theorem measure_inter_iUnion_Ici {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (jointMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, normalize_to_quadric x y (f i)) ⊓ ⨆ k,
        normalize_to_quadric x y (g k)) := by
  have measurable_coe_real := measureReal_union_add_inter (μ := jointMeasure x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have val_sup_add_val_inf2 := ValuedLattice.val_sup_add_val_inf2 (⨆ i, normalize_to_quadric x y (f i)) (⨆ k,
      normalize_to_quadric x y (g k))
  have both := measure_iUnion_Ici_eq_val_iSup x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, measure_iUnion_Ici_eq_val_iSup, measure_iUnion_Ici_eq_val_iSup] at measurable_coe_real
  linarith

theorem iSup_joint_step_neg_nat (a : ℝ) : ⨆ n : ℕ, normalize_to_quadric x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [normalize_to_quadric]
  rw [← CompleteValuedLattice.inf_iSup_directed mono.directed_le, top, inf_top_eq]

theorem iUnion_Ici_neg_nat2 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def RationalPairAbove (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (RationalPairAbove c) := Subtype.countable

def RationalPairAbove.point2 {c : ℝ} (q : RationalPairAbove c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rational_pair_above_le {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : RationalPairAbove c, q.point2 ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem iUnion_rational_Ici_eq_sum_gt (c : ℝ) : ⋃ q : RationalPairAbove c, Ici q.point2 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), exists_rational_pair_above_le⟩

def cellsFromWires (c : ℝ) : L := ⨆ q : RationalPairAbove c, normalize_to_quadric x y q.point2

theorem joint_step_le_open_sum_step {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : normalize_to_quadric x y p ≤ cellsFromWires x y c :=
  (exists_rational_pair_above_le h).elim fun q hq => le_iSup_of_le q (joint_step_antitone x y hq)

theorem open_sum_step_antitone : Antitone (cellsFromWires x y) := fun _ _ h => iSup_le fun q =>
    joint_step_le_open_sum_step x y (h.trans_lt q.2)

theorem measure_fst_ge_inter_sum_gt (a c : ℝ) :
    (jointMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ cellsFromWires x y c) := by
  rw [← iUnion_Ici_neg_nat2, ← iUnion_rational_Ici_eq_sum_gt, measure_inter_iUnion_Ici, iSup_joint_step_neg_nat, cellsFromWires]

theorem sum_step_eq_iInf_open_sum_step (c : ℝ) : (sum2 x y).step c = ⨅ c' : Iio c, cellsFromWires x y c' := by
  rw [step_sum, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => joint_step_le_open_sum_step x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.point2.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem jointMeasure_sum_right : jointMeasure x (sum2 x y) = (jointMeasure x y).map fun p => (p.1, p.1 + p.2) :=
  jointMeasure_unique _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), sum_step_eq_iInf_open_sum_step, inf_iInf,
      ← measure_iInter_eq_val_iInf (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (open_sum_step_antitone x y (Subtype.coe_le_coe.2 l))) fun c' =>
            measure_fst_ge_inter_sum_gt x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem measure_sum : (sum2 x y).extendedGroupLaw = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [← map_snd_jointMeasure x (sum2 x y), jointMeasure_sum_right, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end AuxiliaryTheory.Filtration2.Pairing2
