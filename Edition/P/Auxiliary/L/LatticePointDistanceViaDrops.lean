/- Reading edition
Defines the drop function from relative distances of shifted lattice elements and shows
the distance between lattice points equals a square root of an integral of drops, with
truncations converging.
-/

module

public import P.Auxiliary.S.SignedRelativeDistanceAndGrowth

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.LatticeMetric
open SubmoduleModel SubmoduleModel.Sub Closed2
variable {T : Closed2} {n : T.toSubmoduleModel.Sub Unit}

theorem integrableOn_Ioi_of_antitone_zero {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toSubmoduleModel.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.scale2 (-r) B)).toReal

theorem drop_nonneg (A B : T.toSubmoduleModel.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem rel_shift_eq_drop (A B : T.L Unit) (r : ℝ) : ValuedLattice.rel A (ShiftValuedLattice.shift r B) = drop A.1 B.1 r := by
  have e : (ShiftValuedLattice.shift r B).1 = T.scale2 (-r) B.1 := by rw [T.tensorPowEqShift, neg_neg]; rfl
  rw [drop, ← e, ← T.rel_refl, ← stepIndex_of_ge inf_le_left]
  exact (stepIndex_eq_volume_sub A.2 (A ⊓ ShiftValuedLattice.shift r B).2).symm

theorem pairing_eq_of_comparable (x x' : T.toMeasuredLattice.X) (r : ℝ) : ImportedChain.shiftOverlap x x' r =
    drop x.pt.1 x'.pt.1 r := rel_shift_eq_drop _ _ r

theorem base_val_eq_origin : (ShiftValuedLattice.base : T.L Unit).1 = T.o := SubmoduleModel.Sub.pow_unit T.o

variable {A A' B B' : T.toSubmoduleModel.Sub Unit}

theorem drop_zero2 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, shift_zero (T.closure3 _ hB)]

theorem antitone_drop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (rel_ne_top (T.closure3 _ hA) (shift_mem_lattice (-r) hB))
    (T.rel_anti_right A (shift_antitone (neg_le_neg h) (T.closure3 _ hB)))

theorem drop_eq_zero_of_bounds (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.scale2 (-a) T.o) (h' : T.scale2 b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.closure3 _ (origin_mem_L2 (T := T))
  have : A ≤ T.scale2 (-r) B :=
    calc A ≤ T.scale2 (-r + b) T.o := h.trans (shift_antitone (by linarith) ho)
      _ ≤ T.scale2 (-r) B := by
        rw [shift_add5 _ _ ho]
        exact (shift_le_shift_iff _ (T.tensorPow_mem _ _ ho) (T.closure3 _ hB)).2 h'
  rw [drop, T.rel_eq_zero_of_le this, ENNReal.toReal_zero]

def trivialAbelianVariety (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.scale2 φ T.o ≤ n) (h' : n ≤ T.scale2 (-φ) T.o) : T.toMeasuredLattice.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.tensorPowEqShift (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((shift_zero (T.closure3 _ hn)).ge.trans (shift_antitone (neg_nonpos.2 hs) (T.closure3 _ hn))).trans this.le
  integrableShift := by
    simp only [rel_shift_eq_drop, base_val_eq_origin]
    exact integrableOn_Ioi_of_antitone_zero (antitone_drop hn origin_mem_L2) (a := φ + 0) fun r =>
      drop_eq_zero_of_bounds origin_mem_L2 h' (shift_zero (T.closure3 _ origin_mem_L2)).le
  integrablePt := by
    simp only [rel_shift_eq_drop, base_val_eq_origin]
    refine integrableOn_Ioi_of_antitone_zero (antitone_drop origin_mem_L2 hn) (a := 0 + φ) fun r => drop_eq_zero_of_bounds hn ?_ h
    rw [neg_zero, shift_zero (T.closure3 _ origin_mem_L2)]

theorem rel_le_dist (x x' : T.toMeasuredLattice.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.rel_self, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := ImportedChain.exists_joint_measure x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, pairing_eq_of_comparable, drop_zero2 x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem dist_eq2 (x x' : T.toMeasuredLattice.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [ImportedChain.dist_eq_sqrt_shiftOverlap, pairing_eq_of_comparable]

theorem reduction_dist_sq_le_step_error_sum (x x' : T.toMeasuredLattice.X) {φ : ℝ} (h₁ : T.scale2 φ T.o ≤ x.pt.1)
    (h₂ : x.pt.1 ≤ T.scale2 (-φ) T.o)
    (h₁' : T.scale2 φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale2 (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := nonneg_of_shift_le_shift (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← drop_zero2 x'.pt.2, ← drop_zero2 x.pt.2]
        exact add_le_add (antitone_drop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitone_drop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have hDoublePhiLeR : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), drop_eq_zero_of_bounds x'.pt.2 h₂ h₁' hDoublePhiLeR,
          drop_eq_zero_of_bounds x.pt.2 h₂' h₁         hDoublePhiLeR, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist_eq2, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toMeasuredLattice.X) (φ : ℕ) : T.toMeasuredLattice.X :=
  trivialAbelianVariety (n := x.pt.1 ⊓ T.scale2 (-(φ : ℝ)) T.o ⊔ T.scale2 φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (shift_mem_lattice _ origin_mem_L2)) (shift_mem_lattice _ origin_mem_L2)) le_sup_right
    (sup_le inf_le_right (shift_antitone (neg_le_self φ.cast_nonneg) (T.closure3 _ origin_mem_L2)))

theorem trunc_val (x : T.toMeasuredLattice.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.scale2 (-(φ : ℝ)) T.o ⊔ T.scale2 φ T.o := rfl

theorem tendsto_rel_trunc (x : T.toMeasuredLattice.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, SubmoduleModel.Sub.pow_unit, trunc_val]
  rw [add_comm, T.rel_sup_eq_right_of_le inf_le_left]
  exact add_le_add ((T.rel_anti_right _ le_sup_left).trans_eq (T.rel_refl _ _)) le_rfl

theorem drop_trunc_le (x : T.toMeasuredLattice.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.closure3 _ (origin_mem_L2 (T := T))
  have hx := T.closure3 _ x.pt.2
  have hxr : x.pt.1 ≤ T.scale2 (-r) x.pt.1 := (shift_zero hx).ge.trans (shift_antitone (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (rel_ne_top ho (shift_mem_lattice _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (rel_ne_top hx (shift_mem_lattice _ origin_mem_L2)) ?_)
  · rw [trunc_val, T.rel_sup_eq_right_of_le (inf_le_left.trans hxr)]
    exact T.rel_mono_left (T.pow_le_pow_of_le _ φ.cast_nonneg _ ho) _
  · rw [← T.rel_refl x.pt.1 (T.scale2 (-r) T.o)]
    refine T.rel_anti_right _ ?_
    rw [trunc_val, shift_sup _ ((T.C _).inf_mem hx (T.tensorPow_mem _ _ ho)) (T.tensorPow_mem _ _ ho),
        shift_inf _ hx (T.tensorPow_mem _ _ ho),
      ← shift_add5 _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (shift_antitone (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem tendsto_trunc (x : T.toMeasuredLattice.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.integrableShift
    have h₂ := x.integrablePt
    simp only [rel_shift_eq_drop, base_val_eq_origin] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (antitone_drop (trunc x φ).pt.2 x.pt.2).add (antitone_drop x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have hDropSumTendstoZero : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_rel_trunc x)).congr fun φ => ?_
    rw [drop_zero2 x.pt.2, drop_zero2 (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (rel_ne_top (T.closure3 _ (trunc x φ).pt.2) x.pt.2) (rel_ne_top (T.closure3 _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact drop_trunc_le x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) hDropSumTendstoZero))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq2, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end AuxiliaryTheory.LatticeMetric
