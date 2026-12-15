/- Reading edition
Analyzes coordinate shears on slope submodules and scaled coordinate planes, computing the
images, projections, joins and intersections arising from shears on four distinct
coordinates.
-/

module

public import P.CoordinateModels.T.TransvectionsAndIntegerGradings
public import P.CoordinateModels.S.SubmodulesModPowerPrime

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
open AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : Condition p m} {u v : LevelVector p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mul_apply2 (g g' : LinearGroup p m) (v : LevelVector p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem modularAction_span_singleton (g : LinearGroup p m) (v : LevelVector p m) : modularAction g (toFamily2 v) = toFamily2 (g.1 v) := by
  rw [toFamily2, act_span, Set.image_singleton]

theorem shear_apply_of_coord_eq_zero (u : LevelVector p m) (h : v a = 0) : (transvectionElem a u).1 v =
    v := by rw [transvectionElem_apply, h, zero_smul, add_zero]

theorem shear_fix_of_le_hyp (u : LevelVector p m) (h : N ≤ hyp 1 a) : modularAction (transvectionElem a u) N = N := by
  ext v
  refine ⟨?_, fun hWitness => ⟨v, hWitness, shear_apply_of_coord_eq_zero u (mem_hyp_one_iff.1 (h hWitness))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (shear_apply_of_coord_eq_zero u (mem_hyp_one_iff.1 (h hw))).symm ▸ hw

theorem shear_neg_eq_inv (a : ℕ) (u : LevelVector p m) : transvectionElem a (-u) = (transvectionElem a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← transvectionElem_add, neg_add_cancel, transvectionElem_zero])

theorem shear_fix_of_increment_mem (h : ∀ v ∈ N, v a • u.erase a ∈ N) : modularAction (transvectionElem a u) N = N := by
  refine le_antisymm ?_ fun v hWitness => ⟨(transvectionElem a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [transvectionElem_apply, Finsupp.erase_neg, smul_neg]
    exact N.add_mem hWitness (N.neg_mem (h v hWitness))
  · change (transvectionElem a u * transvectionElem a (-u)).1 v = v
    rw [shear_neg_eq_inv, mul_inv_cancel]; rfl

theorem mem_grade_iff {w : ℤ} : v ∈ levelSet p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem shear_preserves_grading (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    mapsLevels (transvectionElem a (q • basisVector b : LevelVector p m)) k k := fun w => by
  refine shear_fix_of_increment_mem fun v hWitness => mem_grade_iff.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [mem_grade_iff.1 hWitness a ha]

theorem homogeneous_of_le_grade {w : ℤ} (h : N ≤ levelSet p m k w) : PositivelyHomogeneous k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem homogeneous_sup (h : PositivelyHomogeneous k N) (h' : PositivelyHomogeneous k N') : PositivelyHomogeneous k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem homogeneous_single_of_le_hyp (h : N ≤ hyp 1 a) : PositivelyHomogeneous (Finsupp.single a 1) N := by
  refine homogeneous_of_le_grade (w := 0) fun v hWitness => mem_grade_iff.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact mem_hyp_one_iff.1 (h hWitness)

theorem homogeneous_scaled_basisLine (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : PositivelyHomogeneous k
    (toFamily2 (q • basisVector a : LevelVector p m)) := by
  refine homogeneous_of_le_grade (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_grade_iff.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem slopeBlock_eq_sup_lines (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : twistedBlock i a b s =
    toFamily2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVector a + s • basisVector b)) ⊔ toFamily2 ((p :
        ZMod (p ^ (m + 1))) ^ (i + 1) • basisVector b) := by
  simp only [twistedBlock, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem span_singleton_fg (v : LevelVector p m) : (toFamily2 v).FG := Submodule.fg_span_singleton v
theorem slopeBlock_fg (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (twistedBlock i a b s).FG := (span_singleton_fg _).sup (span_singleton_fg _)
theorem basisLine_le_hyp_of_ne (h : v c = 0) : toFamily2 v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 h)
theorem slopeBlock_le_hyp (ha : c ≠ a) (hb : c ≠ b) : twistedBlock i a b s ≤ hyp 1 c :=
  sup_le (basisLine_le_hyp_of_ne (by simp [ha, hb])) (basisLine_le_hyp_of_ne (by simp [hb]))

theorem homogeneous_slopeBlock_zero (k : ℕ →₀ ℤ) : PositivelyHomogeneous k (twistedBlock i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [slopeBlock_eq_sup_lines, zero_smul, add_zero]
  exact homogeneous_sup (homogeneous_scaled_basisLine _ _ _) (homogeneous_scaled_basisLine _ _ _)

theorem shear_slopeBlock (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    modularAction (transvectionElem a (q • basisVector b)) (twistedBlock i a b s) = twistedBlock i a b (s + q) := by
  have e : (basisVector a + s • basisVector b : LevelVector p m) a = 1 := by simp [h]
  rw [slopeBlock_eq_sup_lines, slopeBlock_eq_sup_lines, act_sup, modularAction_span_singleton,
      modularAction_span_singleton, map_smul, map_smul, shear_apply_of_coord_eq_zero (v :=
      basisVector b) _ (by simp [h]), transvectionElem_apply, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def bracket2 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : Condition p m := toFamily2 (q • basisVector c) ⊔ toFamily2 (q • basisVector d)

theorem scaledPlane_fg : (bracket2 q c d).FG := (span_singleton_fg _).sup (span_singleton_fg _)
theorem homogeneous_scaledPlane (k : ℕ →₀ ℤ) : PositivelyHomogeneous k (bracket2 q c d) :=
    homogeneous_sup (homogeneous_scaled_basisLine _ _ _) (homogeneous_scaled_basisLine _ _ _)
theorem scaledPlane_le_hyp (hc : a ≠ c) (hd : a ≠ d) : bracket2 q c d ≤ hyp 1 a :=
  sup_le (basisLine_le_hyp_of_ne (by simp [hc])) (basisLine_le_hyp_of_ne (by simp [hd]))
theorem mem_sup_lines_iff {w : LevelVector p m} : w ∈ toFamily2 u ⊔ toFamily2 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem scaledPlane_le_plane : bracket2 q c d ≤ bracket2 1 c d := by
  simp only [bracket2, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_plane_iff_coord_sum (h : c ≠ d) : v ∈ bracket2 1 c d ↔ v c • basisVector c + v d • basisVector d = v := by
  simp only [bracket2, one_smul, mem_sup_lines_iff]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem isCompl_plane_inf_hyp (h : c ≠ d) : IsCompl (bracket2 1 c d : Condition p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v hWitness hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (mem_plane_iff_coord_sum h).1 hWitness, mem_hyp_one_iff.1 hv'.1, mem_hyp_one_iff.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • basisVector c + v d • basisVector d, ?_, v - (v c • basisVector c + v d •
      basisVector d), ⟨?_, ?_⟩, by abel⟩
    · exact (mem_plane_iff_coord_sum h).2 (by simp [h, h.symm])
    · exact mem_hyp_one_iff.2 (by simp [h])
    · exact mem_hyp_one_iff.2 (by simp [h.symm])

theorem scaledPlane_eq_iSup_linePoint (c d i : ℕ) : (bracket2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : Condition p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), linearCombo (PrimeCoordinates.survives 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem shear_fix_scaledPlane (h : c ≠ d) : modularAction (transvectionElem c (basisVector d)) (bracket2 q c d) = bracket2 q c d := by
  refine shear_fix_of_increment_mem fun v hWitness => ?_
  obtain ⟨x, y, rfl⟩ := mem_sup_lines_iff.1 hWitness
  exact mem_sup_lines_iff.2 ⟨0, x, by simp [h]⟩

structure FourPointHypotheses (a b c d : ℕ) : Prop where
  selectedCoordinates : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  quarterMin : b ≠ c
  rowSchedule : b ≠ d
  cd : c ≠ d

theorem FourPointHypotheses.symm (h : FourPointHypotheses a b c d) : FourPointHypotheses c d a b := ⟨h.cd,
    h.ac.symm, h.quarterMin.symm, h.ad.symm, h.rowSchedule.symm, h.selectedCoordinates⟩
theorem exists_four_distinct (h : a ≠ b) : ∃ c d, FourPointHypotheses a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def pairedShear (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : LinearGroup p m := transvectionElem c (q • basisVector a) *
    transvectionElem d (q • basisVector b)

theorem pairedShear_apply (h : FourPointHypotheses a b c d) (v : LevelVector p m) :
    (pairedShear q a b c d).1 v = v + (v c * q) • basisVector a + (v d * q) • basisVector b := by
  obtain ⟨selectedCoordinates, ac, ad, quarterMin, rowSchedule, cd⟩ := h
  rw [pairedShear, mul_apply2, transvectionElem_apply, transvectionElem_apply, Finsupp.erase_of_notMem_support
      (by simp [rowSchedule.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • basisVector b : LevelVector p m) c = v c := by simp [quarterMin.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem simultaneous_shears_commute (h : FourPointHypotheses a b c d) :
    transvectionElem a (basisVector b) * transvectionElem c (basisVector d) * pairedShear q a b c d =
        pairedShear q a b c d * (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_apply2, pairedShear_apply h, transvectionElem_apply]
  obtain ⟨selectedCoordinates, ac, ad, quarterMin, rowSchedule, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := basisVector b) (by simp [selectedCoordinates]),
    Finsupp.erase_of_notMem_support (f := basisVector d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, quarterMin, rowSchedule, selectedCoordinates.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem pairedShear_slopeBlock (h : FourPointHypotheses a b c d) : modularAction (pairedShear ((p :
    ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s) =
    toFamily2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVector a + s • basisVector b) + (basisVector c + s • basisVector d)) ⊔
      toFamily2 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVector b + (p : ZMod (p ^ (m + 1))) • basisVector d) := by
  rw [slopeBlock_eq_sup_lines, act_sup, modularAction_span_singleton, modularAction_span_singleton,
      pairedShear_apply h, pairedShear_apply h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem erase_pair_pairedShear_slopeBlock (h : FourPointHypotheses a b c d) :
    ((modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s)).map
        (consequence_of_common_and_shared c)).map (consequence_of_common_and_shared d) = twistedBlock i a b s := by
  rw [pairedShear_slopeBlock h, slopeBlock_eq_sup_lines]
  simp only [Submodule.map_sup, toFamily2, Submodule.map_span, Set.image_singleton]
  obtain ⟨selectedCoordinates, ac, ad, quarterMin, rowSchedule, cd⟩ := h
  congr 3 <;> simp [consequence_of_common_and_shared, ac.symm, ad.symm, quarterMin.symm, rowSchedule.symm, cd, cd.symm]
  abel

theorem span_add_sup_eq_of_mem (h : v ∈ N) : toFamily2 (u + v) ⊔ N = toFamily2 u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem pairedShear_slopeBlock_sup_plane (h : FourPointHypotheses a b c d) :
    modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s) ⊔ bracket2 1 c d =
        twistedBlock i a b s ⊔ bracket2 1 c d := by
  rw [pairedShear_slopeBlock h, slopeBlock_eq_sup_lines, sup_sup_distrib_right, sup_sup_distrib_right (c :=
      bracket2 1 c d), span_add_sup_eq_of_mem, span_add_sup_eq_of_mem]
  · exact mem_sup_lines_iff.2 ⟨0, p, by simp⟩
  · exact mem_sup_lines_iff.2 ⟨1, s, by simp⟩

theorem prime_pow_dvd_of_mul_eq_zero (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem complementary_prime_pows_mul_zero (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem pairedShear_slopeBlock_inf_plane (h : FourPointHypotheses a b c d) (hi : i ≤ m) :
    modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s) ⊓ bracket2 1 c d =
      bracket2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := complementary_prime_pows_mul_zero (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [pairedShear_slopeBlock h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) scaledPlane_le_plane)
  · rintro v ⟨hWitness, hC⟩
    obtain ⟨x, y, rfl⟩ := mem_sup_lines_iff.1 hWitness
    have ha := mem_hyp_one_iff.1 (scaledPlane_le_hyp h.ac h.ad hC)
    have hb := mem_hyp_one_iff.1 (scaledPlane_le_hyp h.quarterMin h.rowSchedule hC)
    obtain ⟨selectedCoordinates, ac, ad, quarterMin, rowSchedule, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, selectedCoordinates, selectedCoordinates.symm, ac.symm,
      ad.symm, quarterMin.symm, rowSchedule.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := prime_pow_dvd_of_mul_eq_zero (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := prime_pow_dvd_of_mul_eq_zero (hi.trans m.le_succ) hb'
    refine mem_sup_lines_iff.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • basisVector c - hy • basisVector d - ha' • basisVector a - hb' • basisVector b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_sup_lines_iff.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • basisVector a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_sup_lines_iff.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • basisVector b

theorem slopeBlock_sup_scaledPlane_inf_plane (h : FourPointHypotheses a b c d) : (twistedBlock i a b s ⊔
    bracket2 q c d) ⊓ bracket2 1 c d = bracket2 q c d := by
  have e : twistedBlock i a b s ⊓ bracket2 1 c d = ⊥ := ((isCompl_plane_inf_hyp h.cd).disjoint.symm.mono_left
    (le_inf (slopeBlock_le_hyp h.ac.symm h.quarterMin.symm) (slopeBlock_le_hyp h.ad.symm h.rowSchedule.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ scaledPlane_le_plane, e, sup_bot_eq]

end AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
