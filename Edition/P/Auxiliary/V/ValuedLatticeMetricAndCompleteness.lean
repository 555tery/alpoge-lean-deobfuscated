/- Reading edition
Develops lattices with a strictly monotone modular valuation, proving modularity,
relative-defect inequalities, a valuation metric with completeness, closure operations,
continuity along directed suprema and infima, and complete valued structures on intervals.
-/

module

public import P.Auxiliary.M.ModularValuedLatticeClasses
import P.Auxiliary.D.DistributiveGridCornerSupremum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]
theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := ValuedLattice.strict.monotone h
theorem eq_of_le_of_val_le {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hlt => absurd h' (not_le.mpr (ValuedLattice.strict hlt))
private theorem val_sup_add_le_of_le_inf {x y z : L} (h : z ≤ x ⊓ y) : val (x ⊔ y) + val z ≤ val x + val y := by
  linarith [ValuedLattice.val_sup_add_val_inf2 x y, val_mono h]
private theorem val_add_val_le_of_sup_le {x y w : L} (h : x ⊔ y ≤ w) : val x + val y ≤ val w + val (x ⊓ y) := by
  linarith [ValuedLattice.val_sup_add_val_inf2 x y, val_mono h]
theorem isModularLattice_of_valuation : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  refine (eq_of_le_of_val_le (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge
  linarith [ValuedLattice.val_sup_add_val_inf2 (x ⊔ y) z, ValuedLattice.val_sup_add_val_inf2 x (y ⊓ z), ValuedLattice.val_sup_add_val_inf2 x y,
    ValuedLattice.val_sup_add_val_inf2 y z, val_mono (by order : x ⊓ (y ⊓ z) ≤ x ⊓ y),
    val_mono (by order : y ⊔ z ≤ x ⊔ y ⊔ z)]
instance (priority := 100) instModularLattice : IsModularLattice L := isModularLattice_of_valuation
theorem rel_nonneg (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [val_mono (inf_le_left : a ⊓ b ≤ a)]
theorem rel_eq_val_sup_sub (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [ValuedLattice.val_sup_add_val_inf2 a b]
theorem rel_eq_zero_of_le {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.mpr h, sub_self]
theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  unfold rel at h
  exact inf_eq_left.mp (eq_of_le_of_val_le inf_le_left (by linarith))
theorem rel_mono_left {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub]; linarith [val_mono (sup_le_sup_right h b)]
theorem rel_anti_right (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := by
  unfold rel; linarith [val_mono (inf_le_inf_left a h)]
theorem rel_inf_le (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  unfold rel
  linarith [val_add_val_le_of_sup_le (by order : (a ⊓ c) ⊔ (a ⊓ b) ≤ a),
    val_mono (by order : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c))]
theorem rel_sup_le (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub]
  linarith [val_sup_add_le_of_le_inf (by order : b ≤ (a ⊔ b) ⊓ (b ⊔ c)),
    val_mono (by order : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c))]
theorem rel_triangle (a b c : L) : rel a c ≤ rel a b + rel b c := by
  unfold rel
  linarith [val_add_val_le_of_sup_le (by order : (a ⊓ b) ⊔ (b ⊓ c) ≤ b),
    val_mono (by order : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c)]
theorem rel_sup_left_le2 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub, rel_eq_val_sup_sub]
  linarith [val_sup_add_le_of_le_inf (by order : b ≤ (a ⊔ b) ⊓ (a' ⊔ b)),
    val_mono (by order : a ⊔ a' ⊔ b ≤ (a ⊔ b) ⊔ (a' ⊔ b))]
theorem rel_inf_right_le2 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  unfold rel
  linarith [val_add_val_le_of_sup_le (by order : (a ⊓ b) ⊔ (a ⊓ b') ≤ a),
    val_mono (by order : (a ⊓ b) ⊓ (a ⊓ b') ≤ a ⊓ (b ⊓ b'))]
theorem valDist_eq_rel_add_rel (a b : L) : dist2 a b = rel a b + rel b a := by
  unfold dist2 rel; rw [inf_comm b a]; linarith [ValuedLattice.val_sup_add_val_inf2 a b]
theorem valDist_nonneg (a b : L) : 0 ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel]; linarith [rel_nonneg a b, rel_nonneg b a]
theorem valDist_of_le {a b : L} (h : a ≤ b) : dist2 a b = val b - val a := by
  unfold dist2; rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
theorem val_sub_eq_rel_sub (a b : L) : val a - val b = rel a b - rel b a := by
  unfold rel; rw [inf_comm b a]; ring
theorem abs_val_sub_le_valDist (a b : L) : |val a - val b| ≤ dist2 a b := by
  rw [abs_le, valDist_eq_rel_add_rel, val_sub_eq_rel_sub]
  constructor <;> linarith [rel_nonneg a b, rel_nonneg b a]
theorem valDist_sup_le (a b c : L) : dist2 (a ⊔ c) (b ⊔ c) ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]; linarith [rel_sup_le a b c, rel_sup_le b a c]
theorem valDist_inf_le (a b c : L) : dist2 (a ⊓ c) (b ⊓ c) ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]; linarith [rel_inf_le a b c, rel_inf_le b a c]
theorem rel_map_le {L' : Type*} [Lattice L'] [ValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  unfold rel
  linarith [hWitness a, hWitness (a ⊓ b), val_mono (le_inf (hf inf_le_left) (hf inf_le_right) :
    f (a ⊓ b) ≤ f a ⊓ f b)]
theorem valDist_map_le {L' : Type*} [Lattice L'] [ValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a, val (f a) = val a) (a b : L) : dist2 (f a) (f b) ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]; linarith [rel_map_le hf hWitness a b, rel_map_le hf hWitness b a]
theorem valDist_self (a : L) : dist2 a a = 0 := by simp [dist2]
theorem valDist_comm (a b : L) : dist2 a b = dist2 b a := by unfold dist2; rw [sup_comm, inf_comm]
theorem valDist_triangle (a b c : L) : dist2 a c ≤ dist2 a b + dist2 b c := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]; linarith [rel_triangle a b c, rel_triangle c b a]
theorem eq_of_valDist_eq_zero {a b : L} (h : dist2 a b = 0) : a = b := by
  rw [valDist_eq_rel_add_rel] at h
  exact le_antisymm (le_of_rel_nonpos (by linarith [rel_nonneg b a]))
    (le_of_rel_nonpos (by linarith [rel_nonneg a b]))
@[reducible] def metricSpace2 : MetricSpace L where
  dist := dist2
  dist_self := valDist_self
  dist_comm := valDist_comm
  dist_triangle := valDist_triangle
  eq_of_dist_eq_zero := fun h => eq_of_valDist_eq_zero h
private theorem rel_of_ge {a b : L} (h : b ≤ a) : rel a b = val a - val b := by
  unfold rel; rw [inf_eq_right.mpr h]
private theorem rel_le_valDist (a b : L) : rel a b ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel]; linarith [rel_nonneg b a]
private theorem le_of_tendsto_val_of_forall_le {S : ℕ → L} {b c : L} (hSLeB : ∀ k, S k ≤ b)
    (hWitness : Tendsto (fun k => val (S k)) atTop (𝓝 (val b))) (hc : ∀ k, S k ≤ c) : b ≤ c := by
  suffices h : ∀ k, val (S k) ≤ val b - rel b c from le_of_rel_nonpos (by linarith [le_of_tendsto' hWitness h])
  exact fun k => by linarith [rel_anti_right b (hc k), rel_of_ge (hSLeB k)]
private theorem exists_monotone_seq_ge_of_directed_on {s : Set L} (hs : DirectedOn (· ≤ ·) s) {w : ℕ → L} (hw : ∀ n, w n ∈ s) :
    ∃ t : ℕ → L, (∀ n, t n ∈ s) ∧ (∀ n, t n ≤ t (n + 1)) ∧ ∀ n, w n ≤ t n := by
  choose! g hgs hgl hgr using hs
  let t : ℕ → L := fun n => Nat.rec (w 0) (fun n p => g p (w (n + 1))) n
  have ht : ∀ n, t n ∈ s := fun n => by
    induction n with
    | zero => exact hw 0
    | succ n ih => exact hgs _ ih _ (hw _)
  exact ⟨t, ht, fun n => hgl _ (ht n) _ (hw _),
    fun n => n.casesOn le_rfl fun n => hgr _ (ht n) _ (hw _)⟩
theorem exists_lub_directed {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hwt, hws⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose w' hWitness12 hValEq11 using hws
  obtain ⟨t, htMem, htLeSucc, htProp⟩ := exists_monotone_seq_ge_of_directed_on hs hWitness12
  have hValTLeSup : ∀ n, val (t n) ≤ sSup (val '' s) := fun n => hM.1 ⟨_, htMem n, rfl⟩
  have hvt : Tendsto (fun n => val (t n)) atTop (𝓝 (sSup (val '' s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hwt tendsto_const_nhds
      (fun n => (hValEq11 n) ▸ val_mono (htProp n)) hValTLeSup
  obtain ⟨b, htLeB, hvb⟩ := ValuedLattice.up t (monotone_nat_of_le_succ htLeSucc)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact hValTLeSup n⟩
  refine ⟨b, ⟨fun x hx => ?_, fun c hc => le_of_tendsto_val_of_forall_le htLeB hvb fun n => hc (htMem n)⟩,
    by rwa [tendsto_nhds_unique hvb hvt]⟩
  suffices h : ∀ n, val (t n) ≤ sSup (val '' s) - rel x b from
    le_of_rel_nonpos (by linarith [le_of_tendsto' hvt h])
  intro n
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx (t n) (htMem n)
  linarith [rel_anti_right x (htLeB n), rel_eq_val_sup_sub x (t n), val_mono (sup_le hxu htu),
    hM.1 ⟨u, hu, rfl⟩]
@[reducible] private def orderDualValuedLattice : ValuedLattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_sup_add_val_inf2 a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (ValuedLattice.val_sup_add_val_inf2 (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (ValuedLattice.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, hWitness⟩ := ValuedLattice.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, hWitness.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, hWitness⟩ := ValuedLattice.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, hWitness.neg⟩
theorem exists_glb_codirected {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty)
    (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  let _ := orderDualValuedLattice (L := L)
  obtain ⟨c, hc⟩ := hb
  obtain ⟨b, hb, hWitness⟩ := exists_lub_directed (L := Lᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs ne
    ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc ⟨x, hx, rfl⟩)⟩
  exact ⟨OrderDual.ofDual b, hb, fun _ ⟨x, hx, e⟩ => e ▸ val_mono (hb.1 hx), fun d hd =>
    neg_le_neg_iff.mp (hWitness.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hd ⟨x, hx, rfl⟩)))⟩
private theorem exists_is_lub_val_le_of_geometric_rel (v : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (v (k + 1)) (v k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range v) b ∧ val b ≤ val (v 0) + 2 * ε := by
  have bound : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := rel_anti_right (v (k + 1)) (le_partialSups v k)
      rw [rel_eq_val_sup_sub, sup_comm] at h1
      rw [show partialSups v (k + 1) = partialSups v k ⊔ v (k + 1) from partialSups_succ v k,
        pow_succ]
      linarith [h k]
  have bound' : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε := fun k => by
    linarith [bound k, (by positivity : 0 ≤ 2 * ε * (1 / 2 : ℝ) ^ k)]
  obtain ⟨b, hSupsLeB, hvb⟩ := ValuedLattice.up (partialSups v) (partialSups v).monotone
    ⟨_, by rintro _ ⟨k, rfl⟩; exact bound' k⟩
  refine ⟨b, ⟨?_, fun c hc => le_of_tendsto_val_of_forall_le hSupsLeB hvb fun k =>
    partialSups_le v k c fun j _ => hc ⟨j, rfl⟩⟩, le_of_tendsto' hvb bound'⟩
  rintro _ ⟨k, rfl⟩
  exact (le_partialSups v k).trans (hSupsLeB k)
theorem importedComplete : @CompleteSpace L (metricSpace2 (L := L)).toUniformSpace := by
  let _ := metricSpace2 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  change ∀ N n m, N ≤ n → N ≤ m → dist2 (u n) (u m) < _ at hu
  have tail : ∀ N, ∃ j, IsLUB (Set.range fun k => u (N + k)) j ∧
      val j ≤ val (u N) + 2 * (1 / 2) ^ N := fun N =>
    exists_is_lub_val_le_of_geometric_rel (fun k => u (N + k)) (by positivity) fun k => by
      refine (rel_le_valDist _ _).trans (le_of_lt ?_)
      rw [← pow_add]
      exact hu (N + k) _ _ (by omega) le_rfl
  choose j hj using tail
  have hanti : Antitone j := antitone_nat_of_succ_le fun N => (hj (N + 1)).1.2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj N).1.1 ⟨k + 1, by dsimp only; congr 1; omega⟩)
  have hULeJ : ∀ n, u n ≤ j n := fun n => by simpa using (hj n).1.1 ⟨0, rfl⟩
  have hValU0SubLe : ∀ n, val (u 0) - 1 ≤ val (j n) := fun n => by
    linarith [hu 0 n 0 n.zero_le le_rfl, pow_zero (1 / 2 : ℝ),
      (abs_le.mp (abs_val_sub_le_valDist (u n) (u 0))).1, val_mono (hULeJ n)]
  obtain ⟨x, hxj, hvx⟩ := ValuedLattice.down j hanti ⟨_, by rintro _ ⟨n, rfl⟩; exact hValU0SubLe n⟩
  have hg : Tendsto (fun n => 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).add (hvx.sub_const (val x))
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun n => valDist_nonneg _ _) (fun n => ?_) hg⟩
  change dist2 _ _ ≤ _
  linarith [valDist_triangle (u n) (j n) x, valDist_of_le (hULeJ n), valDist_comm (j n) x, valDist_of_le (hxj n),
    (hj n).2]
theorem exists_limit_of_cauchy (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, dist2 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => dist2 (a n) b) atTop (𝓝 0) := by
  let _ := metricSpace2 (L := L)
  have _ : CompleteSpace L := importedComplete
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h : CauchySeq a)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.mp hb⟩
theorem le_of_tendsto_of_le {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => dist2 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => dist2 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  linarith [rel_triangle x (a i) y, rel_triangle (a i) (b i) y, rel_eq_zero_of_le hi, rel_le_valDist x (a i),
    valDist_comm x (a i), rel_le_valDist (b i) y]
theorem exists_isLUB2 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hm : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exists_lub_directed (directedOn_range.mpr hm.directed_le) (Set.range_nonempty _)
    ⟨val ⊤, by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact val_mono le_top⟩
  refine ⟨b, fun x hx => hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc => hb.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup_le fun i _ => hc i.2
theorem exists_isGLB [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b := by
  obtain ⟨b, hb⟩ := exists_isLUB2 (lowerBounds s)
  exact ⟨b, isLUB_lowerBounds.mp hb⟩
def valClosure (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, dist2 a b < ε}
theorem subset_valClosure (s : Set L) : s ⊆ valClosure s := by
  intro a ha ε hε
  exact ⟨a, ha, by rw [valDist_self]; exact hε⟩
theorem valClosure_idem (s : Set L) : valClosure (valClosure s) = valClosure s := by
  refine Set.Subset.antisymm (fun a ha ε hε => ?_) (subset_valClosure _)
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [valDist_triangle a b c]⟩
theorem supClosed_valClosure {s : Set L} (h : SupClosed s) : SupClosed (valClosure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e2 := valDist_sup_le b b' a'
  rw [sup_comm b a', sup_comm b' a'] at e2
  linarith [valDist_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), valDist_sup_le a a' b]
theorem infClosed_valClosure {s : Set L} (h : InfClosed s) : InfClosed (valClosure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊓ b', h ha' hb', ?_⟩
  have e2 := valDist_inf_le b b' a'
  rw [inf_comm b a', inf_comm b' a'] at e2
  linarith [valDist_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), valDist_inf_le a a' b]
end ValuedLattice
namespace CompleteValuedLattice
@[reducible] def toCompleteValued (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ValuedLattice L]
    (h : val (⊥ : L) = 0) :
    CompleteValuedLattice L where
  __ := i
  __ := j
  sSup s := (ValuedLattice.exists_isLUB2 s).choose
  sInf s := (ValuedLattice.exists_isGLB s).choose
  isLUB_sSup s := (ValuedLattice.exists_isLUB2 s).choose_spec
  isGLB_sInf s := (ValuedLattice.exists_isGLB s).choose_spec
  toValuedLattice := v
  val_bot := h
variable {L : Type*} [CompleteValuedLattice L]
theorem val_nonneg (a : L) : 0 ≤ val a := val_bot (L := L) ▸ ValuedLattice.val_mono bot_le
theorem val_le_total (a : L) : val a ≤ mass2 L := ValuedLattice.val_mono le_top
theorem total_nonneg : 0 ≤ mass2 L := val_nonneg ⊤
theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (ValuedLattice.eq_of_le_of_val_le bot_le (by rw [val_bot]; exact h)).symm
theorem eq_top_of_total_le {a : L} (h : mass2 L ≤ val a) : a = ⊤ := ValuedLattice.eq_of_le_of_val_le le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUB_val_iSup (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := ValuedLattice.exists_lub_directed (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨mass2 L, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact val_le_total _⟩
  obtain rfl : b = ⨆ i, a i := hb.unique isLUB_iSup
  rwa [← Set.range_comp] at hvb
theorem isGLB_val_iInf (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := ValuedLattice.exists_glb_codirected (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact val_nonneg _⟩
  obtain rfl : b = ⨅ i, a i := hb.unique isGLB_iInf
  rwa [← Set.range_comp] at hvb
omit [Nonempty ι] in
private theorem nonpos_of_le_mul_arbitrarily_small {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hs : ∀ δ > 0, ∃ i, d i < δ) {r C : ℝ} (h : ∀ i, r ≤ C * d i) : r ≤ 0 := by
  refine le_of_not_gt fun hr => ?_
  obtain ⟨i, hi⟩ := hs (r / (|C| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) (h0 i), h0 i, abs_nonneg C]
theorem map_iSup_directed {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (ValuedLattice.eq_of_le_of_val_le (iSup_le fun i => hf (le_iSup a i))
    (sub_nonpos.mp ?_)).symm
  have hl := isLUB_val_iSup h
  refine nonpos_of_le_mul_arbitrarily_small (d := fun i => val (⨆ i, a i) - val (a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := hl.exists_between (sub_lt_self _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [hWitness _ _ (le_iSup a i), ValuedLattice.val_mono (le_iSup (fun i => f (a i)) i)]
theorem map_iInf_directed {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine ValuedLattice.eq_of_le_of_val_le (le_iInf fun i => hf (iInf_le a i)) (sub_nonpos.mp ?_)
  have hl := isGLB_val_iInf h
  refine nonpos_of_le_mul_arbitrarily_small (d := fun i => val (a i) - val (⨅ i, a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hl.exists_between (lt_add_of_pos_right _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [hWitness _ _ (iInf_le a i), ValuedLattice.val_mono (iInf_le (fun i => f (a i)) i)]
theorem inf_iSup_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  map_iSup_directed (f := (b ⊓ ·)) (C := 1) (fun _ _ hxy => inf_le_inf_left b hxy)
    (fun x y hyx => by
      have := ValuedLattice.valDist_inf_le y x b
      rw [inf_comm y, inf_comm x, ValuedLattice.valDist_of_le hyx,
        ValuedLattice.valDist_of_le (inf_le_inf_left b hyx)] at this
      linarith) h
theorem sup_iInf_directed (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  map_iInf_directed (f := (b ⊔ ·)) (C := 1) (fun _ _ hxy => sup_le_sup_left hxy b)
    (fun x y hyx => by
      have := ValuedLattice.valDist_sup_le y x b
      rw [sup_comm y, sup_comm x, ValuedLattice.valDist_of_le hyx,
        ValuedLattice.valDist_of_le (sup_le_sup_left hyx b)] at this
      linarith) h
end Directed
theorem tendsto_val_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => ValuedLattice.val_mono (h hij)) (isLUB_val_iSup h.directed_le)
theorem tendsto_val_iInf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => ValuedLattice.val_mono (h hij)) (isGLB_val_iInf h.directed_ge)
theorem exists_finset_val_iSup_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  classical
  have hm : Monotone fun t : Finset ι => t.sup a := fun _ _ h => Finset.sup_mono h
  have e : (⨆ t : Finset ι, t.sup a) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨t, rfl⟩, ht, -⟩ :=
    (isLUB_val_iSup hm.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨t, by rw [← e]; linarith⟩
theorem exists_finset_val_iInf_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  classical
  have hm : Antitone fun t : Finset ι => t.inf a := fun _ _ h => Finset.inf_mono h
  have e : (⨅ t : Finset ι, t.inf a) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf, ← iInf_eq_iInf_finset]
  obtain ⟨_, ⟨t, rfl⟩, -, ht⟩ :=
    (isGLB_val_iInf hm.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨t, by rwa [e] at ht⟩
theorem exists_upper_limit_Icc {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩,
    fun n => le_iSup (fun n => (c n).1) n,
    (tendsto_val_iSup (fun _ _ hij => h hij)).sub_const (val b)⟩
theorem exists_lower_limit_Icc {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    fun n => iInf_le (fun n => (c n).1) n,
    (tendsto_val_iInf (fun _ _ hij => h hij)).sub_const (val b)⟩
@[reducible] def iccValuedLattice (b a : L) : ValuedLattice (Set.Icc b a) where
  val c := val c.1 - val b
  val_sup_add_val_inf2 c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [ValuedLattice.val_sup_add_val_inf2 c.1 d.1]
  strict _ _ h := sub_lt_sub_right (ValuedLattice.strict (L := L) h) _
  up c h _ := exists_upper_limit_Icc c h
  down c h _ := exists_lower_limit_Icc c h
instance instIccValued (b a : L) [Fact (b ≤ a)] : CompleteValuedLattice (Set.Icc b a) :=
  @toCompleteValued (Set.Icc b a) _ _ (iccValuedLattice b a) (sub_self (val b))
theorem val_Icc {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CompleteValuedLattice
theorem sup_inf_sup_antitone_prod {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  UltraproductTheory.sup_inf_sup_eq_prod_sup hx hy s t
end AuxiliaryTheory
