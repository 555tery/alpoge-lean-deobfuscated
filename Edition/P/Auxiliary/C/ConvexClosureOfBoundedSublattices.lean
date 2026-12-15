/- Reading edition
Uses approximation by directed suprema to establish geodesic convexity of the closure of a
nonempty bounded sublattice stable under tensor powers.
-/

module

public import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
public import P.Auxiliary.C.ClosedSystemIsometricGroupActions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem ValuedLattice.exists_val_sub_lt_of_isLUB {L : Type*} [Lattice L] [ValuedLattice L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hBoundSpec⟩ := ValuedLattice.exists_lub_directed dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => ValuedLattice.val_mono (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hBoundSpec.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace Closed2
variable {T : Closed2}

structure BoundedTensorSublattice (T : Closed2) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.Bounded2 n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  scale2 : ∀ n ∈ P, ∀ ϑ, T.scale2 ϑ n ∈ P
  ne : P.Nonempty

theorem origin_mem_lattice : T.o ∈ T.L Unit := pow_unit T.o ▸ T.base_mem_closed Unit
theorem origin_mem_C : T.o ∈ T.C Unit := T.closure3 Unit origin_mem_lattice

theorem Bounded2.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded2 n φ) (le : φ ≤ φ') : T.Bounded2 n φ' :=
  ⟨(shift_antitone le origin_mem_C).trans h.1, h.2.trans (shift_antitone (neg_le_neg le) origin_mem_C)⟩

theorem rel_toReal_eq_volume_sub {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toMeasuredLattice.volume3 S - T.toMeasuredLattice.volume3 S' := by
  rw [← stepIndex_eq_volume_sub hS hS', stepIndex, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

theorem shift_pt (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale2 (-s) x.pt.1 := by
  rw [T.tensorPowEqShift, neg_neg]
  rfl

theorem GroupAction2.app_isLUB_eq {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.app_le_app_iff g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.app_le_app_iff g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.app_le_app_iff g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace BoundedTensorSublattice
variable {P : Set (T.Sub Unit)} (h : T.BoundedTensorSublattice P)
include h

theorem mem_closure_of_isLUB_below {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale2 (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, hIndexSpec⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, hPsiPos, hψ, hPhiZeroLePsi⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.Bounded2 n ψ := fun n h₁ h₂ =>
    ⟨(shift_antitone hPhiZeroLePsi origin_mem_C).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (shift_antitone
        (neg_le_neg hψ) origin_mem_C)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le hIndexSpec⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have hNonempty2 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, hIndexSpec⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    ValuedLattice.exists_val_sub_lt_of_isLUB dir hNonempty2 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := exists_point_of_bounded n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (dist_sq_le_of_bounded x x' (bdd _ hIndexSpec le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_eq_zero_of_le up, rel_toReal_eq_volume_sub x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem geodesic_mem_closure {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    interp x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := ImportedChain.isLUB_geodesic_pt x x' hτ
  have mem : ∀ s : ℝ, (ShiftValuedLattice.shift (τ * s) x.pt ⊓ ShiftValuedLattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shift_pt (τ * s) x ▸ h.scale2 _ hx _) _ (shift_pt (-(1 - τ) * s) x' ▸ h.scale2 _ hx' _)
  refine h.mem_closure_of_isLUB_below (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, shift_mem_lattice _ origin_mem_lattice⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotone_shift_pt (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftValuedLattice.shift_zero2] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotone_shift_pt (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftValuedLattice.shift_zero2] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem closure_closed_convex_nonempty : ClosedConvexSet (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, hTendsto2⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', hTendstoPrime⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendsto_geodesic hTendsto2 hTendstoPrime tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.geodesic_mem_closure (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := exists_point_of_bounded (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem mem_closure_zero_degree_points {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toMeasuredLattice.volume3 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toMeasuredLattice.volume3 x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftValuedLattice.rank (T.L Unit) = 1 := Nat.cast_one
  have volume3 : Tendsto (fun i => (a i).volume3) atTop (𝓝 0) := h0 ▸ (ImportedChain.continuous_volume.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).volume3)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using volume3.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, ImportedChain.dist_shift_sq, rank]
    simp
  · exact (shift_pt _ _ ▸ h.scale2 _ (ha i) _ :)
  · change ((a i).shift (-(a i).volume3)).volume3 = 0
    rw [ImportedChain.volume_shift2, rank, mul_one, add_neg_cancel]
end BoundedTensorSublattice

end Closed2
end AuxiliaryTheory
