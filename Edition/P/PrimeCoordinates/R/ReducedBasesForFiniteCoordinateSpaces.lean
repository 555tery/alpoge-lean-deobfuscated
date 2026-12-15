/- Reading edition
Develops reduction modulo p for finitary linear transformations over prime power rings and
constructs bases adapted to subspaces, pairs of subspaces, and kernels.
-/

module

public import P.PrimeCoordinates.S.SubspaceIndexedLiftSums
public import P.PrimeCoordinates.F.FinitaryCoordinateSubspaces

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : LinearGroup p j} {s s' : Finset ℕ} {ExpansionTermIndex auxSpace :
    Submodule (ZMod p) (CoordSpace p)}

namespace MixedLift
theorem twice_last_radius_le_twice_total (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def weightLevelSet : LinearGroup p j →* finitaryLinearGroup (ZMod p) := (exists_surjective_group_reduction (p := p) (n := j)).choose
theorem group_reduction_apply (g : LinearGroup p j) (a : LevelVector p j) : (weightLevelSet g).1 (reduceCoeffs a) =
    reduceCoeffs (g.1 a) :=
  (exists_surjective_group_reduction (p := p) (n := j)).choose_spec.2.1 g a
theorem nonempty_lift_int {h : finitaryLinearGroup (ZMod p)} (hh : finitaryLinearGroup.Support2 h d) : ∃ g :
    LinearGroup p j, weightLevelSet g = h ∧ finitaryLinearGroup.Support2 g d :=
  (exists_surjective_group_reduction (p := p) (n := j)).choose_spec.2.2 h d hh

theorem slot_compression_zero_nat_cast2 (n : ℕ) : slotCompression p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [slotCompression, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem digit_zero_cast_val2 (x : ZMod p) : slotCompression p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [slot_compression_zero_nat_cast2, ZMod.natCast_zmod_val]
theorem reduce_coeffs_apply (a : LevelVector p j) (l : ℕ) : reduceCoeffs a l = slotCompression p 0 (a l) := rfl
theorem reduce_coeffs_basis (l : ℕ) : reduceCoeffs (basisVector l : LevelVector p j) = Finsupp.single l 1 := by
  rw [reduceCoeffs, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), slot_compression_zero_nat_cast2, Nat.cast_one]
theorem reduce_coeffs_add (a b : LevelVector p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b :=
    Finsupp.ext fun _ => digit_zero_add _ _
theorem reduce_coeffs_smul (c : ZMod (p ^ (j + 1))) (a : LevelVector p j) : reduceCoeffs (c • a) =
    slotCompression p 0 c • reduceCoeffs a :=
  Finsupp.ext fun _ => digit_zero_mul _ _
theorem reduce_coeffs_surjective : Function.Surjective (reduceCoeffs : LevelVector p j → CoordSpace p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => digit_zero_cast_val2 (v l)⟩
theorem reduce_coeffs_mem_supported {a : LevelVector p j} (h : a.support ⊆ s) : reduceCoeffs a ∈ toFamily2 (ZMod p) s :=
  survives_mem_subFamily.2 (Finsupp.support_mapRange.trans h)
theorem group_reduction_basis (g : LinearGroup p j) (l : ℕ) : (weightLevelSet g).1 (Finsupp.single l 1) =
    reduceCoeffs (survives g l) := by
  rw [← group_reduction_apply, reduce_coeffs_basis]
theorem reduce_basis_image_ne_zero (g : LinearGroup p j) (l : ℕ) : reduceCoeffs (survives g l) ≠ 0 := by
  rw [← group_reduction_basis]
  simp
theorem group_reduction_supported_on (hg : finitaryLinearGroup.Support2 g d) : finitaryLinearGroup.Support2 (weightLevelSet g) d :=
  ⟨fun l hl => by rw [group_reduction_basis, survives, hg.1 l hl, reduce_coeffs_basis],
    fun l hl => by rw [group_reduction_basis]; exact survives_mem_subFamily.1 (reduce_coeffs_mem_supported (hg.2 l hl))⟩
theorem coordinate_space_mono {d d' : ℕ} (h : d ≤ d') : firstCoordsSubmodule p d ≤ firstCoordsSubmodule p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem adapted_basis_iff : IsAdaptedBasis g s d ExpansionTermIndex ↔
    finitaryLinearGroup.Support2 g d ∧ s ⊆ Finset.range d ∧ ExpansionTermIndex = (toFamily2 (ZMod p) s).map
        (weightLevelSet g).1.toLinearMap := by
  simp only [IsAdaptedBasis, toFamily_eq_span_single, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, group_reduction_basis]
theorem adapted_basis_range (hg : finitaryLinearGroup.Support2 g d) : IsAdaptedBasis g (Finset.range d) d (firstCoordsSubmodule p d) :=
  adapted_basis_iff.2 ⟨hg, subset_rfl, (map_range_eq_of_supportedOn (group_reduction_supported_on hg)).symm⟩
theorem adapted_basis_empty (hg : finitaryLinearGroup.Support2 g d) : IsAdaptedBasis g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem adapted_basis_singleton (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) :
    IsAdaptedBasis g {i} d (Submodule.span (ZMod p) {reduceCoeffs (survives g i)}) := ⟨hg, by simpa using hi, by simp⟩
end MixedLift
open MixedLift

namespace IsAdaptedBasis
theorem finrank_eq_card2 (h : IsAdaptedBasis g s d ExpansionTermIndex) : Module.finrank (ZMod p) ExpansionTermIndex = s.card := by
  rw [(adapted_basis_iff.1 h).2.2, LinearEquiv.finrank_map_eq, finrank_toFamily]
theorem mono (h : IsAdaptedBasis g s d ExpansionTermIndex) {d' : ℕ} (hd : d ≤ d') : IsAdaptedBasis g s d' ExpansionTermIndex :=
  ⟨supportedOn_mono2 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem sup2 (h : IsAdaptedBasis g s d ExpansionTermIndex) (h' : IsAdaptedBasis g s' d auxSpace) :
    IsAdaptedBasis g (s ∪ s') d (ExpansionTermIndex ⊔ auxSpace) := by
  refine adapted_basis_iff.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(adapted_basis_iff.1 h).2.2, (adapted_basis_iff.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem inf2 (h : IsAdaptedBasis g s d ExpansionTermIndex) (h' : IsAdaptedBasis g s' d auxSpace) :
    IsAdaptedBasis g (s ∩ s') d (ExpansionTermIndex ⊓ auxSpace) := by
  refine adapted_basis_iff.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(adapted_basis_iff.1 h).2.2, (adapted_basis_iff.1 h').2.2, ← Submodule.map_inf _ (weightLevelSet g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : IsAdaptedBasis g s d ExpansionTermIndex) (hg : finitaryLinearGroup.Support2 g' d) (e : ∀ a,
    reduceCoeffs a ∈ ExpansionTermIndex ↔ reduceCoeffs (g'.1 a) ∈ auxSpace) :
    IsAdaptedBasis (g' * g) s d auxSpace := by
  refine adapted_basis_iff.2 ⟨supportedOn_mul hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := reduce_coeffs_surjective (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (adapted_basis_iff.1 h).2.2, ← group_reduction_apply, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (weightLevelSet g').1.injective.eq_iff.symm
end IsAdaptedBasis

theorem exists_common_adapted_basis {ExpansionTermIndex auxSpace : Submodule (ZMod p) (CoordSpace p)} {d :
    ℕ} (h : ExpansionTermIndex ≤ firstCoordsSubmodule p d) (h' : auxSpace ≤ firstCoordsSubmodule p d) :
    ∃ (g : LinearGroup p j) (s s' : Finset ℕ), IsAdaptedBasis g s d ExpansionTermIndex ∧ IsAdaptedBasis g s' d auxSpace ∧
        IsAdaptedBasis g (s ∪ s') d (ExpansionTermIndex ⊔ auxSpace) ∧
      IsAdaptedBasis g (s ∩ s') d (ExpansionTermIndex ⊓ auxSpace) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := exists_common_coordinate_change h h'
  obtain ⟨g, rfl, hg⟩ := nonempty_lift_int (j := j) hk
  have a := adapted_basis_iff.2 ⟨hg, hs, e⟩
  have a' := adapted_basis_iff.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.sup2 a', a.inf2 a'⟩
theorem exists_adapted_basis {ExpansionTermIndex : Submodule (ZMod p) (CoordSpace p)} {d : ℕ} (h :
    ExpansionTermIndex ≤ firstCoordsSubmodule p d) :
    ∃ (g : LinearGroup p j) (s : Finset ℕ), IsAdaptedBasis g s d ExpansionTermIndex :=
  let ⟨g, s, _, a, _⟩ := exists_common_adapted_basis (j := j) h h
  ⟨g, s, a⟩

namespace MixedLift
theorem exists_adapted_basis_with_vector (h : ExpansionTermIndex ≤ firstCoordsSubmodule p d) {a : LevelVector p j}
    (ha : reduceCoeffs a ≠ 0) (hSupportSubset5 : a.support ⊆ Finset.range d) :
    ∃ (g : LinearGroup p j) (s : Finset ℕ) (i : ℕ), IsAdaptedBasis g s d ExpansionTermIndex ∧ i < d ∧ survives g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := exists_common_adapted_basis (j := j) (auxSpace := Submodule.span (ZMod p) {reduceCoeffs a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (reduce_coeffs_mem_supported hSupportSubset5)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrank_eq_card2.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {reduceCoeffs a} = Submodule.span (ZMod p) {reduceCoeffs (survives g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have hImageEqSmulSingle : reduceCoeffs v = c • Finsupp.single i 1 := (weightLevelSet g).1.injective
      (by rw [group_reduction_apply, map_smul, group_reduction_basis, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - basisVector i)) := by
    have : slotCompression p 0 (v i) = c := by simpa [reduce_coeffs_apply] using congrArg (· i) hImageEqSmulSingle
    rw [isUnit_iff_digit_zero_ne_zero]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (basisVector l : LevelVector p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := finitaryDilatransvection _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : finitaryLinearGroup.Support2 k d := supportedOn_dilatransvection _ _ fin
    (sub_mem (mem_of_map_mem_of_supportedOn hs.1 (survives_mem_subFamily.2 hSupportSubset5)) (single_mem_toFamily
        (Finset.mem_range.2 hi)))
  have self : survives (g * k) i = g.1 v := congrArg g.1 (by simp [k, finitaryDilatransvection_apply])
  have other : ∀ l ≠ i, survives (g * k) l = survives g l := fun l hl => congrArg g.1 (by
    simp [k, finitaryDilatransvection_apply, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨supportedOn_mul hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem exists_matrix_coordinate_vectors (h : IsAdaptedBasis g s d ExpansionTermIndex) (h' : IsAdaptedBasis g' s' d ExpansionTermIndex) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → slotCompression p 0 (M α β) = 0) ∧
      ∀ α, survives g' (π α) = ∑ β, M α β • survives g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrank_eq_card2, ← h'.finrank_eq_card2])
  have hk := supportedOn_mul (supportedOn_inv h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, isUnit_permuted_coordinate_matrix hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : reduceCoeffs (survives g' (e.extendSubtype α)) ∈ ExpansionTermIndex :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (adapted_basis_iff.1 h).2.2.le mem
    rw [survives, ← back, ← group_reduction_apply] at ex
    rw [(weightLevelSet g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (survives_mem_subFamily.1 hx hm)
  · rw [survives, ← back, eq_sum_single_of_mem_range (map_mem_of_supportedOn hk (single_mem_toFamily
      (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem exists_sparse_kernel_basis {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : ∃ (g : LinearGroup p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, survives g l = basisVector l) ∧ survives g i = basisVector i ∧
    (∀ l, (survives g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → IsAdaptedBasis g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ firstCoordsSubmodule p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (basisVector l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (basisVector l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (basisVector i) = 0 := by simp [hψ, c]
  have hPsiZeroBeyond : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (basisVector l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := finitaryDilatransvection ψ (basisVector i) (by simp [self]) (eventually_atTop.2 ⟨_, hPsiZeroBeyond _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, survives g l = basisVector l + ψ (basisVector l) • basisVector i := fun l => finitaryDilatransvection_apply _ _ _
  have gi : survives g i = basisVector i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact survives_mem_subFamily.1 (add_mem (single_mem_toFamily (by simp)) (Submodule.smul_mem _ _ (single_mem_toFamily (by simp))))
  have hGDCondition : finitaryLinearGroup.Support2 g d := supportedOn_dilatransvection _ _ (hPsiZeroBeyond d hd)
      (single_mem_toFamily (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((weightLevelSet g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (weightLevelSet g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((weightLevelSet g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [group_reduction_basis, hg, reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_basis, reduce_coeffs_basis,
        hψ, digit_zero_cast_val2, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine adapted_basis_iff.2 ⟨hGDCondition, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (weightLevelSet g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, survives_mem_subFamily.2 (Finset.subset_erase.2 ⟨survives_mem_subFamily.1
      (mem_of_map_mem_of_supportedOn (group_reduction_supported_on hGDCondition) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (weightLevelSet g).1.injective e
    have := Finset.subset_erase.1 (survives_mem_subFamily.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, map_mem_of_supportedOn (group_reduction_supported_on hGDCondition)
        (survives_mem_subFamily.2 this.1)⟩
end MixedLift

end AuxiliaryTheory.PrimeCoordinates
