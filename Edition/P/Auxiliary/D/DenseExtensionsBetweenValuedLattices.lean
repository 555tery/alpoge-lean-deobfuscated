/- Reading edition
Proves nonexpansiveness from valuation increment bounds and extends a dense relation
preserving valuations and meets to a map with the same preservation properties.
-/

module

public import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory

namespace ValuedLattice
variable {L L' L'' : Type*} [Lattice L] [ValuedLattice L] [Lattice L'] [ValuedLattice L'] [Lattice L''] [ValuedLattice L'']

theorem dist_le_of_val_sub_le {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : dist2 (f a) (f b) ≤ dist2 a b :=
  (sub_le_sub (val_mono (hf.le_map_sup a b)) (val_mono (hf.map_inf_le a b))).trans (hWitness _ _ inf_le_sup)

theorem eq_of_agree_on_dense {s : Set L} (dense : ∀ a, a ∈ valClosure s) {f g : L → L'} (hf : ∀ a b, dist2 (f a) (f b) ≤ dist2 a b)
    (hg : ∀ a b, dist2 (g a) (g b) ≤ dist2 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_valDist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valDist_nonneg _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := valDist_triangle (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, valDist_comm] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'})
include val_eq inf

theorem dist_eq_of_related {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : dist2 a' b' = dist2 a b := by
  rw [dist_eq_val_sub_two_inf, dist_eq_val_sub_two_inf, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem exists_dist_le_for_related_points (a : L) : ∃ c : L', ∀ x x', P x x' → dist2 c x' ≤ dist2 a x := by
  choose b hb controlled_approx_of_same_point using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_limit_of_cauchy b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [dist_eq_of_related val_eq inf (hb' m) (hb' n)]
    linarith [valDist_triangle (b m) a (b n), valDist_comm (b m) a, controlled_approx_of_same_point m,
        controlled_approx_of_same_point n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (dist2 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := dist_eq_of_related val_eq inf (hb' n) hx
  linarith [valDist_triangle c (b' n) x', valDist_comm c (b' n), valDist_triangle (b n) a x, valDist_comm (b n) a,
      controlled_approx_of_same_point n]

theorem reduction_baseChange : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using exists_dist_le_for_related_points val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_valDist_eq_zero (le_antisymm ((hf a a a' h).trans_eq (valDist_self a)) (valDist_nonneg _ _))
  have hDistNonincreasing : ∀ a b, dist2 (f a) (f b) ≤ dist2 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, controlled_approx_of_same_point⟩ := dense b (ε / 2) (half_pos hε)
    linarith [valDist_triangle (f a) x' (f b), valDist_comm x' (f b), hf a x x' hx, hf b x x' hx, valDist_triangle a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, controlled_approx_of_same_point⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le_valDist (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le_valDist a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine eq_of_agree_on_dense dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (hDistNonincreasing _ _).trans (valDist_inf_le ..)) (fun _ _ => (valDist_inf_le ..).trans (hDistNonincreasing _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine eq_of_agree_on_dense dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (hDistNonincreasing _ _).trans (valDist_inf_le ..)) (fun _ _ => (valDist_inf_le ..).trans (hDistNonincreasing _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end ValuedLattice

end AuxiliaryTheory
