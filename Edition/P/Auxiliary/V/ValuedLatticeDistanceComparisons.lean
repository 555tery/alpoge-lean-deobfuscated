/- Reading edition
For complete valued lattices, compares relative valuations with lattice distance and shows
related pairs shrink distances. Valuation-preserving monotone extensions exist and split
disjoint sums as joins.
-/

module

public import P.Auxiliary.D.DenseExtensionsBetweenValuedLattices

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory

namespace ValuedLattice
variable {L L' : Type*} [Lattice L] [ValuedLattice L] [Lattice L'] [ValuedLattice L']

theorem rel_le_dist2 (a b : L) : rel a b ≤ dist2 a b := by linarith [valDist_eq_rel_add_rel a b, rel_nonneg b a]

theorem rel_le_rel_add_dist (a b a' b' : L) : rel a b ≤ rel a' b' + dist2 a a' + dist2 b b' := by
  linarith [rel_triangle a a' b, rel_triangle a' b' b, rel_le_dist2 a a', rel_le_dist2 b' b, valDist_comm b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'})
include short

theorem dist_le_of_related {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : dist2 a' b' ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem exists_dist_le_related (a : L) : ∃ c : L', ∀ x x', P x x' → dist2 c x' ≤ dist2 a x := by
  choose b hb controlled_approx_of_same_point using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_limit_of_cauchy b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [dist_le_of_related short (hb' m) (hb' n), valDist_triangle (b m) a (b n), valDist_comm (b m) a,
        controlled_approx_of_same_point m, controlled_approx_of_same_point n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (dist2 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [dist_le_of_related short (hb' n) hx, valDist_triangle c (b' n) x', valDist_comm c (b' n), valDist_triangle (b n) a x,
    valDist_comm (b n) a, controlled_approx_of_same_point n]

theorem exists_monotone_extension (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using exists_dist_le_related short dense
  refine ⟨⟨f, fun a b hab => le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    eq_of_valDist_eq_zero (le_antisymm ((hf a a a' h).trans_eq (valDist_self a)) (valDist_nonneg _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, controlled_approx_of_same_point⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hyClose⟩ := dense b (ε / 4) (by positivity)
    linarith [rel_le_rel_add_dist (f a) (f b) x' y', short hx hy, rel_le_rel_add_dist x y a b, rel_eq_zero_of_le hab, hf a x x' hx,
      hf b y y' hy, valDist_comm x a, valDist_comm y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, controlled_approx_of_same_point⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le_valDist (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le_valDist a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem le_of_dense {s : Set L} (dense : ∀ a, a ∈ valClosure s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, dist2 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, controlled_approx_of_same_point⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [controlled_approx_of_same_point b hab, h b hb]

end ValuedLattice

namespace CompleteValuedLattice
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem eq_sup_of_disjoint_val_le {f : L → L'} (hf : Monotone f) (hWitness : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (ValuedLattice.eq_of_le_of_val_le (sup_le (hf ha) (hf hb)) ?_).symm
  have := ValuedLattice.val_sup_add_val_inf2 (f a) (f b)
  rw [ind.eq_bot, val_bot, hWitness, hWitness] at this
  rw [hWitness]
  linarith

end CompleteValuedLattice

end AuxiliaryTheory
