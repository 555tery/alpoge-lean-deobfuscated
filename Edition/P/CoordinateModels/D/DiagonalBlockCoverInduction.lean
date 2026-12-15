/- Reading edition
Uses finite chains of covers to diagonalize blocks supported on initial coordinates and
derive an induction principle that increments one diagonal level at a time.
-/

module
public import P.CoordinateModels.S.SubmodulesModPowerPrime
import P.CoordinateModels.D.DiagonalBlockCoverReduction

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {N N₀ : Condition p m}

private theorem cover_chain_of_le_fg (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (LevelVector p m)).Finite := fg_iff_finite.1 hN
  refine DiagonalBlocks.reflTransGen_covBy_of_finite_Icc (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem low_eq_diagonal_one (d : ℕ) : low p m d = diagonal2 (1 : LinearGroup p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, DiagonalBlocks.gen (1 : LinearGroup p m) (fun _ => m + 1) l = basisVector l := fun l => by
    rw [DiagonalBlocks.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (DiagonalBlocks.diagonal_le_iff_gen_mem.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (DiagonalBlocks.gen_mem_diagonal 1 _ ⟨l, hl⟩)

theorem exists_nat_cutoff_of_le_atTop {d : ℕ} (h : N ≤ low p m d) : ∃ (g : LinearGroup p m) (j : Fin d → ℕ),
    finitaryLinearGroup.Support2 g d ∧ finitaryLinearGroup.Support2 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = diagonal2 g j := by
  have chain := cover_chain_of_le_fg (low_fg d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, MixedLift.one_supported_in_range d, MixedLift.supportedOn_inv (MixedLift.one_supported_in_range d),
      fun _ => le_rfl, low_eq_diagonal_one d⟩
  | head cast_val_of_dvd _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := DiagonalBlocks.covBy_diagonal_change_basis hj cast_val_of_dvd
    refine ⟨g * g', _, MixedLift.supportedOn_mul hg hg', MixedLift.supportedOn_inv (MixedLift.supportedOn_mul hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem isTame.exists_splitting_of_ker_le_range (h : isTame N) : ∃ g, Split2 g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := exists_nat_cutoff_of_le_atTop hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := exists_nat_cutoff_of_le_atTop (N := N ⊓ low p m d) inf_le_right
    have target_matches : eventually_low_gap_top g d = eventually_low_gap_top 1 d := congrArg (Submodule.span _)
        (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [target_matches, ← eq]; exact eq_low_sup_tail hd)⟩

theorem fg_diagonal_increment_induction (hN : N.FG) (le : N₀ ≤ N) {P : Condition p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : LinearGroup p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ diagonal2 g j →
      P (diagonal2 g j) → P (diagonal2 g (Function.update j l (j l + 1)))) : P N := by
  have chain := cover_chain_of_le_fg hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain cast_val_of_dvd ih =>
    have below := ih (fg_of_le hN cast_val_of_dvd.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := exists_nat_cutoff_of_le_atTop hd
    obtain ⟨g', l, -, pos, target_matches, rfl⟩ := DiagonalBlocks.covBy_diagonal_change_basis hj cast_val_of_dvd
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← target_matches] at up

end AuxiliaryTheory.CoordinateModels
