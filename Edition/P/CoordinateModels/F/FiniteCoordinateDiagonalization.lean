/- Reading edition
Expands vectors supported on initial coordinates, proves mutual determination under
supported basis changes and gives diagonal presentations of finitely generated submodules.
-/

module
public import P.CoordinateModels.C.CoordinateRandomVariablesOfBlocks

@[expose] public section
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedCoordinateSums
open PrimeCoordinates
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : LinearGroup p m} {d : ℕ} {a : LevelVector p m}

theorem mem_low_iff : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem eq_sum_basis_of_mem_low (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • basisVector l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [mem_low_iff.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem eval_eq_sum_transformed_basis (h : g.1.symm a ∈ low p m d) :
    coordForm ι a = fun ω => ∑ l : Fin d, g.1.symm a l * coordForm ι (PrimeCoordinates.survives g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → LevelVector p m), coordForm ι (∑ l ∈ s, b l) = fun ω =>
      ∑ l ∈ s, coordForm ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [tripleForm]
    | insert l s hl ih => simp only [Finset.sum_insert hl, linear_form_add, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • PrimeCoordinates.survives g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, eq_sum_basis_of_mem_low h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [linear_form_smul]

theorem map_mem_low_of_supported (hg : finitaryLinearGroup.Support2 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [eq_sum_basis_of_mem_low h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem low_eq_diagonal (hg : finitaryLinearGroup.Support2 g d) (hg' : finitaryLinearGroup.Support2 g⁻¹ d) :
    low p m d = diagonal2 g fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_diagonal_iff fun _ => le_rfl, ← mem_low_iff]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨map_mem_low_of_supported hg', fun h => g.1.apply_symm_apply a ▸ map_mem_low_of_supported hg h⟩

theorem initial_coords_mutually_determined (hg : finitaryLinearGroup.Support2 g d) (hg' : finitaryLinearGroup.Support2 g⁻¹ d) :
    determinedBy (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => coordForm ι (PrimeCoordinates.survives g l) ω) ∧
    determinedBy (fun ω (l : Fin d) => coordForm ι (PrimeCoordinates.survives g l) ω) (restrictTo (initialCoordSet
        (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (basisVector l : LevelVector p m) ∈ low p m d := fun l =>
    mem_low_iff.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (initial_coords_is_copySupport ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← linear_form_single_one, show tripleForm _ ι (Finsupp.single (l : ℕ) 1) =
        _ from eval_eq_sum_transformed_basis (map_mem_low_of_supported hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact linear_form_dependsOn_initial ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem exists_diagonal_of_fg {N : Condition p m} (h : N.FG) :
    ∃ (g : LinearGroup p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = diagonal2 g j :=
  let ⟨d, hd⟩ := fg_iff_le_low.1 h
  let ⟨g, j, _, _, hj, e⟩ := exists_nat_cutoff_of_le_atTop hd
  ⟨g, d, j, hj, e⟩

end AuxiliaryTheory.CoordinateModels.WeightedCoordinateSums
