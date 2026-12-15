/- Reading edition
Develops finite coordinate subspaces, dimension formulas for adjoining lines and
intersecting kernels, and the action of finitary linear automorphisms on these subspaces.
-/

module

public import P.PrimeCoordinates.F.FinitaryLinearActionsAndDuality

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
variable {p : ℕ} [Fact p.Prime]

abbrev SubFamily (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (CoordSpace p)
abbrev joinedRays (d : CoordSpace p) : SubFamily p := span (ZMod p) {d}
abbrev coord2 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : SubFamily p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : SubFamily p := coord2 p (Finset.range n)

theorem mem_coord_iff {s : Finset ℕ} {v : CoordSpace p} : v ∈ coord2 p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem mem_initial_coord_iff {n : ℕ} {v : CoordSpace p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_coord_iff]
theorem coord_apply2 (i : ℕ) (v : CoordSpace p) : coordForm2 p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (coord2 p s) := by
  rw [coord2, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem coord_empty : coord2 p ∅ = ⊥ := by simp [coord2]
theorem coord_insert (i : ℕ) (s : Finset ℕ) : coord2 p (insert i s) = joinedRays (e p i) ⊔ coord2 p s := by
  rw [coord2, coord2, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem basis_mem_coord_iff {i : ℕ} {s : Finset ℕ} : e p i ∈ coord2 p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => mem_coord_iff.2 fun j hj => ?_⟩
  · simpa [e] using mem_coord_iff.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem coord_inf_ker_eq_erase (s : Finset ℕ) (i : ℕ) : coord2 p s ⊓ LinearMap.ker (coordForm2 p i) = coord2 p (s.erase i) := by
  ext v
  simp only [mem_inf, mem_coord_iff, LinearMap.mem_ker, coord_apply2, Finset.mem_erase]
  grind

theorem eventually_mem_initial_coord (v : CoordSpace p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine mem_initial_coord_iff.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem eventually_le_initial_coord (B : SubFamily p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => eventually_mem_initial_coord v] with n hn using span_le.2 hn

theorem finrank_sup_line_of_notMem {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(joinedRays d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (joinedRays d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem line_sup_inf_ker_eq {B : SubFamily p} {d : CoordSpace p} {φ : CoordDual p} (hd : d ∈ B) (h : φ d ≠ 0) :
    joinedRays d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v hWitness => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem hWitness (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem finrank_eq_finrank_inf_ker_add_one {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p}
    {φ : CoordDual p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← finrank_sup_line_of_notMem (d := d) fun h' => h (mem_inf.1 h').2, line_sup_inf_ker_eq hd h]
theorem notMem_sup_line_swap {C : SubFamily p} {u v : CoordSpace p} (hu : u ∉ C) (hWitness : v ∉ joinedRays u ⊔ C) :
    u ∉ joinedRays v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine hWitness (((joinedRays u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem induction_by_adjoining_lines {P : SubFamily p → Prop} {C B : SubFamily p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (joinedRays d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (CoordSpace p), (t : Set (CoordSpace p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (CoordSpace p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem exists_homogeneous_chart_numerator {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p} (hd : d ∉ B) :
    ∃ φ : CoordDual p, IsAdmissibleForm p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((eventually_le_initial_coord B).and (eventually_mem_initial_coord d)).exists
  let φ : CoordDual p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v hWitness => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, hWitness⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, hWitness⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v hWitness => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB hWitness), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem hWitness), mul_zero]
theorem exists_doubling_element {B : SubFamily p} [FiniteDimensional (ZMod p) B] {d : CoordSpace p} (hd : d ∉ B) : ∃ g : finitaryGL p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (swapCoords p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_homogeneous_chart_numerator hd
  obtain ⟨g, hg⟩ := finitaryGL.exists_partition_chain_coordinates ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [eventually_le_initial_coord (B.map (g⁻¹).1.toLinearMap)] with n hn v hWitness
  have hVAtNZero : v n = 0 := mem_initial_coord_iff.1 (hn hWitness) n le_rfl
  have hVAtZeroZero : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := hWitness
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem exists_jointly_surjective_system {u v : CoordSpace p} (hWitness : v ≠ 0) (hu : u ∉ joinedRays v) :
    ∃ g : finitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' hWitness).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := exists_admissible_dual_forms _ ind
  obtain ⟨g, hg⟩ := finitaryGL.exists_partition_chain_coordinates _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def diagonal_equalizer_stable (B : SubFamily p) : Subgroup (finitaryGL p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem eventually_stabilizes_initial_coord (g : finitaryGL p) : ∀ᶠ n in atTop, g ∈ diagonal_equalizer_stable (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (finitaryGL.eventually_fix_coordForm g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine mem_initial_coord_iff.trans (.trans (forall₂_congr fun i hi => ?_) mem_initial_coord_iff.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, coord_apply2] at this
  rw [this]
theorem map_inf_ker_of_stabilizer {B : SubFamily p} {g : finitaryGL p} (hg : g ∈ diagonal_equalizer_stable B) (φ : CoordDual p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (dualAction g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem map_eq_of_stabilizer {B : SubFamily p} {g : finitaryGL p} (hg : g ∈ diagonal_equalizer_stable B) : B.map g.1.toLinearMap = B := by
  simpa using map_inf_ker_of_stabilizer hg 0

end AuxiliaryTheory.PrimeCoordinates.Top
