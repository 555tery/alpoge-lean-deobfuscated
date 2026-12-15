/- Reading edition
Combines coordinate swapping, leading-weight analysis and uniform estimates over finitely
many power-shaped regions to establish the first-quadrant alternative.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace FirstQuadrantReduction

def swapVariables : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 := renameEquiv ℚ (Equiv.swap 0 1)

lemma point_map_swap_variables (z : ℚ × ℚ) : automorphismPointMap swapVariables z = (z.2, z.1) := by
  simp [automorphismPointMap, swapVariables, ev]

lemma point_map_swap_zero : automorphismPointMap swapVariables 0 = 0 := by
  simp [point_map_swap_variables]

lemma swap_variables_involutive (f : BinaryPolynomial2) : swapVariables (swapVariables f) = f := by
  simp only [swapVariables, renameEquiv_apply, rename_rename]
  convert rename_id_apply f
  ext i
  simp

lemma total_degree_swap_variables (f : BinaryPolynomial2) : (swapVariables f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (swapVariables f)
  rwa [show rename (Equiv.swap (0 : Fin 2) 1) (swapVariables f) = f from swap_variables_involutive f] at h

lemma first_degree_swap_variables (f : BinaryPolynomial2) : (swapVariables f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [swapVariables] using h

lemma finsupp_sum_eq_add_fin_two (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma top_weight_one_of_ne_zero {f : BinaryPolynomial2} (hf : f ≠ 0) : IsMaxWeight f 1 f.totalDegree := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := le_totalDegree hm
    rw [finsupp_sum_eq_add_fin_two] at h
    simp only [wt, mul_one]
    exact_mod_cast h
  · have hNonzero : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup f.support hNonzero (fun s => s.sum fun _ e => e)
    refine ⟨m, hm, ?_⟩
    rw [totalDegree, h, finsupp_sum_eq_add_fin_two]
    simp [wt]

lemma ne_zero_of_top_weight {g : BinaryPolynomial2} {lam μ : ℚ} (h : IsMaxWeight g lam μ) : g ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, -⟩ := h.2
  simp at hm

lemma mem_positive_linear_region_iff {z : ℚ × ℚ} {κ c : ℝ} :
    z ∈ powerSector 1 κ c ↔ 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * z.2 ∧ c < z.2 := by
  simp [powerSector]

lemma mem_linear_region_iff {z : ℚ × ℚ} {a κ c : ℝ} :
    z ∈ curveNeighborhood 1 a κ c ↔ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < z.2 := by
  simp [curveNeighborhood]

lemma line_family_of_second_degree_le_one {f : BinaryPolynomial2} (h : f.degreeOf 1 ≤ 1) : HasLinearRayFamily f firstQuadrant := by
  refine ⟨swapVariables, 0, point_map_swap_zero, by rw [first_degree_swap_variables]; exact h,
    fun c hc => ⟨0, fun t ht => ?_⟩⟩
  rw [point_map_swap_variables]
  exact ⟨hc.le, ht.le⟩

lemma curve_neighborhood_mono {lam : ℚ} {a κ κ' c c' : ℝ} (hκ : κ ≤ κ') (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    curveNeighborhood lam a κ c ⊆ curveNeighborhood lam a κ' c' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg (by linarith) _)),
    hc.trans_lt h2⟩

lemma power_saving_finset_union (hL : PowerSavingClosure) (f : BinaryPolynomial2) {ι : Type*} (R : Finset ι) (T : ι → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, HasPowerSavingCount f (T a)) : HasPowerSavingCount f (⋃ a ∈ R, T a) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact (hL f).1 _ _ (by simp) ((hL f).2.2 0).1
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma exists_uniform_curve_neighborhood_params (hL : PowerSavingClosure) (f : BinaryPolynomial2) (lam : ℚ) (R : Finset ℝ)
    (h : ∀ a ∈ R, HoldsForPositiveParameters (curveNeighborhood lam a) (HasPowerSavingCount f)) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ a ∈ R, HasPowerSavingCount f (curveNeighborhood lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨κ, c, hκ, hc, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨hKappaAux9, hAgreement2, hKappaAtA, hca, hA⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min κ hKappaAux9, max c hAgreement2, lt_min hκ hKappaAtA, lt_max_of_lt_left hc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (hL f).1 _ _ (curve_neighborhood_mono (min_le_right _ _) (le_max_right _ _)
        (le_max_of_le_right hca.le)) hA
    · exact (hL f).1 _ _ (curve_neighborhood_mono (min_le_left _ _) (le_max_left _ _)
        (le_max_of_le_left hc.le)) (hs b hb)

end FirstQuadrantReduction

open FirstQuadrantReduction in
theorem assemble_first_quadrant_alternative : PositiveQuadrantAssembly := by
  intro hL hA hM hT hS hCaseSplit f hf
  by_cases homogeneous_eq_span_variable_pow : SectorExceptionalCase f firstQuadrant
  · exact Or.inr homogeneous_eq_span_variable_pow
  left
  by_cases hd : f.degreeOf 1 ≤ 1
  · exact absurd (Or.inl (line_family_of_second_degree_le_one hd)) homogeneous_eq_span_variable_pow
  have hDistLe5 : 2 ≤ f.degreeOf 1 := by omega
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
  have htop : IsMaxWeight f 1 (f.totalDegree : ℚ) := top_weight_one_of_ne_zero hfNe
  obtain ⟨hKappa2, c1, hKappaLe, hc1, h1⟩ : HoldsForPositiveParameters (powerSector 1) (HasPowerSavingCount f) := by
    have hsub : HoldsForPositiveParameters (powerSector 1) (· ⊆ firstQuadrant) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mem_positive_linear_region_iff] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      exact ⟨hz.1.le, by exact_mod_cast h0⟩⟩
    rcases hCaseSplit f 1 hfNe one_pos firstQuadrant hsub (Or.inl ⟨hf, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd h homogeneous_eq_span_variable_pow
    · exact absurd ⟨hf, le_rfl⟩ h.1
  obtain ⟨hGammaLe, c2, hCeilBound, hcBound3, h2⟩ : HoldsForPositiveParameters (powerSector 1)
      (HasPowerSavingCount (swapVariables f)) := by
    have hg0 : swapVariables f ≠ 0 := by
      intro h
      exact hfNe (by simpa using congrArg swapVariables.symm h)
    have hgd : 3 ≤ (swapVariables f).totalDegree := by rwa [total_degree_swap_variables]
    have hsub : HoldsForPositiveParameters (powerSector 1) (· ⊆ automorphismPointMap swapVariables ⁻¹' firstQuadrant) :=
        ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mem_positive_linear_region_iff] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      rw [Set.mem_preimage, point_map_swap_variables]
      exact ⟨by exact_mod_cast h0, hz.1.le⟩⟩
    rcases hCaseSplit _ 1 hg0 one_pos _ hsub (Or.inl ⟨hgd, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd ((hT swapVariables f firstQuadrant point_map_swap_zero).2.2.2.2.2.1 h) homogeneous_eq_span_variable_pow
    · exact absurd ⟨hgd, le_rfl⟩ h.1
  have h2' : HasPowerSavingCount f (automorphismPointMap swapVariables '' powerSector 1 hGammaLe c2) :=
    (hT swapVariables f (powerSector 1 hGammaLe c2) point_map_swap_zero).2.2.2.2.2.2
      (fun z => ⟨(z.2, z.1), by simp [point_map_swap_variables]⟩) h2
  set p := (edgePolynomial f 1 (f.totalDegree : ℚ)).map (algebraMap ℚ ℝ)
  set R := p.roots.toFinset.filter (fun a => 0 < a ∧ 0 < edgeRootMultiplicity f 1 (f.totalDegree : ℚ) a) with hR
  have hMemR2 : ∀ a : ℝ, 0 < a → 0 < edgeRootMultiplicity f 1 (f.totalDegree : ℚ) a → a ∈ R := by
    intro a ha hm
    have hm' := hm
    simp only [edgeRootMultiplicity] at hm'
    rw [Polynomial.rootMultiplicity_pos'] at hm'
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hm', ha, hm⟩
  have hForallMemR : ∀ a ∈ R, HoldsForPositiveParameters (curveNeighborhood 1 a) (HasPowerSavingCount f) := by
    intro a ha
    obtain ⟨-, ha0, hm⟩ := Finset.mem_filter.1 ha
    have hsub : HoldsForPositiveParameters (curveNeighborhood 1 a) (· ⊆ firstQuadrant) := ⟨a / 2, 1, by positivity,
        one_pos, fun z hz => by
      rw [mem_linear_region_iff] at hz
      have h' := (abs_le.1 hz.1).1
      have hWitness : (0 : ℝ) < z.2 := by linarith [hz.2]
      have hav : 0 < a / 2 * (z.2 : ℝ) := by positivity
      have hu : (0 : ℝ) ≤ z.1 := by linarith
      exact ⟨by exact_mod_cast hu, by exact_mod_cast hWitness.le⟩⟩
    rcases hS f 1 _ a firstQuadrant htop one_pos ha0 hm hsub hf hDistLe5 (Or.inl le_rfl)
      (fun g n ν hg hn _ _ => hCaseSplit g n (ne_zero_of_top_weight hg) (by exact_mod_cast hn)) with h | h
    · exact h
    · exact absurd h homogeneous_eq_span_variable_pow
  obtain ⟨hGammaAux, finiteness_branch_of_auxiliary_results, hPowBound4, hc3, h3⟩ :=
      exists_uniform_curve_neighborhood_params hL f 1 R hForallMemR
  have hTLe : HasPowerSavingCount f (⋃ a ∈ R, curveNeighborhood 1 a hGammaAux finiteness_branch_of_auxiliary_results) :=
      power_saving_finset_union hL f R _ h3
  set A : ℚ := (⌈1 / hGammaLe⌉₊ : ℚ) with hADef
  have hA1 : 1 / hGammaLe ≤ (A : ℝ) := by
    rw [hADef, Rat.cast_natCast]
    exact Nat.le_ceil _
  have hNonneg : (0 : ℝ) ≤ A := by
    rw [hADef, Rat.cast_natCast]
    positivity
  have hκ : 0 < min hKappa2 hGammaAux := lt_min hKappaLe hPowBound4
  obtain ⟨slotLabels, hcFour, hdom⟩ := hA f 1 _ (min hKappa2 hGammaAux) A htop one_pos hκ
  have h4 : HasPowerSavingCount f
      (powerSector 1 A slotLabels \ (powerSector 1 (min hKappa2 hGammaAux) slotLabels ∪ rootStrips f 1 f.totalDegree
          (min hKappa2 hGammaAux) slotLabels)) := by
    refine hM f _ hdom (fun z hz => ?_) hf hDistLe5 (Or.inr ⟨A, fun z hz => ?_⟩)
    · have hz' := mem_positive_linear_region_iff.1 hz.1
      have hWitness : (0 : ℝ) < z.2 := by linarith [hz'.2.2]
      exact ⟨hz'.1, by exact_mod_cast hWitness⟩
    · have hz' := (mem_positive_linear_region_iff.1 hz.1).2.1
      exact_mod_cast hz'
  set n : ℕ := ⌈max (max c1 c2) (max finiteness_branch_of_auxiliary_results slotLabels)⌉₊
  have hnr : max (max c1 c2) (max finiteness_branch_of_auxiliary_results slotLabels) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : c1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnr
  have hn2 : c2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnr
  have hn3 : finiteness_branch_of_auxiliary_results ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnr
  have hnLarge2 : slotLabels ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnr
  have hcov : firstQuadrant ⊆ {z : ℚ × ℚ | |z.1| ≤ n} ∪ {z | |z.2| ≤ n} ∪ powerSector 1 hKappa2 c1 ∪
      automorphismPointMap swapVariables '' powerSector 1 hGammaLe c2 ∪
      (powerSector 1 A slotLabels \ (powerSector 1 (min hKappa2 hGammaAux) slotLabels ∪ rootStrips f 1 f.totalDegree
          (min hKappa2 hGammaAux) slotLabels)) ∪
      ⋃ a ∈ R, curveNeighborhood 1 a hGammaAux finiteness_branch_of_auxiliary_results := by
    rintro z ⟨hu, hWitness⟩
    simp only [Set.mem_union]
    by_cases hu' : z.1 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (show |z.1| ≤ n by rwa [abs_of_nonneg hu])))))
    by_cases hv' : z.2 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show |z.2| ≤ n by rwa [abs_of_nonneg hWitness])))))
    have hUnitPow : (n : ℝ) < z.1 := by exact_mod_cast not_le.1 hu'
    have hvAux2 : (n : ℝ) < z.2 := by exact_mod_cast not_le.1 hv'
    have hu0 : (0 : ℝ) < z.1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hNz2 : (0 : ℝ) < z.2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases h31 : (z.1 : ℝ) ≤ hKappa2 * z.2
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (mem_positive_linear_region_iff.2 ⟨by exact_mod_cast hu0, h31, by linarith⟩))))
    by_cases h42 : (z.2 : ℝ) ≤ hGammaLe * z.1
    · refine Or.inl (Or.inl (Or.inr ⟨(z.2, z.1),
        mem_positive_linear_region_iff.2 ⟨by exact_mod_cast hNz2, h42, by simp; linarith⟩,
        by simp [point_map_swap_variables]⟩))
    by_cases hScaleAux2 : z ∈ rootStrips f 1 f.totalDegree (min hKappa2 hGammaAux) slotLabels
    · obtain ⟨a, ha, hm, hza⟩ := hScaleAux2
      rw [mem_linear_region_iff] at hza
      refine Or.inr (Set.mem_iUnion₂.2 ⟨a, hMemR2 a ha hm, mem_linear_region_iff.2 ⟨?_, by linarith⟩⟩)
      exact hza.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hNz2.le)
    · refine Or.inl (Or.inr ⟨mem_positive_linear_region_iff.2 ⟨by exact_mod_cast hu0, ?_, by linarith⟩, ?_⟩)
      · have hk : 1 ≤ (A : ℝ) * hGammaLe := by rwa [div_le_iff₀ hCeilBound] at hA1
        have hlt : hGammaLe * (z.1 : ℝ) < z.2 := lt_of_not_ge h42
        calc (z.1 : ℝ) ≤ (A * hGammaLe) * z.1 := le_mul_of_one_le_left hu0.le hk
          _ = A * (hGammaLe * z.1) := by ring
          _ ≤ A * z.2 := mul_le_mul_of_nonneg_left hlt.le hNonneg
      · rintro (hz | hz)
        · have hz' := (mem_positive_linear_region_iff.1 hz).2.1
          have : (min hKappa2 hGammaAux) * (z.2 : ℝ) ≤ hKappa2 * z.2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hNz2.le
          exact h31 (by linarith)
        · exact hScaleAux2 hz
  refine (hL f).1 _ _ hcov ?_
  exact (hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _
    ((hL f).2.2 n).1 ((hL f).2.2 n).2) h1) h2') h4) hTLe

end ArithmeticCore.Deduction2.BinaryValues2
