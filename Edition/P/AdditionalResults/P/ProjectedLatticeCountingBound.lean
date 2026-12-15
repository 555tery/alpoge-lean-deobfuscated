/- Reading edition
Combines projected lattice counting estimates for complementary coordinate subspaces with
the integer multiplier hypothesis to bound the lattice index by (144D)⁶.
-/

import Mathlib
import P.AdditionalResults.C.CoordinateProjectionsAndLatticeMultiples
import P.AdditionalResults.P.PrimitiveLatticeScalarBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.LatticeCounting

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z Module

noncomputable section

variable {l : ℂ} (Λ : PeriodData l)

theorem period_pair_eq_first {i : Fin 4} (hi : (i : ℕ) < 2) : Λ.matrixBlock i = Λ.L1 := by
  simp [PeriodData.matrixBlock, hi]

theorem period_pair_eq_second {i : Fin 4} (hi : ¬ (i : ℕ) < 2) : Λ.matrixBlock i = Λ.L2 := by
  simp [PeriodData.matrixBlock, hi]

theorem single_mem_product_lattice (j : Fin 4) {t : ℂ} (ht : t ∈ (Λ.matrixBlock j).lattice) :
    Pi.single j t ∈ Λ.productPeriodLattice := by
  rw [PeriodData.productPeriodLattice, AddSubgroup.mem_pi]
  intro i _
  by_cases hij : i = j
  · subst hij; simpa using ht
  · simp [hij]

theorem coord_mem_lattice_of_supported {J : Finset (Fin 4)} {x : Fin 4 → ℂ} (hx : x ∈ coordinateLattice Λ J) (i : Fin 4) :
    x i ∈ (Λ.matrixBlock i).lattice := by
  have h1 : x ∈ Λ.productPeriodLattice := (AddSubgroup.mem_inf.mp hx).1
  rw [PeriodData.productPeriodLattice, AddSubgroup.mem_pi] at h1
  exact h1 i (Set.mem_univ i)

theorem det_ne_zero9 (hN : Λ.N ≠ 0) : (Λ.M.det : ℂ) ≠ 0 := by
  have : Λ.M.det ≠ 0 := fun h => hN (by simp [PeriodData.N, h])
  exact_mod_cast this

theorem graph_matrix_to_lin_apply (u : Fin 2 → ℂ) :
    Matrix.toLin' Λ.periodGraphMatrix u = ![(Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1,
      (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1, u 0, u 1] := by
  funext k
  fin_cases k <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, PeriodData.periodGraphMatrix, Fin.sum_univ_two]

theorem le_of_mul_pow_le_cube (m K s : ℕ) (hs : 1 ≤ s) (h : m * (K ^ 2 + 1) ^ s ≤ K ^ 3) : m ≤ K := by
  have h1 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ s := Nat.le_self_pow (by omega) _
  have h2 : m * (K ^ 2 + 1) ≤ K ^ 3 := le_trans (Nat.mul_le_mul_left _ h1) h
  by_contra hc
  push Not at hc
  have : (K + 1) * (K ^ 2 + 1) ≤ m * (K ^ 2 + 1) := Nat.mul_le_mul_right _ hc
  nlinarith

theorem index_le_sq_of_line_count (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (v : Fin 4 → ℂ) (hvNe7 : v ≠ 0) (hvMem12 : v ∈ Λ.periodGraphPlane) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (coordinateSubspace J) (ℂ ∙ v)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinateLattice Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  let f : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then ‖v k‖ ^ 2 else (Λ.N : ℝ) * ‖v k‖ ^ 2
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  have hVZero : ∀ k, f k = 0 → v k = 0 := by
    intro k hk
    simp only [f] at hk
    split_ifs at hk
    · simpa using hk
    · have : ‖v k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
  have hFNonneg : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]; split_ifs <;> positivity
  have hvNe6 : v j ≠ 0 := by
    intro hvNe6
    apply hvNe7
    funext k
    apply hVZero
    have h1 := hj k (Finset.mem_univ k)
    have h2 : f j = 0 := by simp [f, hvNe6]
    linarith [hFNonneg k]
  set J := Finset.univ.erase j with hIndexJ
  have hjNotMem : j ∉ J := Finset.notMem_erase j _
  have hMemIff2 : ∀ y : Fin 4 → ℂ, y j = 0 → y ∈ coordinateSubspace J := by
    intro y hy k hk
    have : k = j := by
      by_contra hkj
      exact hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    rw [this, hy]
  have hc : IsCompl (coordinateSubspace J) (ℂ ∙ v) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      have : a * v j = 0 := by simpa using hx j hjNotMem
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_smul]
      · exact absurd h hvNe6
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - (x j / v j) • v, hMemIff2 _ ?_, (x j / v j) • v,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), by abel⟩
      simp [hvNe6]
  have hProj : ∀ x, proj hc x = x - (x j / v j) • v := by
    intro x
    apply proj_eq_of_mem_and_sub_mem hc (hMemIff2 _ (by simp [hvNe6]))
    rw [sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hWV : ¬ Λ.periodGraphPlane ≤ ℂ ∙ v := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [period_graph_plane_finrank, finrank_span_singleton hvNe7] at this
    omega
  have hs := one_le_sig_of_not_le Λ hc hWV
  have hCardEq21 : J.card = 3 := by
    rw [hIndexJ, Finset.card_erase_of_mem (Finset.mem_univ j)]; rfl
  obtain ⟨m, hm1, hmLe9, hPointBound10⟩ := exists_multiple_proj_mem_lattice Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hCardEq21] at hmLe9
  have hExistsV := le_of_mul_pow_le_cube m K _ hs hmLe9
  obtain ⟨u, hu⟩ := hvMem12
  rw [graph_matrix_to_lin_apply] at hu
  have hVZeroEq : v 0 = (Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have hVOneEq : v 1 = (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have hVTwoEq : v 2 = u 0 := by rw [← hu]; rfl
  have hVThreeEq : v 3 = u 1 := by rw [← hu]; rfl
  have hDetNe21 := det_ne_zero9 Λ hN
  have hExistsOpp : ∃ i : Fin 4, ((i : ℕ) < 2 ↔ ¬ (j : ℕ) < 2) ∧ v i ≠ 0 := by
    by_cases hJLt3 : (j : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : v 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : v 3 = 0 := hno 3 (by simp <;> omega)
      apply hvNe7
      rw [hVTwoEq] at h2
      rw [hVThreeEq] at h3
      funext k
      fin_cases k
      · simp [hVZeroEq, h2, h3]
      · simp [hVOneEq, h2, h3]
      · simp [hVTwoEq, h2]
      · simp [hVThreeEq, h3]
    · by_contra hno
      push Not at hno
      have h0 : v 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : v 1 = 0 := hno 1 (by simp <;> omega)
      apply hvNe7
      rw [hVZeroEq] at h0
      rw [hVOneEq] at h1
      rw [Matrix.det_fin_two] at hDetNe21
      push_cast at hDetNe21
      have hu0 : u 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * h0 - (Λ.M 0 1 : ℂ) * h1
        exact (mul_eq_zero.mp this).resolve_left hDetNe21
      have hu1 : u 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * h1 - (Λ.M 1 0 : ℂ) * h0
        exact (mul_eq_zero.mp this).resolve_left hDetNe21
      funext k
      fin_cases k
      · simp [hVZeroEq, hu0, hu1]
      · simp [hVOneEq, hu0, hu1]
      · simp [hVTwoEq, hu0]
      · simp [hVThreeEq, hu1]
  obtain ⟨i, hib, hci2⟩ := hExistsOpp
  have hij : i ≠ j := by
    rintro rfl
    tauto
  have hβ : ∀ t ∈ (Λ.matrixBlock j).lattice, ((m : ℂ) * v i / v j) * t ∈ (Λ.matrixBlock i).lattice := by
    intro t ht
    have := coord_mem_lattice_of_supported Λ (hPointBound10 _ (single_mem_product_lattice Λ j ht)) i
    rw [hProj] at this
    have e : (((m : ℂ) • ((Pi.single j t : Fin 4 → ℂ) - ((Pi.single j t : Fin 4 → ℂ) j / v j) • v) :
        Fin 4 → ℂ) i) =
        -(((m : ℂ) * v i / v j) * t) := by
      simp [Pi.single_apply, hij]
      ring
    rw [e] at this
    simpa using (Λ.matrixBlock i).lattice.neg_mem this
  have hNonzero : ((m : ℂ) * v i / v j) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hci2) hvNe6
  have hfi := hj i (Finset.mem_univ i)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hExistsV 2
  by_cases hJLt3 : (j : ℕ) < 2
  · have hILt : ¬ (i : ℕ) < 2 := fun h => (hib.mp h) hJLt3
    rw [period_pair_eq_first Λ hJLt3, period_pair_eq_second Λ hILt] at hβ
    obtain ⟨k, hk⟩ := source_to_target_scalar_is_int Λ hN hE _ hβ
    have hkReal : k ≠ 0 := by rintro rfl; exact hNonzero (by rw [hk]; simp)
    simp only [f, if_pos hJLt3, if_neg hILt] at hfi
    exact le_trans (le_sq_of_integral_ratio m Λ.N k _ _ hvNe6 hk.symm hkReal hfi) hmm
  · have hILt : (i : ℕ) < 2 := hib.mpr hJLt3
    rw [period_pair_eq_second Λ hJLt3, period_pair_eq_first Λ hILt] at hβ
    obtain ⟨k, hk, hNDvdK⟩ := target_to_source_scalar_dvd_by_index Λ hE _ hβ
    have hkReal : k ≠ 0 := by rintro rfl; exact hNonzero (by rw [hk]; simp)
    simp only [f, if_neg hJLt3, if_pos hILt] at hfi
    exact le_trans (le_sq_of_divisible_integral_ratio m Λ.N k _ _ hvNe6 hk.symm hkReal hNDvdK (Nat.one_le_iff_ne_zero.mpr hN) hfi) hmm

end

end CyclicIsogenyBounds.PeriodMethod.LatticeCounting

namespace CyclicIsogenyBounds.PeriodMethod.LatticeCounting

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z Module

noncomputable section

variable {l : ℂ} (Λ : PeriodData l)

theorem dual_apply_single (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (k : Fin 4) (t : ℂ) :
    ℓ (Pi.single k t) = t * ℓ (Pi.single k 1) := by
  have : (Pi.single k t : Fin 4 → ℂ) = t • Pi.single k 1 := by
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [this, map_smul, smul_eq_mul]

theorem dual_apply_eq_sum (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (x : Fin 4 → ℂ) :
    ℓ x = ∑ k, x k * ℓ (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => dual_apply_single ℓ k (x k)

theorem index_le_sq_of_hyperplane_count (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (hℓ : ℓ ≠ 0) (hW : Λ.periodGraphPlane ≤ LinearMap.ker ℓ) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (coordinateSubspace J) (LinearMap.ker ℓ)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinateLattice Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  set c : Fin 4 → ℂ := fun k => ℓ (Pi.single k 1) with hcEq
  have hEllSum : ∀ x, ℓ x = ∑ k, x k * c k := dual_apply_eq_sum ℓ
  let g : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then (Λ.N : ℝ) * ‖c k‖ ^ 2 else ‖c k‖ ^ 2
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hg0 : ∀ k, g k = 0 → c k = 0 := by
    intro k hk
    simp only [g] at hk
    split_ifs at hk
    · have : ‖c k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
    · simpa using hk
  have hGNonneg : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs <;> positivity
  have hci : c i ≠ 0 := by
    intro hci
    apply hℓ
    refine LinearMap.ext fun x => ?_
    rw [hEllSum]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := hi k (Finset.mem_univ k)
    have h2 : g i = 0 := by simp [g, hci]
    rw [hg0 k (by linarith [hGNonneg k]), mul_zero]
  have hw1 := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.periodGraphMatrix) ![1, 0])
  have hInW := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.periodGraphMatrix) ![0, 1])
  rw [LinearMap.mem_ker, hEllSum, graph_matrix_to_lin_apply] at hw1 hInW
  simp [Fin.sum_univ_four] at hw1 hInW
  have hDetNe21 := det_ne_zero9 Λ hN
  rw [Matrix.det_fin_two] at hDetNe21
  push_cast at hDetNe21
  have hExistsOpp : ∃ j : Fin 4, ((j : ℕ) < 2 ↔ ¬ (i : ℕ) < 2) ∧ c j ≠ 0 := by
    by_cases hILt : (i : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : c 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : c 3 = 0 := hno 3 (by simp <;> omega)
      rw [h2] at hw1
      rw [h3] at hInW
      have hc0 : c 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * hw1 - (Λ.M 1 0 : ℂ) * hInW
        exact (mul_eq_zero.mp this).resolve_left hDetNe21
      have hc1 : c 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * hInW - (Λ.M 0 1 : ℂ) * hw1
        exact (mul_eq_zero.mp this).resolve_left hDetNe21
      apply hci
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hc0
      · exact hc1
    · by_contra hno
      push Not at hno
      have h0 : c 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : c 1 = 0 := hno 1 (by simp <;> omega)
      rw [h0, h1] at hw1 hInW
      simp at hw1 hInW
      apply hci
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · exact hw1
      · exact hInW
  obtain ⟨j, hjMem, hcj⟩ := hExistsOpp
  have hij : j ≠ i := by
    rintro rfl
    tauto
  set J : Finset (Fin 4) := {i} with hIndexJ
  have hMemIff2 : ∀ y : Fin 4 → ℂ, (∀ k, k ≠ i → y k = 0) → y ∈ coordinateSubspace J := by
    intro y hy k hk
    exact hy k (by simpa [hIndexJ] using hk)
  have hEllRestrict : ∀ x : Fin 4 → ℂ, x ∈ coordinateSubspace J → ℓ x = x i * c i := by
    intro x hx
    rw [hEllSum, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hx k (by simpa [hIndexJ] using hki), zero_mul]
    · simp
  have hc : IsCompl (coordinateSubspace J) (LinearMap.ker ℓ) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxk
      rw [LinearMap.mem_ker, hEllRestrict x hx] at hxk
      have hxi : x i = 0 := (mul_eq_zero.mp hxk).resolve_right hci
      funext k
      by_cases hki : k = i
      · rw [hki, hxi]; rfl
      · exact hx k (by simpa [hIndexJ] using hki)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨(ℓ x / c i) • Pi.single i 1, hMemIff2 _ ?_,
        x - (ℓ x / c i) • Pi.single i 1, ?_, by abel⟩
      · intro k hk; simp [hk]
      · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        simp only [c] at hci ⊢
        field_simp
        ring
  have hProj : ∀ x, proj hc x = (ℓ x / c i) • Pi.single i 1 := by
    intro x
    apply proj_eq_of_mem_and_sub_mem hc (hMemIff2 _ (fun k hk => by simp [hk]))
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    simp only [c] at hci ⊢
    field_simp
    ring
  have hs := sig_eq_zero_of_graph_le Λ hc hW
  obtain ⟨m, hm1, hmLe9, hPointBound10⟩ := exists_multiple_proj_mem_lattice Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hs, pow_zero, mul_one, hIndexJ, Finset.card_singleton, pow_one] at hmLe9
  have hβ : ∀ t ∈ (Λ.matrixBlock j).lattice, ((m : ℂ) * c j / c i) * t ∈ (Λ.matrixBlock i).lattice := by
    intro t ht
    have := coord_mem_lattice_of_supported Λ (hPointBound10 _ (single_mem_product_lattice Λ j ht)) i
    rw [hProj, dual_apply_single] at this
    have e : (((m : ℂ) • ((t * ℓ (Pi.single j 1) / c i) • (Pi.single i 1 : Fin 4 → ℂ)) :
        Fin 4 → ℂ) i) = ((m : ℂ) * c j / c i) * t := by
      simp [c]
      ring
    rwa [e] at this
  have hNonzero : ((m : ℂ) * c j / c i) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hcj) hci
  have hiBound := hi j (Finset.mem_univ j)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hmLe9 2
  by_cases hILt : (i : ℕ) < 2
  · have hJLt3 : ¬ (j : ℕ) < 2 := fun h => (hjMem.mp h) hILt
    rw [period_pair_eq_second Λ hJLt3, period_pair_eq_first Λ hILt] at hβ
    obtain ⟨k, hk, hNDvdK⟩ := target_to_source_scalar_dvd_by_index Λ hE _ hβ
    have hkReal : k ≠ 0 := by rintro rfl; exact hNonzero (by rw [hk]; simp)
    simp only [g, if_neg hJLt3, if_pos hILt] at hiBound
    exact le_trans (le_sq_of_divisible_integral_ratio m Λ.N k _ _ hci hk.symm hkReal hNDvdK (Nat.one_le_iff_ne_zero.mpr hN) hiBound) hmm
  · have hJLt3 : (j : ℕ) < 2 := hjMem.mpr hILt
    rw [period_pair_eq_first Λ hJLt3, period_pair_eq_second Λ hILt] at hβ
    obtain ⟨k, hk⟩ := source_to_target_scalar_is_int Λ hN hE _ hβ
    have hkReal : k ≠ 0 := by rintro rfl; exact hNonzero (by rw [hk]; simp)
    simp only [g, if_pos hJLt3, if_neg hILt] at hiBound
    exact le_trans (le_sq_of_integral_ratio m Λ.N k _ _ hci hk.symm hkReal hiBound) hmm

end

end CyclicIsogenyBounds.PeriodMethod.LatticeCounting

namespace CyclicIsogenyBounds.PeriodMethod.LatticeCounting

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z Module

noncomputable section

variable {l : ℂ} (Λ : PeriodData l)

theorem det_dvd_of_lattice_multiplier (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (m : ℕ) (x : ℤ) (hx : ∀ t ∈ Λ.L1.lattice, ((m : ℂ) * x / Λ.M.det) * t ∈ Λ.L2.lattice) :
    Λ.M.det ∣ (m : ℤ) * x := by
  obtain ⟨k, hk⟩ := source_to_target_scalar_is_int Λ hN hE _ hx
  have hd := det_ne_zero9 Λ hN
  refine ⟨k, ?_⟩
  rw [div_eq_iff hd] at hk
  have : (((m : ℤ) * x : ℤ) : ℂ) = ((Λ.M.det * k : ℤ) : ℂ) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hk]; ring
  exact Int.cast_injective this

theorem index_le_sq_of_graph_count (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (coordinateSubspace J) Λ.periodGraphPlane) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinateLattice Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hd := det_ne_zero9 Λ hN
  have hDet : (Λ.M.det : ℂ) = (Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  set Δ : ℂ := (Λ.M.det : ℂ) with hΔ
  set a : ℂ := (Λ.M 0 0 : ℂ)
  set b : ℂ := (Λ.M 0 1 : ℂ)
  set c : ℂ := (Λ.M 1 0 : ℂ)
  set d : ℂ := (Λ.M 1 1 : ℂ)
  set J : Finset (Fin 4) := {2, 3} with hIndexJ
  have hMemIff2 : ∀ y : Fin 4 → ℂ, y 0 = 0 → y 1 = 0 → y ∈ coordinateSubspace J := by
    intro y h0 h1 k hk
    fin_cases k
    · exact h0
    · exact h1
    · exact absurd (by simp [hIndexJ]) hk
    · exact absurd (by simp [hIndexJ]) hk
  have hMemPlane : ∀ u : Fin 2 → ℂ, ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1] ∈ Λ.periodGraphPlane := by
    intro u
    have := LinearMap.mem_range_self (Matrix.toLin' Λ.periodGraphMatrix) u
    rwa [graph_matrix_to_lin_apply] at this
  have hc : IsCompl (coordinateSubspace J) Λ.periodGraphPlane := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxW
      obtain ⟨u, hu⟩ := hxW
      rw [graph_matrix_to_lin_apply] at hu
      have h0 : a * u 0 + b * u 1 = 0 := by rw [← hx 0 (by simp [hIndexJ]), ← hu]; rfl
      have h1 : c * u 0 + d * u 1 = 0 := by rw [← hx 1 (by simp [hIndexJ]), ← hu]; rfl
      have hu0 : u 0 = 0 := by
        have : Δ * u 0 = 0 := by rw [hDet]; linear_combination d * h0 - b * h1
        exact (mul_eq_zero.mp this).resolve_left hd
      have hu1 : u 1 = 0 := by
        have : Δ * u 1 = 0 := by rw [hDet]; linear_combination a * h1 - c * h0
        exact (mul_eq_zero.mp this).resolve_left hd
      rw [← hu]
      funext k
      fin_cases k <;> simp [hu0, hu1]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      set u : Fin 2 → ℂ := ![(d * x 0 - b * x 1) / Δ, (-(c * x 0) + a * x 1) / Δ]
      refine Submodule.mem_sup.mpr ⟨x - ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1],
        hMemIff2 _ ?_ ?_, _, hMemPlane u, by abel⟩
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [hDet]; ring
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [hDet]; ring
  have hs := sig_eq_zero_of_graph_le Λ hc le_rfl
  obtain ⟨m, hm1, hmLe9, hPointBound10⟩ := exists_multiple_proj_mem_lattice Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  have hCardEq21 : J.card = 2 := by rw [hIndexJ]; rfl
  rw [hs, pow_zero, mul_one, hCardEq21] at hmLe9
  have hLatticeZero : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.matrixBlock 0).lattice := fun t ht => by
    rw [period_pair_eq_first Λ (by decide)]; exact ht
  have hLatticeOne : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.matrixBlock 1).lattice := fun t ht => by
    rw [period_pair_eq_first Λ (by decide)]; exact ht
  have hBlockTwo : (Λ.matrixBlock 2) = Λ.L2 := period_pair_eq_second Λ (by decide)
  have hBlockThree : (Λ.matrixBlock 3) = Λ.L2 := period_pair_eq_second Λ (by decide)
  have hp0 : ∀ t : ℂ, proj hc (Pi.single 0 t) = ![0, 0, -(d * t / Δ), c * t / Δ] := by
    intro t
    apply proj_eq_of_mem_and_sub_mem hc (hMemIff2 _ rfl rfl)
    have := hMemPlane ![d * t / Δ, -(c * t / Δ)]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [hDet] <;> ring
  have hp1 : ∀ t : ℂ, proj hc (Pi.single 1 t) = ![0, 0, b * t / Δ, -(a * t / Δ)] := by
    intro t
    apply proj_eq_of_mem_and_sub_mem hc (hMemIff2 _ rfl rfl)
    have := hMemPlane ![-(b * t / Δ), a * t / Δ]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [hDet] <;> ring
  have hDetDvd : ∀ i j, Λ.M.det ∣ (m : ℤ) * Λ.M i j := by
    intro i j
    apply det_dvd_of_lattice_multiplier Λ hN hE m
    intro t ht
    have h0 := hPointBound10 _ (single_mem_product_lattice Λ 0 (hLatticeZero t ht))
    have h1 := hPointBound10 _ (single_mem_product_lattice Λ 1 (hLatticeOne t ht))
    rw [hp0] at h0
    rw [hp1] at h1
    have hCoordZeroTwo := coord_mem_lattice_of_supported Λ h0 2
    have hCoordZeroThree := coord_mem_lattice_of_supported Λ h0 3
    have hCoordOneTwo := coord_mem_lattice_of_supported Λ h1 2
    have hCoordOneThree := coord_mem_lattice_of_supported Λ h1 3
    rw [hBlockTwo] at hCoordZeroTwo hCoordOneTwo
    rw [hBlockThree] at hCoordZeroThree hCoordOneThree
    simp at hCoordZeroTwo hCoordZeroThree hCoordOneTwo hCoordOneThree
    fin_cases i <;> fin_cases j
    · convert hCoordOneThree using 1; simp only [a, Δ]; simp; ring
    · convert hCoordOneTwo using 1; simp only [b, Δ]; simp; ring
    · convert hCoordZeroThree using 1; simp only [c, Δ]; simp; ring
    · convert hCoordZeroTwo using 1; simp only [d, Δ]; simp; ring
  have h1 := dvd_of_dvd_mul Λ (m : ℤ) Λ.M.det hDetDvd
  have h2 : (Λ.N : ℤ) ∣ (m : ℤ) := Int.natAbs_dvd.mpr h1
  have h3 : Λ.N ∣ m := Int.natCast_dvd_natCast.mp h2
  exact le_trans (Nat.le_of_dvd (by omega) h3) hmLe9

end

end CyclicIsogenyBounds.PeriodMethod.LatticeCounting

namespace CyclicIsogenyBounds.PeriodMethod.Z

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.LatticeCounting Module

theorem index_bound_of_projection_counts : DoublingFromDerivBound := by
  intro l Λ D V hV hE H
  classical
  by_cases hN : Λ.N = 0
  · rw [hN]; exact Nat.zero_le _
  set K := 144 * D with hKDef
  have hK : 1 ≤ K := by
    by_contra hK0
    have hKZero : K = 0 := by omega
    obtain ⟨hJ8, h0⟩ := exists_embedding_complement V
    have hCardNe : hJ8.card ≠ 0 := by
      intro hc
      rw [Finset.card_eq_zero] at hc
      subst hc
      apply hV
      have := h0.sup_eq_top
      rwa [coordinate_subspace_empty, bot_sup_eq] at this
    have := H hJ8 h0 {0}
      (fun γ hγ => ⟨0, Λ.productPeriodLattice.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [hKZero] at this
    simp [zero_pow hCardNe] at this
  suffices h2 : Λ.N ≤ K ^ 2 from le_trans h2 (Nat.pow_le_pow_right hK (by norm_num))
  by_cases hWV : Λ.periodGraphPlane ≤ V
  · by_cases hVW : V ≤ Λ.periodGraphPlane
    · obtain rfl : V = Λ.periodGraphPlane := le_antisymm hVW hWV
      exact index_le_sq_of_graph_count Λ hN hE K H
    · obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.mpr hV)
      have hlt : Λ.periodGraphPlane < V := lt_of_le_of_ne hWV (fun h => hVW (h ▸ le_rfl))
      have h3 : 3 ≤ finrank ℂ V := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [period_graph_plane_finrank] at this
        omega
      have hKerNeTop : LinearMap.ker ℓ ≠ ⊤ := fun h => hℓ (LinearMap.ker_eq_top.mp h)
      have h4 : finrank ℂ (LinearMap.ker ℓ) ≤ 3 := by
        have := Submodule.finrank_lt hKerNeTop
        simp at this
        omega
      have hVEq7 : V = LinearMap.ker ℓ := Submodule.eq_of_le_of_finrank_le hle (by omega)
      subst hVEq7
      exact index_le_sq_of_hyperplane_count Λ hN hE ℓ hℓ hWV K H
  · obtain ⟨hJ8, h0⟩ := exists_embedding_complement V
    have hs := one_le_sig_of_not_le Λ h0 hWV
    have hb := H hJ8 h0 {0}
      (fun γ hγ => ⟨0, Λ.productPeriodLattice.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [Finset.card_singleton, one_mul] at hb
    have hThreeLe : 3 ≤ hJ8.card := by
      by_contra hlt
      push Not at hlt
      have h1 : K ^ hJ8.card ≤ K ^ 2 := Nat.pow_le_pow_right hK (by omega)
      have h2 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ sig Λ h0 := Nat.le_self_pow (by omega) _
      omega
    have hdim := Submodule.finrank_add_eq_of_isCompl h0
    rw [finrank_coordSubspace_eq_card, Module.finrank_fin_fun] at hdim
    have hV1 : finrank ℂ V ≤ 1 := by omega
    have hInfNeBot : Λ.periodGraphPlane ⊓ V ≠ ⊥ := by
      intro hbot
      rw [sig_eq_two_of_graph_inf_eq_bot Λ h0 hbot] at hb
      have hCardLeFour : hJ8.card ≤ 4 := by
        have := Finset.card_le_univ hJ8
        simpa using this
      have h1 : K ^ hJ8.card ≤ K ^ 4 := Nat.pow_le_pow_right hK hCardLeFour
      nlinarith
    obtain ⟨v, hVMem2, hvNe7⟩ := (Submodule.ne_bot_iff _).mp hInfNeBot
    have hvV : v ∈ V := (Submodule.mem_inf.mp hVMem2).2
    have hvMem12 : v ∈ Λ.periodGraphPlane := (Submodule.mem_inf.mp hVMem2).1
    have hVEq7 : V = ℂ ∙ v := by
      symm
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV)
      rw [finrank_span_singleton hvNe7]
      exact hV1
    subst hVEq7
    exact index_le_sq_of_line_count Λ hN hE v hvNe7 hvMem12 K H

end CyclicIsogenyBounds.PeriodMethod.Z
