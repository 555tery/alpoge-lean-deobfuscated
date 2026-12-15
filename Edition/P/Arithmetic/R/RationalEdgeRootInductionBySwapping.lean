/- Reading edition
Combines integer weight induction, coordinate exchange, root parity and reciprocal weight
multiplicity bounds to handle rational edge roots and roots with rational powers.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial

namespace EdgeRootInduction

noncomputable def swapVariablesEquiv : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

theorem point_map_swap_variables2 : automorphismPointMap swapVariablesEquiv = Prod.swap := by
  funext z
  simp [automorphismPointMap, swapVariablesEquiv, ev]
  rfl

theorem total_degree_swap (f : BinaryPolynomial2) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h : rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) f) = f := by
    rw [rename_rename]
    convert rename_id_apply f using 3
    funext i
    simp
  calc f.totalDegree = _ := by rw [h]
    _ ≤ _ := totalDegree_rename_le _ _

theorem degree_zero_swap (f : BinaryPolynomial2) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  rwa [Equiv.swap_apply_right] at h

theorem imported_below_subset {f : BinaryPolynomial2} {S T : Set (ℚ × ℚ)} (h : S ⊆ T) : BoundedBelowOnSublattice f T →
    BoundedBelowOnSublattice f S := by
  rintro ⟨M, b, hM, hb⟩
  exact ⟨M, b, hM, fun z hz => hb z (h hz)⟩

theorem not_below_of_simple_edge_root (hEven : BoundedBelowEvenMultiplicity) {f : BinaryPolynomial2} {lam μ : ℚ} {a : ℝ}
    {S : Set (ℚ × ℚ)} (hf : IsMaxWeight f lam μ) (hLamBound : 0 < lam) (ha : 0 < a) (hk : edgeRootMultiplicity f lam μ a = 1)
    (hS : HoldsForPositiveParameters (curveNeighborhood lam a) (· ⊆ S)) : ¬ BoundedBelowOnSublattice f S := by
  obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
  intro hB
  have h := hEven f lam μ a κ c hf hLamBound ha hκ hc (imported_below_subset hsub hB)
  rw [hk] at h
  exact Nat.not_even_one h

theorem transfer_tail_from_swap (hT : CoordinateChangeTransport) {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)}
    (h : SectorExceptionalCase (rename (Equiv.swap (0 : Fin 2) 1) f) (Prod.swap ⁻¹' S)) : SectorExceptionalCase f S := by
  have hp := point_map_swap_variables2
  have h' := (hT swapVariablesEquiv f S (by rw [hp]; rfl)).2.2.2.2.2.1
  rw [hp] at h'
  exact h' h

theorem transfer_sparse_from_swap (hT : CoordinateChangeTransport) {f : BinaryPolynomial2} {T : Set (ℚ × ℚ)}
    (h : HasPowerSavingCount (rename (Equiv.swap (0 : Fin 2) 1) f) T) : HasPowerSavingCount f (Prod.swap ⁻¹' T) := by
  have hp := point_map_swap_variables2
  have h' := (hT swapVariablesEquiv f T (by rw [hp]; rfl)).2.2.2.2.2.2
  rw [hp, Set.image_swap_eq_preimage_swap] at h'
  exact h' (fun z => ⟨z.swap, rfl⟩) h

theorem integer_weight_induction_case (hAddStep : IntegerSlopeReduction) {f : BinaryPolynomial2} {n : ℕ} {μ r : ℚ} {S : Set (ℚ × ℚ)}
    (hf : IsMaxWeight f n μ) (hn : (0 : ℚ) < n) (hS : HoldsForPositiveParameters (curveNeighborhood n (r : ℝ)) (· ⊆ S))
    (h3 : 3 ≤ f.totalDegree) (hLamBound : (n : ℚ) ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (IH : ∀ g : BinaryPolynomial2, IsMaxWeight g n μ → (edgePolynomial g n μ).natTrailingDegree =
        edgeRootMultiplicity f n μ r → SectorConclusion g n) :
    HoldsForPositiveParameters (curveNeighborhood n (r : ℝ)) (HasPowerSavingCount f) ∨ SectorExceptionalCase f S := by
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn
  refine hAddStep f n μ r S hf hn1 hS h3 ?_ IH
  rcases hLamBound with h | h
  · exact Or.inl (le_antisymm (by exact_mod_cast h) hn1)
  · exact Or.inr h

theorem reciprocal_weight_induction_case (hEstimates : PowerSavingClosure) (hT : CoordinateChangeTransport)
    (hAddStep : IntegerSlopeReduction) (hSM : SwapPreservesSlice)
    (hST : SwapCurveNeighborhood) (hRS : UnitFractionMultBound) {f : BinaryPolynomial2} {q : ℕ} {μ r : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)}
    (hq : 2 ≤ q) (hr : a ^ q = r) (hf : IsMaxWeight f (1 / q) μ) (ha : 0 < a)
    (hk : 1 ≤ edgeRootMultiplicity f (1 / q) μ a) (hS : HoldsForPositiveParameters (curveNeighborhood (1 / q) a)
        (· ⊆ S)) (h3 : 3 ≤ f.totalDegree)
    (h2 : 2 ≤ f.degreeOf 1)
    (IH : ∀ (g : BinaryPolynomial2) (n : ℕ) (ν : ℚ), IsMaxWeight g n ν → 1 ≤ n →
      (edgePolynomial g n ν).natTrailingDegree = edgeRootMultiplicity f (1 / q) μ a →
      ((n : ℚ) = 1 / q ∨ edgeRootMultiplicity f (1 / q) μ a < (edgePolynomial f (1 / q) μ).natDegree) → SectorConclusion g n) :
    HoldsForPositiveParameters (curveNeighborhood (1 / q) a) (HasPowerSavingCount f) ∨ SectorExceptionalCase f S := by
  have hqPos2 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hLamBound : (0 : ℚ) < 1 / q := by positivity
  have hinv : (1 : ℚ) / (1 / q) = q := one_div_one_div _
  have hExp : (1 / (((1 : ℚ) / q : ℚ) : ℝ)) = q := by push_cast; exact one_div_one_div _
  have hRoot5 : a ^ (-(q : ℝ)) = ((r⁻¹ : ℚ) : ℝ) := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, hr, Rat.cast_inv]
  have hrPos : (0 : ℝ) < ((r⁻¹ : ℚ) : ℝ) := by rw [← hRoot5]; positivity
  have hInvSmul : ((r⁻¹ : ℚ) : ℝ) ^ (-(1 / ((q : ℚ) : ℝ))) = a := by
    rw [← hRoot5, ← Real.rpow_mul ha.le, Rat.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [show -(q : ℝ) * -(1 / (q : ℝ)) = 1 by field_simp, Real.rpow_one]
  obtain ⟨hWeightSpan, hMultCast⟩ := hSM f (1 / q) μ a hf hLamBound ha
  rw [hinv] at hWeightSpan hMultCast
  rw [hExp, hRoot5] at hMultCast
  have hlt : edgeRootMultiplicity f (1 / q) μ a < (edgePolynomial f (1 / q) μ).natDegree := by
    have h := hRS f q μ a hf (by omega) ha
    calc edgeRootMultiplicity f (1 / q) μ a < 2 * edgeRootMultiplicity f (1 / q) μ a := by omega
      _ ≤ q * edgeRootMultiplicity f (1 / q) μ a := Nat.mul_le_mul_right _ hq
      _ ≤ _ := h
  have hS' : HoldsForPositiveParameters (curveNeighborhood q ((r⁻¹ : ℚ) : ℝ)) (· ⊆ Prod.swap ⁻¹' S) := by
    obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
    obtain ⟨κ', c', hκ', hc', hSubset4⟩ := hST q _ κ c hqPos2 hrPos hκ
    rw [hInvSmul] at hSubset4
    exact ⟨κ', c', hκ', hc', hSubset4.trans (Set.preimage_mono hsub)⟩
  have hTLe : 3 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree := by
    rw [total_degree_swap]; exact h3
  have h2' : 2 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 := by
    rw [degree_zero_swap]; exact h2
  rcases hAddStep _ q _ r⁻¹ (Prod.swap ⁻¹' S) hWeightSpan (by omega) hS' hTLe (Or.inr h2')
      (fun g hg ht => IH g q _ hg (by omega) (ht.trans hMultCast) (Or.inr hlt)) with h | h
  · left
    obtain ⟨κ, c, hκ, hc, homogeneous_eq_span_variable_pow⟩ := h
    obtain ⟨κ', c', hκ', hc', hsub⟩ := hST (1 / q) a κ c hLamBound ha hκ
    rw [hinv, hExp, hRoot5] at hsub
    exact ⟨κ', c', hκ', hc', (hEstimates f).1 _ _ hsub (transfer_sparse_from_swap hT homogeneous_eq_span_variable_pow)⟩
  · exact Or.inr (transfer_tail_from_swap hT h)

end EdgeRootInduction

open EdgeRootInduction in
theorem assemble_edge_root_induction : RootStripAssembly := by
  intro hEstimates hT hEven hSieveEstimate hAddStep hSM hST hRS f lam μ a S hf hLamBound ha hk hS h3 h2 hOneLeLam IH
  by_cases hA : lam.den = 1 ∧ ∃ r : ℚ, a = r
  · obtain ⟨hden, r, rfl⟩ := hA
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, lam = n := by
      refine ⟨lam.num.toNat, ?_⟩
      have h1 := (Rat.den_eq_one_iff lam).mp hden
      have h2 : (lam.num.toNat : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hLamBound).le
      rw [← Int.cast_natCast, h2, h1]
    exact integer_weight_induction_case hAddStep hf hLamBound hS h3 hOneLeLam
      (fun g hg ht => IH g n μ hg (Nat.cast_pos.mp hLamBound) ht (Or.inl rfl))
  by_cases hB : lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r
  · obtain ⟨hnum, r, hr⟩ := hB
    have hTwoLe7 : 2 ≤ lam.den := by
      by_contra hlt
      have h1 : lam.den = 1 := by have := lam.den_pos; omega
      exact hA ⟨h1, r, by rw [h1, pow_one] at hr; exact hr⟩
    have hlq : lam = 1 / (lam.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den lam]
      rw [hnum, Int.cast_one]
    generalize lam.den = q at hTwoLe7 hr hlq
    subst hlq
    exact reciprocal_weight_induction_case hEstimates hT hAddStep hSM hST hRS hTwoLe7 hr hf ha hk hS h3 h2 IH
  rcases hSieveEstimate f lam μ a hf hLamBound ha hk hA hB with h | h | ⟨hq, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hq, not_below_of_simple_edge_root hEven hf hLamBound ha h1 hS⟩))

end ArithmeticCore.Deduction2.BinaryValues2
