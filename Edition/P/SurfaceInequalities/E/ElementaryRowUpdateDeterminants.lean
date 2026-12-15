/- Reading edition
Records how matrices act on a family s through products and row updates of the identity,
then uses this to enlarge a submodule by one prime-torsion element while scaling the
determinant by the prime norm.
-/

import P.SurfaceInequalities.F.FinitePlaceLatticeIndexLemmas

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
namespace lattice_index_height_proof
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem combine_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) :
    matrixSmulFamily (A * B) s = fun i => ∑ k, A i k • matrixSmulFamily B s k := by
  funext i
  simp only [matrixSmulFamily, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem det_one_updateRow {n : ℕ} (i0 : Fin n) (w : Fin n → E) :
    ((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w).det = w i0 := by
  have h : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) E) k) = w := by
    funext j; simp [Finset.sum_apply, Matrix.one_apply]
  have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) i0 w
  rw [h, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

theorem combine_updateRow_mul {n : ℕ} (importedConstantZero : Matrix (Fin n) (Fin n) E) (s : Fin n → K) (i0 : Fin n) (w : Fin n → E)
    (m : K) (hm : ∑ k, w k • matrixSmulFamily importedConstantZero s k = m) :
    matrixSmulFamily (((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w) * importedConstantZero) s = Function.update (matrixSmulFamily importedConstantZero s) i0 m := by
  rw [combine_mul_apply]
  funext i
  by_cases hi : i = i0
  · rw [hi]; simp [Matrix.updateRow_self, hm]
  · simp [Matrix.one_apply, hi]

theorem exists_matrix_sup_span_det_mul_norm (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (s : Fin n → K) (M0 : Submodule (𝓞 E) K) (m : K)
    (hm : m ∉ M0) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) (importedConstantZero : Matrix (Fin n) (Fin n) E)
    (h0 : Good (FinitePlace.mk P) M0 s importedConstantZero) :
    ∃ B, Good (FinitePlace.mk P) (M0 ⊔ Submodule.span (𝓞 E) {m}) s B ∧
      FinitePlace.mk P B.det = FinitePlace.mk P importedConstantZero.det * Ideal.absNorm P.asIdeal := by
  have hAux30 := not_mem_local_span_of_ideal_smul P M0 m hm hP
  obtain ⟨π, hImageSpec2, hValPi⟩ := exists_mem_prime_finite_place_eq_inv_norm P
  set v := FinitePlace.mk P with hvDef
  set p : E := algebraMap (𝓞 E) E π with hp
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact_mod_cast (zero_lt_one.trans this)
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at hValPi; exact (inv_pos.mpr hN).ne' hValPi.symm
  have h2 : p • m ∈ Submodule.span (forall_mem_countable v) (Set.range (matrixSmulFamily importedConstantZero s)) := by
    rw [h0.2, ← integers_smul_eq_algebraMap_smul]; exact Submodule.subset_span (hP π hImageSpec2)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h2
  set c' : Fin n → E := fun i => (c i : E) with hcPrimeEq
  have hc' : ∑ i, c' i • matrixSmulFamily importedConstantZero s i = p • m := by
    rw [← hc]; simp only [hcPrimeEq, valSubring_smul_eq_coe_smul2]
  have hcSpec : ∀ i, v (c' i) ≤ 1 := fun i => (finite_places_valuation_correspondence.mem_valuation_subring_iff_le_one2 v _).mp (c i).2
  have limMatrix_eq_of_congr : ∑ i, (c' i / p) • matrixSmulFamily importedConstantZero s i = m := by
    have e : ∀ i, (c' i / p) • matrixSmulFamily importedConstantZero s i = p⁻¹ • (c' i • matrixSmulFamily importedConstantZero s i) := fun i => by
      rw [div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.smul_sum, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]
  obtain ⟨i0, hiBound3⟩ : ∃ i0, v (c' i0) = 1 := by
    by_contra hno
    apply hAux30
    rw [← h0.2, ← limMatrix_eq_of_congr]
    refine Submodule.sum_mem _ fun i _ => smul_mem_of_mem_valuation_subring ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [finite_places_valuation_correspondence.mem_valuation_subring_iff_le_one2, map_div₀, hValPi, div_inv_eq_mul]
    have hlt : v (c' i) < 1 := lt_of_le_of_ne (hcSpec i) (fun h => hno ⟨i, h⟩)
    have := finite_place_le_inv_abs_norm_of_lt_one2 P hlt
    calc v (c' i) * (Ideal.absNorm P.asIdeal : ℝ)
        ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ * Ideal.absNorm P.asIdeal :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hc0 : c' i0 ≠ 0 := fun h => by rw [h, map_zero] at hiBound3; exact zero_ne_one hiBound3
  refine ⟨(1 : Matrix (Fin n) (Fin n) E).updateRow i0 (fun i => c' i / p) * importedConstantZero, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, det_one_updateRow]
    exact mul_ne_zero (div_ne_zero hc0 hp0) h0.1
  · rw [combine_updateRow_mul importedConstantZero s i0 _ m limMatrix_eq_of_congr]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
      · have hri : Function.update (matrixSmulFamily importedConstantZero s) i0 m i = matrixSmulFamily importedConstantZero s i := by simp [hi]
        rw [hri]
        have : matrixSmulFamily importedConstantZero s i ∈ Submodule.span (forall_mem_countable v) (M0 : Set K) := by
          rw [← h0.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)                 this
    · set S := Submodule.span (forall_mem_countable v) (Set.range (Function.update (matrixSmulFamily importedConstantZero s) i0 m)) with hS
      have hPowLeS : m ∈ S := Submodule.subset_span ⟨i0, by simp⟩
      have hOther3 : ∀ i, i ≠ i0 → matrixSmulFamily importedConstantZero s i ∈ S := fun i hi =>
        Submodule.subset_span ⟨i, by simp [hi]⟩
      have hsplit : c' i0 • matrixSmulFamily importedConstantZero s i0 + ∑ k ∈ Finset.univ.erase i0, c' k • matrixSmulFamily importedConstantZero s k = p • m := by
        rw [← hc']; exact Finset.add_sum_erase Finset.univ (fun k => c' k • matrixSmulFamily importedConstantZero s k) (Finset.mem_univ i0)
      have e : matrixSmulFamily importedConstantZero s i0 = (c' i0)⁻¹ • (p • m - ∑ k ∈ Finset.univ.erase i0, c' k • matrixSmulFamily importedConstantZero s k) := by
        rw [← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hr0 : matrixSmulFamily importedConstantZero s i0 ∈ S := by
        rw [e]
        refine smul_mem_of_mem_valuation_subring (inv_mem_valSubring_of_eq_one hiBound3) (sub_mem (smul_mem_of_mem_valuation_subring (algebraMap_integers_mem_valSubring v π) hPowLeS)
          (Submodule.sum_mem _ fun k hk => smul_mem_of_mem_valuation_subring (c k).2 (hOther3 k (Finset.ne_of_mem_erase hk))))
      have hr : ∀ i, matrixSmulFamily importedConstantZero s i ∈ S := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hr0
        · exact hOther3 i hi
      have hMBound : Submodule.span (forall_mem_countable v) (M0 : Set K) ≤ S := by
        rw [← h0.2, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine add_mem (hMBound (Submodule.subset_span hy)) ?_
      rw [integers_smul_eq_algebraMap_smul]; exact smul_mem_of_mem_valuation_subring (algebraMap_integers_mem_valSubring v r) hPowLeS
  · rw [Matrix.det_mul, det_one_updateRow]
    simp only [map_mul, map_div₀, hiBound3, hValPi, one_div, inv_inv]
    ring

end lattice_index_height_proof
end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
