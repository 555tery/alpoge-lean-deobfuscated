/- Reading edition
Shows that coefficients in an independent family are unique, matrix change of basis
composes, and the drop between two orthonormal norms on a subspace equals the log of a
determinant
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.NormedBasisChange

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem coeff_eq_of_sum_smul_eq3 {m : ℕ} {F : Fin m → V} (hF : LinearIndependent Ω F) {a a' : Fin m → Ω}
    (h : ∑ j, a j • F j = ∑ j, a' j • F j) : a = a' := by
  funext j
  have := Fintype.linearIndependent_iff.mp hF (a - a')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

theorem sum_smul_sum_eq_mul_smul {m : ℕ} (F : Fin m → V) (g N : Matrix (Fin m) (Fin m) Ω) (i : Fin m) :
    ∑ j, g i j • ∑ k, N j k • F k = ∑ k, (g * N) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem det_ne_zero_of_independent_combination {m : ℕ} {F u : Fin m → V} (h : Matrix (Fin m) (Fin m) Ω)
    (hu : LinearIndependent Ω u) (hh : ∀ i, u i = ∑ k, h i k • F k) : h.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw0
  have hs : ∑ i, w i • u i = 0 := by
    have : ∑ i, w i • u i = ∑ k, (Matrix.vecMul w h) k • F k := by
      simp only [hh, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    rw [this, hw]
    simp
  funext i
  exact Fintype.linearIndependent_iff.mp hu w hs i

theorem volume_change_of_basis_and_det_ne_zero {m : ℕ} (hEnergyAux : VolumeTransformByDet) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : IsOrthonormal2 b ν E) (hF : IsOrthonormal2 b ν' F) (hSpecialized : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) (u : Fin m → V) (hu : ∀ i, u i ∈ W)
    (hli : LinearIndependent Ω u) :
    size2 (determinantNorm Ω ν u) - size2 (determinantNorm Ω ν' u) + size2 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hg4 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • E j := fun i =>
    IsOrthonormal2.mem_span_of (u i) (hSpecialized ▸ hu i)
  have importedConstantH : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • F j := fun i =>
    IsOrthonormal2.mem_span_of (u i) (hFs ▸ hu i)
  choose g hg using hg4
  choose h hh using importedConstantH
  have hIdentity3 : Matrix.of h = Matrix.of g * N := by
    funext i
    apply coeff_eq_of_sum_smul_eq3 hF.linear_independent2
    rw [← sum_smul_sum_eq_mul_smul F (Matrix.of g) N i]
    simp only [Matrix.of_apply]
    rw [← hh i, hg i]
    simp only [hN]
  have hvBound : determinantNorm Ω ν u = b (Matrix.of g).det := by
    rw [← hEnergyAux Ω V b ν m E (Matrix.of g) hE]
    congr 1
    funext i
    exact hg i
  have hFamily6 : determinantNorm Ω ν' u = b (Matrix.of h).det := by
    rw [← hEnergyAux Ω V b ν' m F (Matrix.of h) hF]
    congr 1
    funext i
    exact hh i
  have hd : (Matrix.of h).det ≠ 0 := det_ne_zero_of_independent_combination (Matrix.of h) hli hh
  have hm : (Matrix.of h).det = (Matrix.of g).det * N.det := by
    rw [hIdentity3, Matrix.det_mul]
  rw [hm] at hd
  have hg0 : b (Matrix.of g).det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hNBound : b N.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  refine ⟨?_, right_ne_zero_of_mul hd⟩
  rw [hvBound, hFamily6, hm, map_mul, neg_log_mul hg0 hNBound]
  ring

theorem drop_add_negLog_det_eq_zero {m : ℕ} (hEnergyAux : VolumeTransformByDet) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : IsOrthonormal2 b ν E) (hF : IsOrthonormal2 b ν' F) (hSpecialized : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) : drop ν ν' W + size2 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hk : finrank Ω W = m := HasOrthogonalBasis.finrank_eq_of_span_eq hE hSpecialized
  have : FiniteDimensional Ω W := HasOrthogonalBasis.finite_dimensional2 ⟨m, E, hSpecialized, hE⟩
  obtain ⟨hli, -⟩ := linearIndependent_and_span_base W
  have hmem := basis_vector_mem W
  unfold drop
  revert hli hmem
  generalize base_proof W = u
  revert u
  rw [hk]
  intro u hli hmem
  exact volume_change_of_basis_and_det_ne_zero hEnergyAux hE hF hSpecialized hFs N hN u hmem hli

theorem orthonormal_left_of_append {r s : ℕ} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : IsOrthonormal2 b ν (Fin.append e e')) : IsOrthonormal2 b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    · simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem valuation_det_le_pow2 {s : ℕ} (A : Matrix (Fin s) (Fin s) Ω) (C : ℝ≥0) (h : ∀ i j, b (A i j) ≤ C) :
    b A.det ≤ C ^ s := by
  rw [Matrix.det_apply]
  apply Valuation.map_sum_le
  intro σ _
  have hp : b (∏ i, A (σ i) i) ≤ C ^ s := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun i => b (A (σ i) i)) C fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg]; exact hp

end ArithmeticCore.ValuedFunctionFields.NormedBasisChange

namespace ArithmeticCore.ValuedFunctionFields

open Module NormedBasisChange
open scoped NNReal

theorem drop_restriction_step_holds : DropRestrictionStep := by
  intro hSub hEnergyAux _ _ Ω V _ _ _ b ν ν' W W' c hν hν' hle hc hcmp
  obtain ⟨r, s, e, e', he, hE, hBasis7⟩ := hSub Ω V b ν W W' hν hle
  obtain ⟨r₁, s₁, f, f', hf, hF, hfPrimeSpec⟩ := hSub Ω V b ν' W W' hν' hle
  have heSpec2 := orthonormal_left_of_append hBasis7
  have hfSpec5 := orthonormal_left_of_append hfPrimeSpec
  have hr : r₁ = r := by
    rw [← HasOrthogonalBasis.finrank_eq_of_span_eq hfSpec5 hf, HasOrthogonalBasis.finrank_eq_of_span_eq heSpec2 he]
  subst hr
  have hs : r₁ + s₁ = r₁ + s := by
    rw [← HasOrthogonalBasis.finrank_eq_of_span_eq hfPrimeSpec hF, HasOrthogonalBasis.finrank_eq_of_span_eq hBasis7 hE]
  have hs' : s₁ = s := by omega
  subst hs'
  set E := Fin.append e e' with hEEq
  set F := Fin.append f f' with hFDef
  have hx : ∀ i, ∃ a : Fin (r₁ + s₁) → Ω, E i = ∑ j, a j • F j := fun i =>
    IsOrthonormal2.mem_span_of (E i) (by rw [hF, ← hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose N₀ hN using hx
  let N : Matrix (Fin (r₁ + s₁)) (Fin (r₁ + s₁)) Ω := Matrix.of N₀
  have hN : ∀ i, E i = ∑ j, N i j • F j := hN
  have hNBound : ∀ i j, N (Fin.castAdd s₁ i) (Fin.natAdd r₁ j) = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := IsOrthonormal2.mem_span_of (e i) (hf ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i ∈ Submodule.span Ω (Set.range f))
    have h1 : N (Fin.castAdd s₁ i) = Fin.append a 0 := by
      apply coeff_eq_of_sum_smul_eq3 hfPrimeSpec.linear_independent2
      rw [← hN]
      simp only [hEEq, hFDef, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
      exact ha
    rw [h1]
    simp
  let P := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N
  let A := P.toBlocks₁₁
  let D := P.toBlocks₂₂
  have hP : P = Matrix.fromBlocks A 0 P.toBlocks₂₁ D := by
    rw [← Matrix.fromBlocks_toBlocks P]
    congr 1
    funext i j
    show N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
    simpa [N] using hNBound i j
  have hDetAux4 : N.det = A.det * D.det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hP, Matrix.det_reindex_self]
  have hA : ∀ i, e i = ∑ j, A i j • f j := by
    intro i
    have h1 := hN (Fin.castAdd s₁ i)
    simp only [hEEq, hFDef, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hNBound, zero_smul,
      Finset.sum_const_zero, add_zero] at h1
    exact h1
  obtain ⟨hW, hd⟩ := drop_add_negLog_det_eq_zero hEnergyAux hBasis7 hfPrimeSpec hE hF N hN
  obtain ⟨hW', -⟩ := drop_add_negLog_det_eq_zero hEnergyAux heSpec2 hfSpec5 he hf A hA
  rw [hDetAux4] at hd hW
  have hNonneg : b A.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hD0 : b D.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  rw [map_mul, neg_log_mul hNonneg hD0] at hW
  have hEntryBound : ∀ i j, b (D i j) ≤ c⁻¹ := by
    intro i j
    have hmem : e' i ∈ W := hE ▸ Submodule.subset_span ⟨Fin.natAdd r₁ i, by simp [hEEq]⟩
    have h1 := hcmp (e' i) hmem
    have h2 : ν (e' i) = 1 := by simpa [hEEq] using hBasis7.apply (Fin.natAdd r₁ i)
    have h3 : ν' (e' i) = Finset.univ.sup fun k => b (N (Fin.natAdd r₁ i) k) := by
      have := hN (Fin.natAdd r₁ i)
      simp only [hEEq, Fin.append_right] at this
      rw [this]
      exact hfPrimeSpec _
    have h4 : b (D i j) ≤ ν' (e' i) := by
      rw [h3]
      have := Finset.le_sup (f := fun k => b (N (Fin.natAdd r₁ i) k)) (Finset.mem_univ (Fin.natAdd r₁ j))
      exact this
    rw [h2] at h1
    rw [NNReal.le_inv_iff_mul_le hc.ne']
    calc b (D i j) * c = c * b (D i j) := mul_comm _ _
      _ ≤ c * ν' (e' i) := by gcongr
      _ ≤ 1 := h1
  have hBounded3 : size2 (c⁻¹ ^ s₁) ≤ size2 (b D.det) := neg_log_le_of_le (pos_iff_ne_zero.mpr hD0) (valuation_det_le_pow2 D _ hEntryBound)
  rw [neg_log_pow, neg_log_inv] at hBounded3
  rw [HasOrthogonalBasis.finrank_eq_of_span_eq hBasis7 hE, HasOrthogonalBasis.finrank_eq_of_span_eq heSpec2 he]
  push_cast
  linarith

end ArithmeticCore.ValuedFunctionFields
