/- Reading edition
Shows that enlarging a lattice by index k shifts the sum over finite places of log
determinants of local coordinate matrices by exactly log k. This is used to compare a
lattice with the span of given generators.
-/

import P.SurfaceInequalities.E.ElementaryRowUpdateDeterminants
import P.SurfaceInequalities.P.PrimeTorsionLatticeIndexSteps

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
namespace lattice_index_height_proof
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem exists_matrices_log_det_add_log_index (k : ℕ) : ∀ {n : ℕ} (s : Fin n → K) (M0 M : Submodule (𝓞 E) K), M0 ≤ M →
    M0.toAddSubgroup.relIndex M.toAddSubgroup = k → k ≠ 0 →
    ∀ hBetaPos : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, Good v M0 s (hBetaPos v)) →
    {v : FinitePlace E | v (hBetaPos v).det ≠ 1}.Finite →
    ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, Good v M s (β v)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) =
        ∑ᶠ v : FinitePlace E, Real.log (v (hBetaPos v).det) + Real.log k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n s M0 M hle hk hkReal hBetaPos hBeta hSupNonneg
  by_cases hMSq : M ≤ M0
  · have hExpandEq : M0 = M := le_antisymm hle hMSq
    subst hExpandEq
    refine ⟨hBetaPos, hBeta, hSupNonneg, ?_⟩
    have h1 : k = 1 := by rw [← hk]; exact AddSubgroup.relIndex_self _
    rw [h1, Nat.cast_one, Real.log_one, add_zero]
  · obtain ⟨m, hmM, hm, P, hP⟩ := exists_prime_torsion_element M0 M (by rw [hk]; exact hkReal) hMSq
    set hSqLeCube := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
    have hLeOne2 : M0 ≤ hSqLeCube := le_sup_left
    have hMapLe : hSqLeCube ≤ M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hmM)
    have hidx1 := relIndex_sup_span_eq_absNorm P M0 m hm hP
    have hmul := AddSubgroup.relIndex_mul_relIndex M0.toAddSubgroup hSqLeCube.toAddSubgroup M.toAddSubgroup
      hLeOne2 hMapLe
    set k' := hSqLeCube.toAddSubgroup.relIndex M.toAddSubgroup with hk'
    rw [hidx1, hk] at hmul
    have hN1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    have hkPrimeNeZero : k' ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact hkReal hmul.symm
    have hkLt4 : k' < k := by
      rw [← hmul]; exact lt_mul_left (Nat.pos_of_ne_zero hkPrimeNeZero) hN1
    have loc : ∀ v : FinitePlace E, ∃ B, Good v hSqLeCube s B ∧ v B.det = v (hBetaPos v).det *
        (if v.maximalIdeal = P then (Ideal.absNorm P.asIdeal : ℝ) else 1) := by
      intro v
      by_cases hWitness : v.maximalIdeal = P
      · have symplecticPoly : v = FinitePlace.mk P := by rw [← hWitness, FinitePlace.mk_maximalIdeal]
        subst symplecticPoly
        obtain ⟨B, hB, hMatVec⟩ := exists_matrix_sup_span_det_mul_norm P s M0 m hm hP (hBetaPos _) (hBeta _)
        refine ⟨B, hB, ?_⟩
        rw [if_pos hWitness]; exact hMatVec
      · refine ⟨hBetaPos v, ⟨(hBeta v).1, ?_⟩, by rw [if_neg hWitness, mul_one]⟩
        rw [(hBeta v).2, local_span_sup_eq_of_other_prime v P hWitness M0 m hP]
    choose hBetaLower2 hBetaLe hEq23 using loc
    have hDetAux : ∀ v : FinitePlace E, v (hBetaPos v).det ≠ 0 := fun v =>
      (FinitePlace.pos_iff.mpr (hBeta v).1).ne'
    have hPApply : ∀ v : FinitePlace E, v.maximalIdeal = P → v = FinitePlace.mk P := fun v h => by
      rw [← h, FinitePlace.mk_maximalIdeal]
    have hStep13 : {v : FinitePlace E | v (hBetaLower2 v).det ≠ 1}.Finite := by
      apply (hSupNonneg.union (Set.finite_singleton (FinitePlace.mk P))).subset
      intro v hWitness
      by_contra hno
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at hno
      apply hWitness
      rw [hEq23, hno.1, one_mul, if_neg]
      intro h; exact hno.2 (hPApply v h)
    obtain ⟨β, hβ, hfin, hsum⟩ := ih k' hkLt4 s hSqLeCube M hMapLe rfl hkPrimeNeZero hBetaLower2 hBetaLe hStep13
    refine ⟨β, hβ, hfin, ?_⟩
    rw [hsum]
    have hNPos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast (zero_lt_one.trans hN1)
    have hsplit : ∀ v : FinitePlace E, Real.log (v (hBetaLower2 v).det) = Real.log (v (hBetaPos v).det) +
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0) := by
      intro v
      rw [hEq23]
      split_ifs
      · rw [Real.log_mul (hDetAux v) hNPos.ne']
      · rw [mul_one, add_zero]
    have hSupportFinite7 : (Function.support fun v : FinitePlace E => Real.log (v (hBetaPos v).det)).Finite := by
      apply hSupNonneg.subset
      intro v hWitness
      simp only [Function.mem_support] at hWitness
      show v (hBetaPos v).det ≠ 1
      intro h1
      exact hWitness (by rw [h1, Real.log_one])
    have hSupportBound : (Function.support fun v : FinitePlace E =>
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0)).Finite := by
      apply (Set.finite_singleton (FinitePlace.mk P)).subset
      intro v hWitness
      simp only [Function.mem_support] at hWitness
      rw [Set.mem_singleton_iff]
      by_contra hno
      exact hWitness (if_neg (fun h => hno (hPApply v h)))
    rw [finsum_congr hsplit, finsum_add_distrib hSupportFinite7 hSupportBound,
      finsum_eq_single _ (FinitePlace.mk P) (fun v hWitness => if_neg (fun h => hWitness (hPApply v h))),
      if_pos (FinitePlace.maximalIdeal_mk P), ← hmul, Nat.cast_mul,
      Real.log_mul hNPos.ne' (by exact_mod_cast hkPrimeNeZero), add_assoc]

end lattice_index_height_proof

open NumberField in
theorem lattice_index_height_proof : IndexFromValuations := by
  intro _ E K _ _ _ _ M n s hfg hli hSqrtM hMs
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  have hle : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hSqrtM j)
  have hfin := lattice_index_height_proof.rel_index_span_ne_zero_of_fg s M hfg hMs
  have hGood : ∀ v : FinitePlace E, lattice_index_height_proof.Good v N s 1 := by
    intro v
    refine ⟨by simp, ?_⟩
    have hrows : lattice_index_height_proof.matrixSmulFamily (1 : Matrix (Fin n) (Fin n) E) s = s := by
      funext i; simp [lattice_index_height_proof.matrixSmulFamily, Matrix.one_apply]
    rw [hrows]
    apply le_antisymm
    · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
    · rw [Submodule.span_le]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [lattice_index_height_proof.integers_smul_eq_algebraMap_smul]; exact lattice_index_height_proof.smul_mem_of_mem_valuation_subring (lattice_index_height_proof.algebraMap_integers_mem_valSubring v r) hx
  have hSupNonneg : {v : FinitePlace E | v (1 : Matrix (Fin n) (Fin n) E).det ≠ 1}.Finite := by
    simp
  obtain ⟨β, hβ, hImageFinite, hsum⟩ := lattice_index_height_proof.exists_matrices_log_det_add_log_index _ s N M hle rfl hfin (fun _ => 1) hGood hSupNonneg
  refine ⟨hfin, β, fun v => hβ v, hImageFinite, ?_⟩
  rw [hsum]
  simp only [Matrix.det_one, map_one, Real.log_one, finsum_zero, zero_add]
  rfl

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
