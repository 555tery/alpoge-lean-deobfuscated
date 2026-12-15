/- Reading edition
Extends algebraic descent for logarithmic differentials to pairs carrying a rational
valuation character by analyzing algebraic units and polynomial differentials.
-/

import P.Arithmetic.R.ResidueRelationForAlgebraicUnits
import P.Arithmetic.S.SimpleResidueRootPolynomial
import P.Arithmetic.V.ValuationsOfAlgebraicPowers

noncomputable section

open Polynomial

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.AugmentedLogDescent

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem log_differential_mul2 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : logDifferential2 k (x * y) = logDifferential2 k x + logDifferential2 k y := by
  simp only [logDifferential2, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

theorem log_differential_pow_eq_cast_smul {x : L} (hx : x ≠ 0) (e : ℕ) : logDifferential2 k (x ^ e) = (e : L) • logDifferential2 k x := by
  rcases e with _ | e
  · simp [logDifferential2]
  simp only [logDifferential2, Derivation.leibniz_pow, smul_smul, ← Nat.cast_smul_eq_nsmul L]
  congr 1
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem valuation_character_pow {O : ValuationSubring L} {l : L → ℚ} (hl : IsValuationCharacter O l) {x : L} (hx : x ≠ 0) (e : ℕ) :
    l (x ^ e) = e * l x := by
  induction e with
  | zero => simpa using hl.2 1 (by simp)
  | succ e ih =>
    rw [pow_succ, hl.1 _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem smul_mem_log_pair_span {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : c ∈ O)
    {v : Ω[L⁄k] × L} (hWitness : v ∈ augmentedLogLattice k O l E) : c • v ∈ augmentedLogLattice k O l E :=
  Submodule.smul_mem _ (⟨c, hc⟩ : O) hWitness

theorem zero_pair_mem_augmented_lattice {O : ValuationSubring L} {l : L → ℚ} {E : Set L} :
    ((0 : Ω[L⁄k]), (0 : L)) ∈ augmentedLogLattice k O l E :=
  (augmentedLogLattice k O l E).zero_mem

theorem rat_cast_mem_valuation_subring {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L) q]; exact hk _

theorem vertical_mem_of_valuation_lt_one {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ augmentedLogLattice k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem log_pair_mem_of_mem {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {a : L} (ha : a ∈ E) (ha0 : a ≠ 0) :
    (logDifferential2 k a, (l a : L)) ∈ augmentedLogLattice k O l E :=
  Submodule.subset_span (Or.inl ⟨a, ⟨ha, ha0⟩, rfl⟩)

theorem smul_log_pair_eq {l : L → ℚ} {a : L} (ha0 : a ≠ 0) :
    a • (logDifferential2 k a, (l a : L)) = (KaehlerDifferential.D k L a, a * (l a : L)) := by
  ext
  · simp [logDifferential2, smul_smul, mul_inv_cancel₀ ha0]
  · simp

theorem d_pair_mem_of_integral {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    (hl : IsValuationCharacter O l) {a : L} (ha : a ∈ E) (haO : a ∈ O) :
    (KaehlerDifferential.D k L a, (0 : L)) ∈ augmentedLogLattice k O l E := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero]; exact zero_pair_mem_augmented_lattice
  have h1 := smul_mem_log_pair_span haO (log_pair_mem_of_mem (k := k) (l := l) (O := O) ha ha0)
  rw [smul_log_pair_eq ha0] at h1
  have h2 : ((0 : Ω[L⁄k]), a * (l a : L)) ∈ augmentedLogLattice k O l E := by
    rcases (O.valuation_le_one_iff a).2 haO |>.lt_or_eq with hlt | heq
    · apply vertical_mem_of_valuation_lt_one
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (rat_cast_mem_valuation_subring hk _))).trans_lt hlt
    · rw [hl.2 a heq, Rat.cast_zero, mul_zero]; exact zero_pair_mem_augmented_lattice
  have := Submodule.sub_mem _ h1 h2
  simpa using this

theorem small_smul_log_lattice_mem_augmented {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {μ : L} (hμ : O.valuation μ < 1) {ω : Ω[L⁄k]} (hω : ω ∈ logDifferentialSpan2 k O E) :
    (μ • ω, (0 : L)) ∈ augmentedLogLattice k O l E := by
  have hMuMem7 : μ ∈ O := (O.valuation_le_one_iff _).1 hμ.le
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases ha0 : a = 0
    · subst ha0; simp only [logDifferential2, map_zero, smul_zero]; exact zero_pair_mem_augmented_lattice
    have h1 := smul_mem_log_pair_span hMuMem7 (log_pair_mem_of_mem (k := k) (l := l) (O := O) ha ha0)
    have h2 : ((0 : Ω[L⁄k]), μ * (l a : L)) ∈ augmentedLogLattice k O l E := by
      apply vertical_mem_of_valuation_lt_one
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (rat_cast_mem_valuation_subring hk _))).trans_lt hμ
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    ext <;> simp
  | zero => simp only [smul_zero]; exact zero_pair_mem_augmented_lattice
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    ext <;> simp [smul_add]
  | smul r x _ hx =>
    have := Submodule.smul_mem _ r hx
    convert this using 1
    ext
    · simp only [Prod.smul_fst]
      rw [smul_comm]
    · simp

theorem d_aeval_eq_derivative_add_coeffs {E : IntermediateField k L} (Q : E[X]) (x : L) :
    KaehlerDifferential.D k L (aeval x Q) = aeval x (derivative Q) • KaehlerDifferential.D k L x +
      ∑ i ∈ Finset.range (Q.natDegree + 1), x ^ i • KaehlerDifferential.D k L (Q.coeff i : L) := by
  set P := Q.map (algebraMap E L)
  have h1 : aeval x Q = P.eval x := by rw [aeval_def, eval₂_eq_eval_map]
  have h2 : aeval x (derivative Q) = (derivative P).eval x := by
    rw [aeval_def, eval₂_eq_eval_map, derivative_map]
  have hn : P.natDegree = Q.natDegree := natDegree_map _
  have hc : ∀ i, P.coeff i = (Q.coeff i : L) := fun i => coeff_map _ _
  rw [h1, h2, eval_eq_sum_range, derivative_eval, sum_over_range _ (by simp), hn]
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hc, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]

theorem is_algebraic_aeval {E : IntermediateField k L} {x : L} (hx : IsAlgebraic E x) (Q : E[X]) :
    IsAlgebraic E (aeval x Q) := by
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  have : Algebra.adjoin E {x} ≤ integralClosure E L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  exact this (aeval_mem_adjoin_singleton E x)

theorem log_pair_mem_of_algebraic_unit [CharZero k] [IsAlgClosed L] (alg : AlgebraicLogDifferentialMemSpan) {O : ValuationSubring L} {l : L → ℚ}
    {E : IntermediateField k L} (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : IsValuationCharacter O l) {ε : L}
    (hε : O.valuation ε = 1) (hEpsAux6 : IsAlgebraic E ε) : (logDifferential2 k ε, (0 : L)) ∈ augmentedLogLattice k O l E := by
  obtain ⟨Q, hMemO11, hQ2, hQAux⟩ := exists_residue_relation_unit_deriv2 hk hε (exists_residue_relation_of_alg_unit hε hEpsAux6)
  have hEpsMem3 : ε ∈ O := (O.valuation_le_one_iff _).1 hε.le
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have hDiffMem5 : (KaehlerDifferential.D k L (aeval ε Q), (0 : L)) ∈ augmentedLogLattice k O l E := by
    by_cases hμ0 : aeval ε Q = 0
    · rw [hμ0, map_zero]; exact zero_pair_mem_augmented_lattice
    have hM4 : logDifferential2 k (aeval ε Q) ∈ logDifferentialSpan2 k O E := alg k L O E _ hk (is_algebraic_aeval hEpsAux6 Q)
    have := small_smul_log_lattice_mem_augmented (l := l) hk hQ2 hM4
    convert this using 2
    simp [logDifferential2, smul_smul, mul_inv_cancel₀ hμ0]
  have hsum : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ε ^ i • (KaehlerDifferential.D k L (Q.coeff i : L), (0 : L))) ∈ augmentedLogLattice k O l E :=
    Submodule.sum_mem _ fun i _ => smul_mem_log_pair_span (pow_mem hEpsMem3 i) (d_pair_mem_of_integral hk hl (Q.coeff i).2 (hMemO11 i))
  have hMainBound : (aeval ε (derivative Q) • KaehlerDifferential.D k L ε, (0 : L)) ∈ augmentedLogLattice k O l E := by
    have := Submodule.sub_mem _ hDiffMem5 hsum
    convert this using 1
    rw [d_aeval_eq_derivative_add_coeffs]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hu0 : aeval ε (derivative Q) ≠ 0 := by intro h; rw [h, map_zero] at hQAux; exact zero_ne_one hQAux
  have hunit : (aeval ε (derivative Q) * ε)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, hQAux, hε]; simp
  have := smul_mem_log_pair_span hunit hMainBound
  convert this using 1
  ext
  · simp only [logDifferential2, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

end ArithmeticCore.ImportedLogarithmicSpecialAck.AugmentedLogDescent

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open AugmentedLogDescent in
theorem augmented_descent_of_log_descent : AugmentedLogDescentStep := by
  intro alg k L _ _ _ _ _ O l E y hk hl hy hP3
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨e, he, a, hAMem2, ha0, hWitness⟩ := exists_pow_valuation_eq_of_algebraic (O := O) hy hP3
  have hyEq2 : y ^ e ≠ 0 := pow_ne_zero _ hy
  set ε := y ^ e / a with hEpsEq3
  have hε0 : ε ≠ 0 := div_ne_zero hyEq2 ha0
  have hε : O.valuation ε = 1 := by
    rw [hEpsEq3, map_div₀, hWitness, div_self]
    exact (Valuation.ne_zero_iff _).2 ha0
  have hAlg4 : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, hAMem2⟩ : E)
  have hEpsAux6 : IsAlgebraic E ε := by
    rw [isAlgebraic_iff_isIntegral] at hP3 hAlg4 ⊢
    rw [hEpsEq3, div_eq_mul_inv]
    exact (hP3.pow e).mul hAlg4.inv
  have h1 := log_pair_mem_of_algebraic_unit alg hk hl hε hEpsAux6
  have h2 : (logDifferential2 k a, (l a : L)) ∈ augmentedLogLattice k O l E := log_pair_mem_of_mem hAMem2 ha0
  have hPowEq6 : y ^ e = a * ε := by rw [hEpsEq3, mul_div_cancel₀ _ ha0]
  have hLogEps : l ε = 0 := hl.2 ε hε
  have hExpAux3 : (e : L) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have key : (logDifferential2 k y, (l y : L)) = (e : L)⁻¹ • ((logDifferential2 k a, (l a : L)) + (logDifferential2 k ε, (0 : L))) := by
    have hd : logDifferential2 k a + logDifferential2 k ε = (e : L) • logDifferential2 k y := by
      rw [← log_differential_mul2 ha0 hε0, ← hPowEq6, log_differential_pow_eq_cast_smul hy]
    have hl' : (l a : L) = (e : L) * (l y : L) := by
      have := valuation_character_pow hl hy e
      rw [hPowEq6, hl.1 _ _ ha0 hε0, hLogEps, add_zero] at this
      rw [this]; push_cast; ring
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, hd, smul_smul, inv_mul_cancel₀ hExpAux3, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, add_zero, hl', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hExpAux3,
        one_mul]
  rw [key]
  refine smul_mem_log_pair_span ?_ (Submodule.add_mem _ h2 h1)
  have : (e : L)⁻¹ = algebraMap k L (e : k)⁻¹ := by simp
  rw [this]; exact hk _

end ArithmeticCore.ImportedLogarithmicSpecialAck
