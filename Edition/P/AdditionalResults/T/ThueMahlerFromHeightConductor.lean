/- Reading edition
Derives a computable Thue–Mahler height bound over number fields from a height versus
conductor inequality, with an explicit monotone constant built from summed auxiliary
constants and a polynomial degree factor.
-/

module
public import P.AdditionalResults.E.EffectiveDiophantineBoundStatements
public import P.AdditionalResults.T.ThreeProjectiveRootsAndBinaryFormHeights

@[expose] public section

namespace ReciprocalBoundConsequences

open NumberField Module StatementData ArithmeticResults Polynomial

def thueMahlerConst (A : ℕ → ℕ → ℕ) (d n N : ℕ) : ℕ :=
  2 * (24 * threeRootExtensionBound d n + 6) +
    (∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N) * (1 + threeRootExtensionBound d n) +
    15 * threeRootExtensionBound d n + 5

theorem thueMahlerConst_mono {A A' : ℕ → ℕ → ℕ} (h : ∀ d n, A d n ≤ A' d n) (d n N : ℕ) :
    thueMahlerConst A d n N ≤ thueMahlerConst A' d n N := by
  unfold thueMahlerConst
  gcongr with k
  exact h k N

theorem thueMahlerConst_computable {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable (fun p : ℕ × ℕ × ℕ => thueMahlerConst A p.1 p.2.1 p.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hd : Computable (fun p : ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hN : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
  have hPowBound8 : ∀ k : ℕ, Computable (fun p : ℕ × ℕ × ℕ => p.2.1 ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const 1
    | succ k ih => simpa [pow_succ] using mul.comp ih hn
  have hC : Computable (fun p : ℕ × ℕ × ℕ => threeRootExtensionBound p.1 p.2.1) := by
    have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
    unfold threeRootExtensionBound
    exact add.comp (add.comp (hPowBound8 3) (mul.comp (add.comp (add.comp (hPowBound8 2) hn) (c 1))
      (mul.comp (mul.comp (mul.comp (c 2) hd) (hPowBound8 4)) (add.comp (mul.comp (add.comp
        (mul.comp hd (hPowBound8 3)) (c 1)) (add.comp hn (c 2))) (c 1))))) (add.comp hn (c 2))
  have hS : Computable (fun p : ℕ × ℕ × ℕ =>
      ∑ k ∈ Finset.range (p.1 * p.2.1 ^ 3 + 1), A k p.2.2) := by
    refine (Computable.nat_rec (add.comp (mul.comp hd (hPowBound8 3)) (Computable.const 1))
      (Computable.const 0) (h := fun p q => q.2 + A q.1 p.2.2) ?_).of_eq fun p => ?_
    · exact (add.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd) (hN.comp Computable.fst))).to₂
    · induction p.1 * p.2.1 ^ 3 + 1 with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
  have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
  unfold thueMahlerConst
  exact add.comp (add.comp (add.comp (mul.comp (c 2) (add.comp (mul.comp (c 24) hC) (c 6)))
    (mul.comp hS (add.comp (c 1) hC))) (mul.comp (c 15) hC)) (c 5)

private theorem log_abs_discr_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem thueMahler_family_of_heightConductor {A : ℕ → ℕ → ℕ} (hA : heightConductorFamily A) :
    thueMahlerFamily (thueMahlerConst A) := by
  intro d n N ε hn hε F _ _ hDetNe6 f hermitian_pairing_neg_left hroots hCoeffBound S μ w x z hμ hw hz hx hzLeS hF
  obtain ⟨L, _, _, _, p, q, hDegLeOne, hqDegree2, hHeight, hqHeight, hPoint4⟩ :=
    exists_three_bounded_projective_roots d n F hDetNe6 f hermitian_pairing_neg_left hroots hCoeffBound
  set ε' : ℝ := 1 / ((N : ℝ) + 1) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hEpsPrimeLeOne : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set C : ℝ := (threeRootExtensionBound d n : ℝ) with hCEq
  have hCNonneg : 0 ≤ C := Nat.cast_nonneg _
  set A' : ℝ := ((∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N : ℕ) : ℝ) with hA'
  have hAPrime5 : 0 ≤ A' := Nat.cast_nonneg _
  have hUpper3 : ∀ k ≤ d * n ^ 3, (A k N : ℝ) ≤ A' := fun k hk => by
    rw [hA']
    exact_mod_cast Finset.single_le_sum (f := fun k => A k N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hDL := log_abs_discr_nonneg L
  have hAL : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε') * logarithmicRadical2 y + A' * (1 + Real.log |(discr L : ℝ)|) := fun y hy0 hy1 =>
    (hA _ N L rfl y hy0 hy1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hUpper3 _ hDegLeOne) (by linarith)))
  have hg : (f.map (algebraMap F L)).natDegree ≤ n := natDegree_map_le.trans hermitian_pairing_neg_left
  have hCoeffAux5 : ∀ i, IsIntegral ℤ ((f.map (algebraMap F L)).coeff i) := fun i => by
    rw [coeff_map]
    exact (hCoeffBound i).map (IsScalarTower.toAlgHom ℤ F L)
  have hPoint3 : ∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
      (p i = 1 ∧ q i = 0 ∧ (f.map (algebraMap F L)).natDegree < n) := fun i =>
    (hPoint4 i).imp id fun h => ⟨h.1, h.2.1, natDegree_map_le.trans_lt h.2.2⟩
  have hF' : homogeneousEval2 n (f.map (algebraMap F L)) (algebraMap F L x) (algebraMap F L z) =
      algebraMap F L μ * algebraMap F L w := by
    rw [homogenized_eval_map, hF, map_mul]
  have key := height_ratio_le_of_three_roots hAL hε'0 hg hCoeffAux5 p q hqHeight hPoint3 (primesAbove L S)
    (algebraMap F L μ) (algebraMap F L w) (algebraMap F L x) (algebraMap F L z)
    ((_root_.map_ne_zero _).2 hμ) hw.algebraMap2 ((_root_.map_ne_zero _).2 hz) hx.algebraMap2
    hzLeS.algebraMap2 hF'
  rw [← map_div₀, height_algebraMap_eq, height_algebraMap_eq] at key
  have hSL := normalized_log_norm_primesAbove_le (L := L) S
  have hSetAux8 := normalized_log_norm_nonneg (primesAbove L S)
  have hμ0 := ht_nonneg μ
  have hCoeffAux19 : 0 ≤ coefficientHeightSum f := Finset.sum_nonneg fun i _ => ht_nonneg _
  have hBaseNonneg4 := log_abs_discr_nonneg F
  set X := 1 + coefficientHeightSum f + Real.log |(discr F : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hH : ∑ i, (ht (p i) + ht (q i)) ≤ 3 * C * X := by
    have h : ∀ i, ht (p i) + ht (q i) ≤ C * X := fun i =>
      (hHeight i).trans (mul_le_mul_of_nonneg_left (by linarith) hCNonneg)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  have hHNonneg : 0 ≤ ∑ i, (ht (p i) + ht (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (ht_nonneg _) (ht_nonneg _)
  have e1 : (1 + ε') * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) ≤ 2 * ((24 * C + 6) * X) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by norm_num)
  have e2 : A' * (1 + Real.log |(discr L : ℝ)|) ≤ A' * ((1 + C) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hAPrime5
  have e3 : (1 + ε') * (normalizedLogNormSum (primesAbove L S) + ht μ) ≤ (1 + ε) * (normalizedLogNormSum S + ht μ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hEstimate12 : ((thueMahlerConst A d n N : ℕ) : ℝ) * X =
      2 * ((24 * C + 6) * X) + A' * ((1 + C) * X) + 15 * C * X + 5 * X := by
    simp only [thueMahlerConst, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hA',
      hCEq]
    ring
  rw [hEstimate12]
  nlinarith

end ReciprocalBoundConsequences
