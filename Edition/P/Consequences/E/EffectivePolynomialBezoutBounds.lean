/- Reading edition
Establishes explicit degree and denominator bounds for Bézout representations of bounded
integral polynomials and proves that the bounding constant is monotone and primitive
recursive.
-/

module
public import P.Consequences.R.RationalPolynomialSizeAndGapBounds
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def polynomialCountBound (e H : ℕ) : ℕ := (2 * e + 1) ^ (2 * e + 1) * (H + 1) ^ (2 * e)

theorem bezout_constant_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : polynomialCountBound e H ≤ polynomialCountBound e' H' := by
  unfold polynomialCountBound
  refine Nat.mul_le_mul ?_ ?_
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem primrec_bezout_constant : Primrec₂ polynomialCountBound := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hExpBound : Primrec fun p : ℕ × ℕ => 2 * p.1 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst
  have hPrimrecOdd : Primrec fun p : ℕ × ℕ => 2 * p.1 + 1 := Primrec.nat_add.comp hExpBound (Primrec.const 1)
  exact Primrec.nat_mul.comp (hPowPrimrec.comp hPrimrecOdd hPrimrecOdd)
    (hPowPrimrec.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) hExpBound)

private lemma IntegralPolynomialSize.exists_int_lift {p : ℚ[X]} {e H : ℕ} (h : IntegralPolynomialSize p e H) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = p ∧ ∀ i, |P.coeff i| ≤ (H : ℤ) := by
  have hl : p ∈ lifts (Int.castRingHom ℚ) := (lifts_iff_coeff_lifts p).mpr fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨P, hP⟩ := mem_lifts p |>.mp hl
  refine ⟨P, hP, fun i => ?_⟩
  obtain ⟨z, hz, hzi⟩ := h.2 i
  have hc : ((P.coeff i : ℤ) : ℚ) = z := by
    rw [hzi, ← hP, coeff_map, eq_intCast]
  rw [show P.coeff i = z by exact_mod_cast hc]
  exact hz

private lemma resultant_ne_zero_of_coprime_max_deg {p q : ℚ[X]} (hpq : IsCoprime p q) {N : ℕ}
    (hNBound2 : max p.natDegree q.natDegree = N) (hN : 1 ≤ N) : p.resultant q N N ≠ 0 := by
  rcases le_total q.natDegree p.natDegree with h | h
  · have hpBound : p.natDegree = N := by omega
    have hp0 : p ≠ 0 := by rintro rfl;    simp at hpBound; omega
    have key := resultant_add_right_deg   (f := p) (g := q) (m := N) (n := q.natDegree)
      (k := N - q.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← hpBound, coeff_natDegree]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp0)) (resultant_ne_zero p q hpq)
  · have hqBound3 : q.natDegree = N := by omega
    have hqPos2 : q ≠ 0 := by rintro rfl; simp at hqBound3; omega
    have key := resultant_add_left_deg    (f := p) (g := q) (m := p.natDegree) (n := N)
      (k := N - p.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← hqBound3, coeff_natDegree]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hqPos2)))
      (resultant_ne_zero p q hpq)

private lemma bounded_of_scaled_integer_polynomial {Y : ℤ[X]} {R : ℤ} (hR : R ≠ 0) {e B : ℕ} (hd : Y.natDegree ≤ e)
    (hRRestrict : |R| ≤ (B : ℤ)) (hYBound3 : ∀ i, |Y.coeff i| ≤ (B : ℤ)) :
    RationalPolynomialSize (C ((R : ℚ)⁻¹) * Y.map (Int.castRingHom ℚ)) e B := by
  have hMapEvalEq : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨R.natAbs, Int.natAbs_pos.mpr hR, ?_, ?_, fun i => ?_⟩
  · have : (R.natAbs : ℤ) ≤ B := by rw [Int.natCast_natAbs]; exact hRRestrict
    exact_mod_cast this
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    exact (natDegree_map_le).trans hd
  · have hm : ((R.natAbs : ℕ) : ℚ) = |(R : ℚ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rcases lt_or_gt_of_ne hR with h | h
    · refine ⟨-Y.coeff i, by rw [abs_neg]; exact hYBound3 i, ?_⟩
      have hRNeg : (R : ℚ) < 0 := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_neg hRNeg]
      field_simp
      push_cast
      ring
    · refine ⟨Y.coeff i, hYBound3 i, ?_⟩
      have hPos2 : (0 : ℚ) < R := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_pos hPos2]
      field_simp

theorem exists_bounded_bezout_representation {p q f : ℚ[X]} {e H H' : ℕ} (hpq : IsCoprime p q) (hp : IntegralPolynomialSize p e H)
    (hq : IntegralPolynomialSize q e H) (hN : 1 ≤ max p.natDegree q.natDegree)
    (hf : IntegralPolynomialSize f (2 * max p.natDegree q.natDegree - 1) H') :
    ∃ c d : ℚ[X], c.natDegree ≤ max p.natDegree q.natDegree - 1 ∧
      d.natDegree ≤ max p.natDegree q.natDegree - 1 ∧ c * p + d * q = f ∧
      RationalPolynomialSize c e (polynomialCountBound e H * (H' + 1)) ∧
          RationalPolynomialSize d e (polynomialCountBound e H * (H' + 1)) := by
  have hNe : max p.natDegree q.natDegree ≤ e := max_le hp.1 hq.1
  have hNotDvd : p.natDegree ≤ max p.natDegree q.natDegree := le_max_left _ _
  have hqAux3 : q.natDegree ≤ max p.natDegree q.natDegree := le_max_right _ _
  have hres := resultant_ne_zero_of_coprime_max_deg hpq rfl hN
  generalize max p.natDegree q.natDegree = N at hN hf hNe hNotDvd hqAux3 hres ⊢
  obtain ⟨P, hPp, hPointMem2⟩ := hp.exists_int_lift
  obtain ⟨Q, hQq, hGrowth6⟩ := hq.exists_int_lift
  obtain ⟨F, hFf, hFH⟩ := hf.exists_int_lift
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hNatDegEq : P.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hPp]; exact hNotDvd
  have hQAux : Q.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hQq]; exact hqAux3
  have hDiff : F ∈ degreeLT ℤ (N + N) := by
    have h1 : F.natDegree ≤ 2 * N - 1 := by rw [← natDegree_map_eq_of_injective hinj, hFf]; exact hf.1
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show F.natDegree < N + N by omega))
  have hR : P.resultant Q N N ≠ 0 := by
    intro h0
    rw [← hPp, ← hQq, resultant_map_map, h0, map_zero] at hres
    exact hres rfl
  obtain ⟨Y, hYDef⟩ : ∃ Y, Y = adjSylvester (m := N) (n := N) P Q ⟨F, hDiff⟩ := ⟨_, rfl⟩
  have hY : P * (Y.2 : ℤ[X]) + Q * (Y.1 : ℤ[X]) = C (P.resultant Q N N) * F := by
    have := congr(($(sylveserMap_comp_adjSylvester P Q hNatDegEq hQAux) ⟨F, hDiff⟩).1)
    rw [LinearMap.comp_apply, ← hYDef] at this
    simpa [Algebra.smul_def] using this
  have hApproxOf : ∀ k l, |P.sylvester Q N N k l| ≤ (H : ℤ) := by
    intro k l
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) l <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> simp [hPointMem2, hGrowth6]
  set A := (N + N).factorial * (H + 1) ^ (N + N) with hADef
  have hadj : ∀ i j, |(P.sylvester Q N N).adjugate i j| ≤ (A : ℤ) := by
    intro i j
    rw [Matrix.adjugate_apply]
    have h := Matrix.det_le (A := (P.sylvester Q N N).updateRow j (Pi.single i 1))
      (abv := AbsoluteValue.abs) (x := ((H + 1 : ℕ) : ℤ)) ?_
    · simpa [hADef, Fintype.card_fin, nsmul_eq_mul] using h
    · intro k l
      simp only [AbsoluteValue.abs_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · simp
        · simp only [abs_zero]; positivity
      · exact (hApproxOf k l).trans (by push_cast; omega)
  have hRA : |P.resultant Q N N| ≤ (A : ℤ) := by
    have h := Matrix.det_le (A := P.sylvester Q N N) (abv := AbsoluteValue.abs) (x := ((H + 1 : ℕ) : ℤ))
      fun k l => (hApproxOf k l).trans (by push_cast; omega)
    simpa [resultant, hADef, Fintype.card_fin, nsmul_eq_mul] using h
  have hCoeffBound : ∀ j, (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j =
      ∑ l, (P.sylvester Q N N).adjugate j l * F.coeff l := by
    intro j
    rw [hYDef, adjSylvester, ← LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (N + N))
      (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv), LinearMap.toMatrix_toLin]
    simp [Matrix.mulVec, dotProduct]
  have hYBound3 : ∀ j, |(((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j| ≤
      (((N + N) * A * H' : ℕ) : ℤ) := by
    intro j
    rw [hCoeffBound]
    calc |∑ l, (P.sylvester Q N N).adjugate j l * F.coeff l|
        ≤ ∑ l, |(P.sylvester Q N N).adjugate j l * F.coeff l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin (N + N), (A : ℤ) * H' := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hadj j l) (hFH l) (abs_nonneg _) (by positivity)
      _ = (((N + N) * A * H' : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hZeroTerm : ∀ (Z : degreeLT ℤ N) k, N ≤ k → (Z : ℤ[X]).coeff k = 0 := fun Z k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Z.2).trans_le (by exact_mod_cast hk))
  have hdeg : ∀ Z : degreeLT ℤ N, (Z : ℤ[X]).natDegree ≤ N - 1 := fun Z =>
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hZeroTerm Z k (by omega)
  have hK : (N + N) * A ≤ polynomialCountBound e H := by
    unfold polynomialCountBound
    rw [hADef, ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) (by omega))
    calc (N + N) * (N + N).factorial ≤ (N + N) * (N + N) ^ (N + N) :=
          Nat.mul_le_mul le_rfl (Nat.factorial_le_pow _)
      _ = (N + N) ^ (N + N + 1) := by ring
      _ ≤ (2 * e + 1) ^ (N + N + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * e + 1) ^ (2 * e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : ∀ z : ℤ, |z| ≤ (((N + N) * A * H' : ℕ) : ℤ) → |z| ≤ ((polynomialCountBound e H * (H' + 1) : ℕ) : ℤ) := by
    intro z hz
    refine hz.trans ?_
    have : (N + N) * A * H' ≤ polynomialCountBound e H * (H' + 1) :=
      (Nat.mul_le_mul hK le_rfl).trans (Nat.mul_le_mul le_rfl (Nat.le_succ _))
    exact_mod_cast this
  have hRRestrict : |P.resultant Q N N| ≤ ((polynomialCountBound e H * (H' + 1) : ℕ) : ℤ) := by
    refine hRA.trans ?_
    have : A ≤ polynomialCountBound e H * (H' + 1) :=
      (Nat.le_mul_of_pos_left A (by omega)).trans (hK.trans (Nat.le_mul_of_pos_right _ (by omega)))
    exact_mod_cast this
  have hYAux : ∀ k, |(Y.2 : ℤ[X]).coeff k| ≤ ((polynomialCountBound e H * (H' + 1) : ℕ) : ℤ) := by
    intro k
    by_cases hk : k < N
    · refine hB _ ?_
      have h := hYBound3 (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr,
        degreeLT.basis_repr] at h
    · rw [hZeroTerm Y.2 k (by omega), abs_zero]; positivity
  have hYBound : ∀ k, |(Y.1 : ℤ[X]).coeff k| ≤ ((polynomialCountBound e H * (H' + 1) : ℕ) : ℤ) := by
    intro k
    by_cases hk : k < N
    · refine hB _ ?_
      have h := hYBound3 (finSumFinEquiv (Sum.inl ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl,
        degreeLT.basis_repr] at h
    · rw [hZeroTerm Y.1 k (by omega), abs_zero]; positivity
  have hMapEvalEq : ((P.resultant Q N N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨C ((P.resultant Q N N : ℚ)⁻¹) * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ),
    C ((P.resultant Q N N : ℚ)⁻¹) * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (hdeg Y.2)),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (hdeg Y.1)), ?_,
    bounded_of_scaled_integer_polynomial hR ((hdeg Y.2).trans (by omega)) hRRestrict hYAux,
    bounded_of_scaled_integer_polynomial hR ((hdeg Y.1).trans (by omega)) hRRestrict hYBound⟩
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hY
  simp only [Polynomial.map_add, Polynomial.map_mul, hPp, hQq, hFf, eq_intCast, Polynomial.map_intCast] at h
  calc C ((P.resultant Q N N : ℚ)⁻¹) * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ) * p +
        C ((P.resultant Q N N : ℚ)⁻¹) * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ) * q =
        C ((P.resultant Q N N : ℚ)⁻¹) * (p * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ) +
          q * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ)) := by ring
    _ = f := by rw [h, ← C_eq_intCast, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hMapEvalEq, C_1, one_mul]

end ArithmeticResults
