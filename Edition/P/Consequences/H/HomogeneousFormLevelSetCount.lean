/- Reading edition
Bounds by n the solutions on the line y = 0 of a degree n binary form equation equal to a
nonzero constant, then assembles a counting statement for such form equations.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Consequences.N.NumberFieldThueBoundFromCurves

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

private lemma homogeneous_level_set_axis_card_le {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (hnNonneg : n ≠ 0) :
    ({p : F × F | homogeneousEval n φ p.1 p.2 = m} ∩ {p | p.2 = 0}).encard ≤ n := by
  classical
  set P : F[X] := C (φ.coeff n) * X ^ n - C m with hPEq
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (coeff · 0) h
    simp only [hPEq, coeff_sub, coeff_C_mul_X_pow, coeff_C, Ne.symm hnNonneg, ↓reduceIte,
      coeff_zero, zero_sub, neg_eq_zero] at h0
    exact hm h0
  have hPdeg : P.natDegree ≤ n := (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _)
    (natDegree_C _).le).trans_eq (max_eq_left (Nat.zero_le _))
  calc _ ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
        refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
        · rintro ⟨a, b⟩ ⟨hab, hb⟩
          simp only [Set.mem_ofPred_eq] at hab hb
          subst hb
          rw [homogeneous_eval_zero_right] at hab
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, hPEq]
          simp [hab]
        · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
          simp only [Set.mem_ofPred_eq] at hb hb' h
          simp [h, hb, hb']
    _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)

theorem thue_equation_count : LiftedNumberFieldThueBound := by
  intro hDensity hModel10 G G' hG hGrowthPrime n hn F _ _ φ m hφ hm
  have hnNonneg : n ≠ 0 := by omega
  have hdeg : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := hDensity F n φ m (by omega) hm hφ.1 hpos
  have hSolution := hGrowthPrime n F K _ t y hK (hModel10 F K n φ m t y hn hm hφ hK hM) hM (superelliptic_polynomial_degree_le m hdeg)
    (superelliptic_polynomial_primitive φ hm hnNonneg)
  set S := {p : F × F | homogeneousEval n φ p.1 p.2 = m} with hS
  set b := n + finrank ℚ F
  have hNonzero : (S ∩ {p | p.2 ≠ 0}).encard ≤ G b := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) hSolution
    · rintro ⟨a, c⟩ ⟨hac, hc⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hac hc ⊢
      rw [homogeneous_eval_of_ne_zero hdeg a hc] at hac
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hac, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc, one_pow, one_mul]
    · rintro ⟨a, c⟩ ⟨-, hc⟩ ⟨a', c'⟩ ⟨-, hc'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hc hc' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hc] at h1
      rw [h1]
  obtain ⟨hlt, -, -, hmono, hBounded2, -⟩ := growth_closure_properties_hold G hG.1
  have hGOne : G b ≤ G^[1] b := by rw [Function.iterate_one]
  have hn1 : n ≤ G^[1] b := (Nat.le_add_right n _).trans ((hlt b).le.trans hGOne)
  have hsum : G b + n ≤ G' b :=
    ((hBounded2 1 b _ _ hGOne hn1).1.trans (hmono 2 99 b b (by norm_num) le_rfl)).trans (hG.2 b)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ G b + n := add_le_add hNonzero (homogeneous_level_set_axis_card_le φ hm hnNonneg)
    _ ≤ G' b := by exact_mod_cast hsum

end ArithmeticResults.Integral
