/- Reading edition
Combines a tensor-action compatibility statement with a diagonal-block hypothesis to
obtain a block-reduced bound, by extracting change-of-basis matrices and box budgets from
the hypotheses.
-/

import P.Varieties.A.AdelicSlopesAndInvariants
set_option autoImplicit false

open Matrix
namespace ProjectiveVarieties2.K

theorem block_reduction_of_tensor_action : TensorActionLaws → BlockSmithDecomposition → ValuativeSemistabilityBound := by
  intro al scaleChain Ω ι Λ _ _ _ _ m d n κ x hn hull K _ φ O l phiO b z
  obtain ⟨k, k', c, scaledBoxBudget, hEquivAux2, u, u', rfl⟩ := scaleChain K ι Λ O κ l b
  obtain ⟨φ', hφ⟩ : ∃ φ' : Ω →+* O, φ ∘ x = O.subtype ∘ φ' ∘ x := ⟨φ.codRestrict O phiO, rfl⟩
  obtain ⟨w, w0, s, e⟩ := hull _ ((IsLocalRing.residue O).comp φ') (k'.map (IsLocalRing.residue O))
    (fun i j h => (congrArg (IsLocalRing.residue O) (hEquivAux2 i j h)).trans (map_zero _))
    (((IsLocalRing.residue O).map_det k').symm.trans_ne (u'.map (IsLocalRing.residue O)).ne_zero)
  obtain ⟨J, hIndexJ⟩ := Function.ne_iff.1 w0
  obtain ⟨I, -, l⟩ := Finset.univ.exists_max_image (fun I => O.valuation (act2 (k.map O.subtype * diagonal c * k'.map O.subtype) (φ ∘ x) I))
    ⟨J, Finset.mem_univ J⟩
  refine ⟨I, ?_⟩
  have ch : O.valuation (nestedMinorProduct n (k.map O.subtype * diagonal c * k'.map O.subtype)) ≤ ∏ i, O.valuation (c i) ^ n i := by
    rw [((al K ι m d n _ (k'.map O.subtype) 0).2.2.2.1 fun i j h => (congrArg O.subtype (hEquivAux2 i j fun t => h (hn i j t))).trans (map_zero _)).1,
      ((al K ι m d n _ (diagonal c) 0).2.2.2.1 fun i j h => diagonal_apply_ne c fun t => h (congrArg n t)).1, ((al K ι m d n 1 1 0).2.2.1 c).1,
      ← ((al O ι m d n k 1 0).2.2.2.2.1 K O.subtype).2, ← ((al O ι m d n k' 1 0).2.2.2.2.1 K O.subtype).2, map_mul, map_mul, map_prod]
    simp only [map_pow]
    exact (mul_le_of_le_one_right' (O.valuation_le_one _)).trans (mul_le_of_le_one_left' (O.valuation_le_one _))
  have one_le_I_two : (k⁻¹).map O.subtype * (k.map O.subtype * diagonal c * k'.map O.subtype) = diagonal c * k'.map O.subtype := by
    rw [← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul k u, Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  generalize k.map O.subtype * diagonal c * k'.map O.subtype = g at l ch one_le_I_two
  have key : ∀ J, w J ≠ 0 → ∏ i, O.valuation (c i) ^ wt J i ≤ O.valuation (act2 g (φ ∘ x) I) := fun J h => by
    have un : O.valuation (act2 (k'.map O.subtype) (φ ∘ x) J) = 1 := by
      rw [hφ, ← ((al O ι m d n k' 1 _).2.2.2.2.1 K O.subtype).1]
      refine (O.valuation_eq_one_iff _).1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun t => h (s J ?_))
      exact (congrFun ((al O ι m d n k' 1 (φ' ∘ x)).2.2.2.2.1 _ (IsLocalRing.residue O)).1 J).symm.trans t
    have v := congrArg (fun t => O.valuation (t J)) (al K ι m d n ((k⁻¹).map O.subtype) g (φ ∘ x)).1
    beta_reduce at v
    rw [one_le_I_two, (al K ι m d n _ _ _).1, ((al K ι m d n 1 1 _).2.2.1 c).2, map_mul, un, mul_one, map_prod] at v
    simp only [map_pow] at v
    refine v.trans_le (Valuation.map_sum_le _ fun J' _ => (map_mul _ _ _).trans_le ?_)
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun s _ => (k⁻¹ (J s) (J' s)).2))).trans (l J' (Finset.mem_univ _))
  have hPos13 : ∑ I, w I ≠ 0 := fun t => hIndexJ (Finset.sum_eq_zero_iff.1 t J (Finset.mem_univ J))
  refine ch.trans ((pow_le_pow_iff_left₀ zero_le zero_le hPos13).1 ?_)
  calc _ = ∏ J, (∏ i, O.valuation (c i) ^ wt J i) ^ (d * w J) := by
        simp only [← Finset.prod_pow, ← pow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_pow_eq_pow_sum, mul_comm, ← e, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun J _ => by ring)
    _ ≤ ∏ J, O.valuation (act2 g (φ ∘ x) I) ^ (d * w J) := Finset.prod_le_prod' fun J _ => by
        by_cases h : w J = 0
        · rw [h, mul_zero, pow_zero, pow_zero]
        · exact pow_le_pow_left' (key J h) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, pow_mul]

end ProjectiveVarieties2.K
