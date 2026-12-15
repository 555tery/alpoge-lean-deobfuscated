/- Reading edition
Constructs unique dual derivations, bounds the degrees needed to clear their denominators,
and uses iterated differentiation to obtain a bounded integer polynomial relation.
-/

import Mathlib
import P.AdditionalResults.E.EliminationFrameworkDefinitions
import P.AdditionalResults.U.UniqueExtensionOfDerivations
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.D.DerivationBoundsAtDiscreteValuations
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E.DualDerivationBounds

open MvPolynomial

noncomputable section

variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]

theorem chain_of_normal {R : Type*} [CommSemiring R] [Algebra R ValuedField] (d : Derivation ℚ ValuedField ValuedField)
    (hd : ∀ r : R, d (algebraMap R ValuedField r) = 0) (η : Fin 10 → ValuedField) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem derivation_map_int_eq_zero (d : Derivation ℚ ValuedField ValuedField) (r : ℤ) : d (algebraMap ℤ ValuedField r) = 0 := by
  rw [eq_intCast]; exact d.map_intCast r

theorem vars_pderiv_subset2 {R : Type*} [CommSemiring R] (k : Fin 10) (p : MvPolynomial (Fin 10) R) :
    (pderiv k p).vars ⊆ p.vars := by
  classical
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨β, hβ, hBetaWitness⟩ := hi
  refine ⟨β + Finsupp.single k 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hβ
    rw [mem_support_iff]
    intro h0; exact hβ (by rw [h0, zero_mul])
  · rw [Finsupp.mem_support_iff] at hBetaWitness ⊢
    rw [Finsupp.add_apply]; omega

theorem derivation_aeval_eq_pderiv3 (z : ℕ) (η : Fin 10 → ValuedField) (d : Derivation ℚ ValuedField ValuedField) (k : Fin 10) (hk : k.val < z)
    (hd : IsDualDerivationOn z η d k) (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ lowerIndexFinset z) :
    d (aeval η p) = aeval η (pderiv k p) := by
  classical
  rw [chain_of_normal d (derivation_map_int_eq_zero d) η p, Finset.sum_eq_single k]
  · rw [hd k hk, if_pos rfl, mul_one]
  · intro j _ hjk
    by_cases hj : j ∈ p.vars
    · have hzAux3 : j.val < z := by
        have := hp hj; simp only [lowerIndexFinset, Finset.mem_filter] at this; exact this.2
      rw [hd j hzAux3, if_neg hjk, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem dual_derivation_unique (z δ : ℕ) {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) (hG : IsGenericModel z δ ξ m η) (i : Fin 10)
    (d d' : Derivation ℚ ValuedField ValuedField) (hd : IsDualDerivationOn z η d i) (hd' : IsDualDerivationOn z η d' i) : d = d' := by
  obtain ⟨-, -, -, -, hfin, -, -⟩ := hG
  haveI := hfin
  haveI : Algebra.IsSeparable (baseField5 z η) ValuedField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := Algebra.FormallyEtale.of_isSeparable (baseField5 z η) ValuedField
  apply CyclicIsogenyBounds.G.ZeroEstimate.derivation_ext_formally_unramified ℚ (baseField5 z η) ValuedField d d'
  rintro ⟨a, ha⟩
  show d a = d' a
  have ha' : a ∈ IntermediateField.adjoin ℚ (η '' lowerIndexSet z) := ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hd j hj, hd' j hj]
  | algebraMap x => exact (d.map_algebraMap x).trans (d'.map_algebraMap x).symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

omit [Field ValuedField] [CharZero ValuedField] in
theorem range_restrict_eq_image_initial (z : ℕ) (η : Fin 10 → ValuedField) :
    Set.range (fun i : {i : Fin 10 // i.val < z} => η i.1) = η '' lowerIndexSet z := by
  ext x; simp [lowerIndexSet]

theorem int_derivation_map_rat_eq_zero (D : Derivation ℤ ValuedField ValuedField) (q : ℚ) : D (algebraMap ℚ ValuedField q) = 0 := by
  have hden : ((q.den : ℕ) : ValuedField) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℕ) : ValuedField) * algebraMap ℚ ValuedField q = ((q.num : ℤ) : ValuedField) := by
    rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hden]
  have h2 := congrArg D h1
  rw [Derivation.leibniz, D.map_natCast, smul_zero, add_zero, D.map_intCast, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

def intToRat (D : Derivation ℤ ValuedField ValuedField) : Derivation ℚ ValuedField ValuedField :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q x => by
        rw [Algebra.smul_def, D.leibniz, int_derivation_map_rat_eq_zero D q, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem to_rat_derivation_apply (D : Derivation ℤ ValuedField ValuedField) (x : ValuedField) : intToRat D x = D x := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_dual_derivation (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) (hG : IsGenericModel z δ ξ m η) (i : Fin 10)
    (hi : i.val < z) : ∃ d : Derivation ℚ ValuedField ValuedField, IsDualDerivationOn z η d i := by
  classical
  obtain ⟨-, hind, -, -, hfin, -, -⟩ := hG
  let ι := {i : Fin 10 // i.val < z}
  let x : ι → ValuedField := fun i => η i.1
  let generatedAlgebra := Algebra.adjoin ℚ (Set.range x)
  let generatedField := IntermediateField.adjoin ℚ (Set.range x)
  have hFiniteOverAdjoin : FiniteDimensional generatedField ValuedField := by
    show FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) ValuedField
    rw [range_restrict_eq_image_initial]; exact hfin
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] generatedAlgebra := hind.aevalEquiv
  let partialDerivation : Derivation ℚ generatedAlgebra generatedAlgebra :=
    Derivation.mk' (e.toLinearMap ∘ₗ (pderiv ⟨i, hi⟩ : Derivation ℚ _ _).toLinearMap ∘ₗ
        e.symm.toLinearMap) (fun a b => by
      show e (pderiv ⟨i, hi⟩ (e.symm (a * b))) =
        a • e (pderiv ⟨i, hi⟩ (e.symm b)) + b • e (pderiv ⟨i, hi⟩ (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])
  obtain ⟨D1, hD1, -⟩ := CyclicIsogenyBounds.G.unique_derivation_localization ℤ generatedAlgebra generatedField (nonZeroDivisors generatedAlgebra) (partialDerivation.restrictScalars ℤ)
  obtain ⟨extendedDerivation, hExtensionSpec, -⟩ := CyclicIsogenyBounds.G.unique_finite_field_derivation_ext ℤ generatedField ValuedField D1
  refine ⟨intToRat extendedDerivation, fun j hj => ?_⟩
  rw [to_rat_derivation_apply]
  have hEtaMap : η j = algebraMap generatedField ValuedField (algebraMap generatedAlgebra generatedField (e (X ⟨j, hj⟩))) := by
    show η j = ((e (X ⟨j, hj⟩) : generatedAlgebra) : ValuedField)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
  rw [hEtaMap, hExtensionSpec, hD1]
  have h2 : (partialDerivation.restrictScalars ℤ) (e (X ⟨j, hj⟩)) = e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) := by
    show e (pderiv ⟨i, hi⟩ (e.symm (e _))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  show ((e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) : generatedAlgebra) : ValuedField) = _
  rw [AlgebraicIndependent.aevalEquiv_apply_coe, pderiv_X, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have : (⟨j, hj⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
    simp [this, hji]

end

end CyclicIsogenyBounds.E.DualDerivationBounds

namespace CyclicIsogenyBounds.E

theorem exists_unique_dual_derivation : DualDerivationsExistUnique := by
  intro F _ _ ValuedField _ _ z δ ξ m η hG i hi
  obtain ⟨d, hd⟩ := DualDerivationBounds.exists_dual_derivation z δ ξ m η hG i hi
  exact ⟨d, hd, fun d' hd' => DualDerivationBounds.dual_derivation_unique z δ ξ m η hG i d' d hd' hd⟩

end CyclicIsogenyBounds.E

namespace CyclicIsogenyBounds.E.DualDerivationBounds

open MvPolynomial

noncomputable section

variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]

abbrev hqMem3 (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) p

theorem aeval_map_int_to_rat (η : Fin 10 → ValuedField) (p : MvPolynomial (Fin 10) ℤ) : aeval η (hqMem3 p) = aeval η p :=
  aeval_map_algebraMap ℚ η p

theorem total_degree_map_int_to_rat (p : MvPolynomial (Fin 10) ℤ) : (hqMem3 p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

theorem totalDegree_pderiv_le12 {R : Type} [CommSemiring R] (i : Fin 10) (f : MvPolynomial (Fin 10) R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : R)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((CyclicIsogenyBounds.G.Bounds20.sum_exponents_sub_le m (Finsupp.single i 1)).trans (le_totalDegree hm))

def weightAt (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (S : Finset (Fin 10)) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ S, pderiv j (m j)

theorem diagonal_prod_eq_sdiff_mul (m : Fin 10 → MvPolynomial (Fin 10) ℤ) {S T : Finset (Fin 10)} (h : S ⊆ T) :
    weightAt m T = weightAt m (T \ S) * weightAt m S := by
  classical
  unfold weightAt; rw [Finset.prod_sdiff h]

theorem diagonal_prod_degree_le (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : IsSplitGadget z δ m)
    (S : Finset (Fin 10)) (hS : S ⊆ upperIndices z) : (weightAt m S).totalDegree ≤ δ * S.card := by
  unfold weightAt
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hz : z ≤ j.val := by
    have := hS hj; simp only [upperIndices, Finset.mem_filter] at this; exact this.2
  exact (totalDegree_pderiv_le12 j (m j)).trans (hT j hz).2.1

theorem implicit_derivative_eq_neg_sum (d : Derivation ℚ ValuedField ValuedField) (η : Fin 10 → ValuedField) (j : Fin 10)
    (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ indicesLe j) (h0 : aeval η p = 0) :
    aeval η (pderiv j p) * d (η j) =
      -∑ k ∈ Finset.univ.filter (· < j), aeval η (pderiv k p) * d (η k) := by
  classical
  have h := chain_of_normal d (derivation_map_int_eq_zero d) η p
  rw [h0, d.map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)] at h
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < j), aeval η (pderiv k p) * d (η k) =
      aeval η (pderiv j p) * d (η j) := by
    refine Finset.sum_eq_single_of_mem j (by simp) fun k hk hkj => ?_
    have hjk : j < k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact lt_of_le_of_ne hk (Ne.symm hkj)
    have hkv : k ∉ p.vars := fun hkv => by
      have := hp hkv; simp only [indicesLe, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact absurd this (not_le.mpr hjk)
    rw [pderiv_eq_zero_of_notMem_vars hkv, map_zero, zero_mul]
  rw [h2] at h
  linear_combination -h

theorem exists_prefix_derivative_numerator (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField)
    (d : Derivation ℚ ValuedField ValuedField) (i : Fin 10) (hT : IsSplitGadget z δ m)
    (hm : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) (hd : IsDualDerivationOn z η d i) :
    ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((upperIndices z).filter (· ≤ j)).card ∧
      aeval η (weightAt m ((upperIndices z).filter (· ≤ j))) * d (η j) = aeval η G := by
  classical
  have key : ∀ n, ∀ j : Fin 10, j.val = n → ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((upperIndices z).filter (· ≤ j)).card ∧
      aeval η (weightAt m ((upperIndices z).filter (· ≤ j))) * d (η j) = aeval η G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hjn
    by_cases hzAux3 : j.val < z
    · have hS : (upperIndices z).filter (· ≤ j) = ∅ := by
        ext k
        simp only [upperIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro hk
        by_contra hkj
        push_neg at hkj
        have : k.val ≤ j.val := hkj
        omega
      refine ⟨C (if j = i then 1 else 0), by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
      rw [hS, weightAt, Finset.prod_empty, map_one, one_mul, hd j hzAux3, aeval_C]
      split_ifs <;> simp
    · push_neg at hzAux3
      set T := (upperIndices z).filter (· < j) with hTDef
      have hJNotMem : j ∉ T := by simp [T]
      have hFilterInsert : (upperIndices z).filter (· ≤ j) = insert j T := by
        ext k
        simp only [T, upperIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hMem, hLeJ⟩
          rcases lt_or_eq_of_le hLeJ with h | h
          · exact Or.inr ⟨hMem, h⟩
          · exact Or.inl h
        · rintro (h | ⟨hMem, hLeJ⟩)
          · subst h; exact ⟨hzAux3, le_refl _⟩
          · exact ⟨hMem, le_of_lt hLeJ⟩
      have hsub : ∀ k : Fin 10, k < j → (upperIndices z).filter (· ≤ k) ⊆ T := by
        intro k hkj x hx
        simp only [T, upperIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hkj⟩
      have hEarlierPolyExists : ∀ k : Fin 10, k < j → ∃ G : MvPolynomial (Fin 10) ℚ,
          G.totalDegree ≤ δ * ((upperIndices z).filter (· ≤ k)).card ∧
          aeval η (weightAt m ((upperIndices z).filter (· ≤ k))) * d (η k) = aeval η G :=
        fun k hk => ih k.val (by rw [← hjn]; exact hk) k rfl
      choose! hgLe2 hLinearBound3 hFactorEq9 using hEarlierPolyExists
      have hrel := implicit_derivative_eq_neg_sum d η j (m j) (hT j hzAux3).1.1.1 (hm j hzAux3)
      refine ⟨-∑ k ∈ Finset.univ.filter (· < j),
        hqMem3 (pderiv k (m j)) * hqMem3 (weightAt m (T \ (upperIndices z).filter (· ≤ k))) * hgLe2 k, ?_, ?_⟩
      · rw [totalDegree_neg, hFilterInsert, Finset.card_insert_of_notMem hJNotMem]
        refine totalDegree_finsetSum_le fun k hk => ?_
        have hkj : k < j := by simpa using hk
        have h1 := diagonal_prod_degree_le z δ m hT (T \ (upperIndices z).filter (· ≤ k))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
        have h2 : δ * (T \ (upperIndices z).filter (· ≤ k)).card + δ * ((upperIndices z).filter (· ≤ k)).card =
            δ * T.card := by
          rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card (hsub k hkj)]
        have h3 := (totalDegree_pderiv_le12 k (m j)).trans (hT j hzAux3).2.1
        refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [total_degree_map_int_to_rat, total_degree_map_int_to_rat]
        have h4 := hLinearBound3 k hkj
        nlinarith
      · rw [hFilterInsert, weightAt, Finset.prod_insert hJNotMem, ← weightAt, map_mul, mul_comm (aeval η (pderiv j (m j))),
          mul_assoc, hrel, map_neg, map_sum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [diagonal_prod_eq_sdiff_mul m (hsub k hkj), map_mul, map_mul, map_mul, aeval_map_int_to_rat, aeval_map_int_to_rat, ← hFactorEq9 k hkj]
        ring
  exact fun j => key j.val j rfl

end

end CyclicIsogenyBounds.E.DualDerivationBounds

namespace CyclicIsogenyBounds.E

open MvPolynomial

theorem coordinate_derivative_numerator_bound : DerivationDenominatorBound := by
  classical
  intro F _ _ ValuedField _ _ z δ ξ m η d i _ hT hG _ _ hd j
  obtain ⟨G, hGSpec, hGRelation⟩ := DualDerivationBounds.exists_prefix_derivative_numerator z δ m η d i hT hG.2.2.2.1 hd j
  have hsub : (upperIndices z).filter (· ≤ j) ⊆ upperIndices z := Finset.filter_subset _ _
  refine ⟨DualDerivationBounds.hqMem3 (DualDerivationBounds.weightAt m (upperIndices z \ (upperIndices z).filter (· ≤ j))) * G, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [DualDerivationBounds.total_degree_map_int_to_rat]
    have h1 := DualDerivationBounds.diagonal_prod_degree_le z δ m hT (upperIndices z \ (upperIndices z).filter (· ≤ j)) Finset.sdiff_subset
    have h2 : δ * (upperIndices z \ (upperIndices z).filter (· ≤ j)).card + δ * ((upperIndices z).filter (· ≤ j)).card =
        δ * (upperIndices (n := 10) z).card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
    have h3 : (upperIndices (n := 10) z).card ≤ 10 := by
      simpa using Finset.card_le_univ (upperIndices (n := 10) z)
    have h4 : δ * (upperIndices (n := 10) z).card ≤ 10 * δ := by nlinarith
    omega
  · show aeval η (DualDerivationBounds.weightAt m (upperIndices z)) * d (η j) = _
    rw [DualDerivationBounds.diagonal_prod_eq_sdiff_mul m hsub, map_mul, map_mul, DualDerivationBounds.aeval_map_int_to_rat, mul_assoc, hGRelation]

end CyclicIsogenyBounds.E

namespace CyclicIsogenyBounds.E.DualDerivationBounds

open MvPolynomial

noncomputable section

variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]

theorem qr_polynomial_degree_le_three : (CyclicIsogenyBounds.qCubeSubRSquare ℤ).totalDegree ≤ 3 := by
  unfold CyclicIsogenyBounds.qCubeSubRSquare CyclicIsogenyBounds.qVar CyclicIsogenyBounds.rVar
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; norm_num

def pairDiscriminantPoly (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  bind₁ (fun i => lam (Fin.castAdd 5 i)) (CyclicIsogenyBounds.qCubeSubRSquare ℤ) * bind₁ (fun i => lam (Fin.natAdd 5 i)) (CyclicIsogenyBounds.qCubeSubRSquare ℤ)

def Upper (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  jacobianProduct z m * pairDiscriminantPoly lam

theorem paired_substitution_degree_le_six (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : IsBoundedLinearCoordChange δ lam mu) :
    (pairDiscriminantPoly lam).totalDegree ≤ 6 := by
  have h1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hL.1 i).1.totalDegree_le
  refine (totalDegree_mul _ _).trans ?_
  have a := (CyclicIsogenyBounds.G.polynomial_substitution_bounds (Fin 5) (Fin 10) (CyclicIsogenyBounds.qCubeSubRSquare ℤ) (fun i => lam (Fin.castAdd 5 i))).2
    (fun i => h1 _)
  have b := (CyclicIsogenyBounds.G.polynomial_substitution_bounds (Fin 5) (Fin 10) (CyclicIsogenyBounds.qCubeSubRSquare ℤ) (fun i => lam (Fin.natAdd 5 i))).2
    (fun i => h1 _)
  have c := qr_polynomial_degree_le_three
  omega

theorem full_diagonal_prod_degree_le (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : IsSplitGadget z δ m) :
    (jacobianProduct z m).totalDegree ≤ 10 * δ := by
  have h := diagonal_prod_degree_le z δ m hT (upperIndices z) (subset_refl _)
  have h3 : (upperIndices (n := 10) z).card ≤ 10 := by simpa using Finset.card_le_univ (upperIndices (n := 10) z)
  have h4 : δ * (upperIndices (n := 10) z).card ≤ 10 * δ := by nlinarith
  exact h.trans h4

theorem upper_unit_polynomial_degree_le (z δ : ℕ) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : IsBoundedLinearCoordChange δ lam mu)
    (hT : IsSplitGadget z δ m) : (Upper z lam m).totalDegree ≤ 10 * δ + 6 :=
  (totalDegree_mul _ _).trans (add_le_add (full_diagonal_prod_degree_le z δ m hT) (paired_substitution_degree_le_six δ lam mu hL))

theorem upper_unit_eq_aeval (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) :
    jacobianDiscrProduct z lam m η = aeval η (Upper z lam m) := by
  unfold jacobianDiscrProduct Upper pairDiscriminantPoly
  rw [map_mul, map_mul, aeval_bind₁, aeval_bind₁, mul_assoc]
  rfl

theorem exists_derivation_numerator (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) (d : Derivation ℚ ValuedField ValuedField) (i : Fin 10)
    (hδ : 1 ≤ δ) (hT : IsSplitGadget z δ m) (hG : IsGenericModel z δ ξ m η) (hΔ : aeval η (jacobianProduct z m) ≠ 0)
    (hi : i.val < z) (hd : IsDualDerivationOn z η d i) (X : MvPolynomial (Fin 10) ℚ) :
    ∃ A : MvPolynomial (Fin 10) ℚ, A.totalDegree ≤ X.totalDegree + 10 * δ ∧
      aeval η (jacobianProduct z m) * d (aeval η X) = aeval η A := by
  choose derivCoeff hCoeffDegree3 hCoeffMap3 using CyclicIsogenyBounds.E.coordinate_derivative_numerator_bound F ValuedField z δ ξ m η d i hδ hT hG hΔ hi hd
  refine ⟨∑ j, pderiv j X * derivCoeff j, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul _ _).trans (add_le_add (totalDegree_pderiv_le12 j X) (hCoeffDegree3 j))
  · rw [chain_of_normal d (fun r => d.map_algebraMap r) η X, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hCoeffMap3 j]; ring

end

end CyclicIsogenyBounds.E.DualDerivationBounds

namespace CyclicIsogenyBounds.E

open MvPolynomial

theorem dual_derivation_filtration_shift : FiltrationClosedUnderDerivations := by
  intro F _ _ ValuedField _ _ z δ ξ lam mu m η hδ hL hT hG hu
  have hu' : aeval η (DualDerivationBounds.Upper z lam m) ≠ 0 := by rwa [← DualDerivationBounds.upper_unit_eq_aeval]
  have hΔ : aeval η (jacobianProduct z m) ≠ 0 := by
    intro h; apply hu'; rw [DualDerivationBounds.Upper, map_mul, h, zero_mul]
  have hDualBounds := DualDerivationBounds.upper_unit_polynomial_degree_le z δ lam mu m hL hT
  refine ⟨fun k => ⟨⟨0, by simp, by simp⟩, fun φ ψ hφ hψ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨hOneLe11, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    exact ⟨⟨hOneLe11 + G2, (totalDegree_add _ _).trans (max_le h1 h2), by rw [map_add, add_div]⟩,
      ⟨-hOneLe11, by rw [totalDegree_neg]; exact h1, by rw [map_neg, neg_div]⟩⟩
  · intro k k' φ ψ hφ hψ
    obtain ⟨hOneLe11, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    refine ⟨hOneLe11 * G2, (totalDegree_mul _ _).trans ?_, by rw [map_mul, pow_add, div_mul_div_comm]⟩
    rw [Nat.mul_add]; exact add_le_add h1 h2
  · intro k k' hkk' φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkk'
    refine ⟨G * DualDerivationBounds.hqMem3 (DualDerivationBounds.Upper z lam m) ^ c, (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := totalDegree_pow (DualDerivationBounds.hqMem3 (DualDerivationBounds.Upper z lam m)) c
      rw [DualDerivationBounds.total_degree_map_int_to_rat] at this
      have h2 : c * (DualDerivationBounds.Upper z lam m).totalDegree ≤ c * (30 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [map_mul, map_pow, DualDerivationBounds.aeval_map_int_to_rat, ← DualDerivationBounds.upper_unit_eq_aeval, pow_add]
      field_simp
  · intro d i hi hd k φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨Siegel2, hAuxPolyBound, hAuxPolySpec⟩ := DualDerivationBounds.exists_derivation_numerator z δ ξ m η d i hδ hT hG hΔ hi hd G
    obtain ⟨auxPoly, hPolyBound8, hPolyWitness2⟩ := DualDerivationBounds.exists_derivation_numerator z δ ξ m η d i hδ hT hG hΔ hi hd
      (DualDerivationBounds.hqMem3 (DualDerivationBounds.Upper z lam m))
    rw [DualDerivationBounds.total_degree_map_int_to_rat] at hPolyBound8
    rw [DualDerivationBounds.aeval_map_int_to_rat, ← DualDerivationBounds.upper_unit_eq_aeval] at hPolyWitness2
    have hLamMuSpec := DualDerivationBounds.paired_substitution_degree_le_six δ lam mu hL
    refine ⟨DualDerivationBounds.hqMem3 (DualDerivationBounds.Upper z lam m) * DualDerivationBounds.hqMem3 (DualDerivationBounds.pairDiscriminantPoly lam) * Siegel2 -
      C (k : ℚ) * G * DualDerivationBounds.hqMem3 (DualDerivationBounds.pairDiscriminantPoly lam) * auxPoly, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [DualDerivationBounds.total_degree_map_int_to_rat, DualDerivationBounds.total_degree_map_int_to_rat]
        nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        rw [DualDerivationBounds.total_degree_map_int_to_rat, totalDegree_C]
        nlinarith
    · have hUV : jacobianDiscrProduct z lam m η = aeval η (jacobianProduct z m) * aeval η (DualDerivationBounds.pairDiscriminantPoly lam) := by
        rw [DualDerivationBounds.upper_unit_eq_aeval, DualDerivationBounds.Upper, map_mul]
      set u := jacobianDiscrProduct z lam m η with huDef
      set a := aeval η G
      set Δ' := aeval η (jacobianProduct z m)
      set v := aeval η (DualDerivationBounds.pairDiscriminantPoly lam)
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, DualDerivationBounds.aeval_map_int_to_rat,
        DualDerivationBounds.aeval_map_int_to_rat, ← DualDerivationBounds.upper_unit_eq_aeval, aeval_C, ← hAuxPolySpec, ← hPolyWitness2, Derivation.leibniz_div,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have hVNeZero : v ≠ 0 := by intro h; apply hu; rw [hUV, h, mul_zero]
      have hDeltaNeZero : Δ' ≠ 0 := hΔ
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, inv_one, one_pow, one_mul,
          zero_add, mul_zero]
        rw [← huDef, hUV]
        simp only [map_zero, zero_mul, sub_zero]
        field_simp
        ring
      · rw [Nat.add_sub_cancel]
        rw [← huDef, hUV]
        simp only [algebraMap_eq, map_natCast]
        field_simp
        ring

end CyclicIsogenyBounds.E

namespace CyclicIsogenyBounds.E.DualDerivationBounds

open MvPolynomial

noncomputable section

variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]

theorem adapted_valuation_base_estimate (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField)
    (hP : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := predecessorField z η) (η w) nu π) (c : ℚ) (hc : c ≠ 0) :
    nu (algebraMap ℚ ValuedField c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ (predecessorField z η) ValuedField]
  exact hP.1 _ ((map_ne_zero_iff _ (algebraMap ℚ (predecessorField z η)).injective).mpr hc)

theorem adapted_valuation_coordinate_estimate (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (nu : AddValuation ValuedField (WithTop ℤ))
    (π : ValuedField) (hP : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := predecessorField z η) (η w) nu π) (c : ℚ) :
    0 ≤ nu (algebraMap ℚ ValuedField c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [adapted_valuation_base_estimate z η w nu π hP c hc]

theorem adapted_valuation_last_coordinate (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (hw : w.val + 1 = z)
    (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField) (hP : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := predecessorField z η) (η w) nu π) :
    ∀ x ∈ baseSubalgebra z η, 0 ≤ nu x := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℚ (η '' lowerIndexSet z) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j.val < z := hj
    by_cases hSuccEq3 : j.val + 1 = z
    · have : j = w := Fin.ext (by omega)
      subst this; exact hP.2.1
    · have hk : η j ∈ predecessorField z η :=
        IntermediateField.subset_adjoin ℚ _ ⟨j, show j.val + 1 < z by omega, rfl⟩
      exact CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_algebra_map_nonneg (κ := predecessorField z η) nu hP.1 ⟨η j, hk⟩
  | algebraMap r => exact adapted_valuation_coordinate_estimate z η w nu π hP r
  | add x y _ _ hx hy => exact AddValuation.map_le_add nu hx hy
  | mul x y _ _ hx hy => rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem adapted_valuation_generator_bound (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) (hG : IsGenericModel z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField)
    (hP : CyclicIsogenyBounds.G.IsAdaptedValuation (κ := predecessorField z η) (η w) nu π) (G : MvPolynomial (Fin 10) ℚ) :
    0 ≤ nu (aeval η G) := by
  have hη : ∀ i, 0 ≤ nu (η i) := fun i =>
    CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_nonneg_of_integral nu (baseSubalgebra z η) (adapted_valuation_last_coordinate z η w hw nu π hP) (hG.2.2.1 i)
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact adapted_valuation_coordinate_estimate z η w nu π hP a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X, AddValuation.map_mul]; exact add_nonneg hp (hη n)

theorem clear_denominators_degree_le (G : MvPolynomial (Fin 10) ℚ) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ IntGL : MvPolynomial (Fin 10) ℤ, hqMem3 IntGL = C (b : ℚ) * G ∧
      IntGL.totalDegree ≤ G.totalDegree := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) G.coeffs
  have hbNeZero3 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hmem : C ((b : ℤ) : ℚ) * G ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    have hn' : G.coeff n ∈ G.coeffs := by
      refine mem_coeffs_iff.mpr ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      rw [coeff_C_mul] at hn
      exact right_ne_zero_of_mul hn
    obtain ⟨r, hr⟩ := hb _ hn'
    refine ⟨r, ?_⟩
    rw [hr, Algebra.smul_def]
    rfl
  obtain ⟨IntGL, hMapEq52⟩ := hmem
  refine ⟨b, hbNeZero3, IntGL, hMapEq52, ?_⟩
  rw [← total_degree_map_int_to_rat]
  show (map (algebraMap ℤ ℚ) IntGL).totalDegree ≤ _
  rw [hMapEq52]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

end

end CyclicIsogenyBounds.E.DualDerivationBounds

namespace CyclicIsogenyBounds.E

open MvPolynomial

theorem filtered_valuation_bound_of_aux (h5 : ValuationUpperBound) : FiltrationValuationBound := by
  intro F _ _ ValuedField _ _ z δ ξ lam mu m η w hw hδ hL hT hG hu nu π hP φ hφ hPhiCond
  obtain ⟨G, hGMem, rfl⟩ := hφ
  have hδ1 : 1 ≤ δ := by omega
  have hu' : aeval η (DualDerivationBounds.Upper z lam m) ≠ 0 := by rwa [← DualDerivationBounds.upper_unit_eq_aeval]
  have ha0 : aeval η G ≠ 0 := by intro h; apply hPhiCond; rw [h, zero_div]
  obtain ⟨b, hbNeZero3, IntGL, hMapEq52, hScaledPolySpec⟩ := DualDerivationBounds.clear_denominators_degree_le G
  have hScaledEval : aeval η IntGL = (b : ValuedField) * aeval η G := by
    rw [← DualDerivationBounds.aeval_map_int_to_rat, hMapEq52, map_mul, aeval_C]; simp
  have hScaledEvalNeZero : aeval η IntGL ≠ 0 := by
    rw [hScaledEval]; exact mul_ne_zero (Int.cast_ne_zero.mpr hbNeZero3) ha0
  have hnb : nu (b : ValuedField) = 0 := by
    have := DualDerivationBounds.adapted_valuation_base_estimate z η w nu π hP (b : ℚ) (Int.cast_ne_zero.mpr hbNeZero3)
    simpa using this
  have hA := h5 F ValuedField z δ (30 * δ * 20) ξ m η IntGL w hw hδ (by omega) hT hG (hScaledPolySpec.trans hGMem) hScaledEvalNeZero nu π hP
  rw [hScaledEval, AddValuation.map_mul, hnb, zero_add] at hA
  obtain ⟨a, ha⟩ := CyclicIsogenyBounds.G.DiscreteValuationEstimates.exists_int_eq nu ha0
  have hANonneg : 0 ≤ a := by
    have := DualDerivationBounds.adapted_valuation_generator_bound z δ ξ m η hG w hw nu π hP G
    rw [ha] at this; exact_mod_cast this
  have hAUpper : a ≤ ((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ) := by rw [ha] at hA; exact_mod_cast hA
  have hB := h5 F ValuedField z δ (10 * δ + 6) ξ m η (DualDerivationBounds.Upper z lam m) w hw hδ (by omega) hT hG
    (DualDerivationBounds.upper_unit_polynomial_degree_le z δ lam mu m hL hT) hu' nu π hP
  rw [← DualDerivationBounds.upper_unit_eq_aeval] at hB
  obtain ⟨c, hc⟩ := CyclicIsogenyBounds.G.DiscreteValuationEstimates.exists_int_eq nu hu
  have hc1 : 0 ≤ c := by
    have := DualDerivationBounds.adapted_valuation_generator_bound z δ ξ m η hG w hw nu π hP (DualDerivationBounds.hqMem3 (DualDerivationBounds.Upper z lam m))
    rw [DualDerivationBounds.aeval_map_int_to_rat, ← DualDerivationBounds.upper_unit_eq_aeval, hc] at this; exact_mod_cast this
  have hCUpper : c ≤ ((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ) := by rw [hc] at hB; exact_mod_cast hB
  have hNuPowTwenty : nu (jacobianDiscrProduct z lam m η ^ 20) = ((20 * c : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_num
  rw [CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_div3 nu ha hNuPowTwenty (pow_ne_zero _ hu)]
  have hSixHundredLeSq : 600 ≤ δ ^ 2 := by nlinarith
  have n1 : δ ^ 24 * (30 * δ * 20) ≤ δ ^ 27 := by
    have : 30 * δ * 20 ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc δ ^ 24 * (30 * δ * 20) ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have hScaledBoundLePow : 20 * (δ ^ 24 * (10 * δ + 6)) ≤ δ ^ 27 := by
    have : 20 * (10 * δ + 6) ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc 20 * (δ ^ 24 * (10 * δ + 6)) = δ ^ 24 * (20 * (10 * δ + 6)) := by ring
      _ ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have hABoundLeThreshold : (((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ)) ≤ ((valuationBound δ : ℕ) : ℤ) := by
    unfold valuationBound; exact_mod_cast n1
  have hScaledCBoundLeThreshold : 20 * (((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ)) ≤ ((valuationBound δ : ℕ) : ℤ) := by
    unfold valuationBound; exact_mod_cast hScaledBoundLePow
  constructor
  · exact_mod_cast (show -((valuationBound δ : ℕ) : ℤ) ≤ a - 20 * c by omega)
  · exact_mod_cast (show a - 20 * c ≤ ((valuationBound δ : ℕ) : ℤ) by omega)

end CyclicIsogenyBounds.E

namespace CyclicIsogenyBounds.E.DualDerivationBounds

open MvPolynomial

noncomputable section

variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]

def iteratedPderiv2 (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun k q => pderiv k q) p

theorem iterated_pderiv_cons (k : Fin 10) (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) :
    iteratedPderiv2 (k :: L) p = pderiv k (iteratedPderiv2 L p) := rfl

theorem iterated_pderiv_sum2 (L : List (Fin 10)) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) :
    iteratedPderiv2 L (∑ x ∈ s, f x) = ∑ x ∈ s, iteratedPderiv2 L (f x) := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [iterated_pderiv_cons, ih, map_sum]; rfl

theorem iterated_pderiv_vars_subset (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : (iteratedPderiv2 L p).vars ⊆ p.vars := by
  induction L with
  | nil => exact subset_refl _
  | cons k L ih => exact (vars_pderiv_subset2 k _).trans ih

def derivativeMultiIndex (L : List (Fin 10)) : Fin 10 →₀ ℕ := L.foldr (fun k s => Finsupp.single k 1 + s) 0

theorem derivative_multi_index_apply (L : List (Fin 10)) (k : Fin 10) : derivativeMultiIndex L k = L.count k := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    show (Finsupp.single j 1 + derivativeMultiIndex L : Fin 10 →₀ ℕ) k = _
    rw [Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = k <;> simp [h, add_comm]

def LaurentPoly (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) : ℤ :=
  ∏ k : Fin 10, (((β k).descFactorial (L.count k) : ℕ) : ℤ)

theorem falling_factorial_prod_cons (k : Fin 10) (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) :
    LaurentPoly (k :: L) β = LaurentPoly L β * (((β k - L.count k : ℕ) : ℤ)) := by
  classical
  have h : ∀ j, (((β j).descFactorial ((k :: L).count j) : ℕ) : ℤ) =
      (((β j).descFactorial (L.count j) : ℕ) : ℤ) *
        (if j = k then (((β k - L.count k : ℕ) : ℤ)) else 1) := by
    intro j
    rw [List.count_cons]
    by_cases hj : j = k
    · subst hj; simp [Nat.descFactorial_succ, mul_comm]
    · have : (k == j) = false := by simpa using Ne.symm hj
      simp [this, hj]
  unfold LaurentPoly
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem iterated_pderiv_monomial2 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) (c : ℤ) :
    iteratedPderiv2 L (monomial β c) = monomial (β - derivativeMultiIndex L) (c * LaurentPoly L β) := by
  induction L with
  | nil =>
    show monomial β c = monomial (β - 0) (c * ∏ k : Fin 10, (((β k).descFactorial 0 : ℕ) : ℤ))
    simp
  | cons k L ih =>
    rw [iterated_pderiv_cons, ih, pderiv_monomial, falling_factorial_prod_cons]
    have he : β - derivativeMultiIndex L - Finsupp.single k 1 = β - derivativeMultiIndex (k :: L) := by
      ext j
      show β j - derivativeMultiIndex L j - (Finsupp.single k 1 : Fin 10 →₀ ℕ) j = β j - derivativeMultiIndex (k :: L) j
      rw [derivative_multi_index_apply, derivative_multi_index_apply, List.count_cons, Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp; omega
      · have : (k == j) = false := by simpa using h
        simp [h, this]
    rw [he, Finsupp.tsub_apply, derivative_multi_index_apply]
    congr 1
    ring

def iteratedDerivation (d : Fin 10 → Derivation ℚ ValuedField ValuedField) (L : List (Fin 10)) (x : ValuedField) : ValuedField :=
  L.foldr (fun k y => d k y) x

theorem iterated_derivation_zero2 (d : Fin 10 → Derivation ℚ ValuedField ValuedField) (L : List (Fin 10)) : iteratedDerivation d L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => show d k (iteratedDerivation d L 0) = 0; rw [ih, map_zero]

theorem iterated_dual_apply_sum_mul_pow (z : ℕ) (η : Fin 10 → ValuedField) (d : Fin 10 → Derivation ℚ ValuedField ValuedField)
    (hDigitSpec3 : ∀ i : Fin 10, i.val < z → IsDualDerivationOn z η (d i) i) (lv : ValuedField)
    (hKer : ∀ i : Fin 10, i.val < z → d i lv = 0) (L : List (Fin 10)) (hL : ∀ k ∈ L, k.val < z)
    {n : ℕ} (p : Fin n → MvPolynomial (Fin 10) ℤ) (hp : ∀ i, (p i).vars ⊆ lowerIndexFinset z) :
    iteratedDerivation d L (∑ i, aeval η (p i) * lv ^ i.val) = ∑ i, aeval η (iteratedPderiv2 L (p i)) * lv ^ i.val := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have hk : k.val < z := hL k (by simp)
    show d k (iteratedDerivation d L _) = _
    rw [ih (fun j hj => hL j (by simp [hj])), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, hKer k hk]
    simp only [smul_zero, mul_zero, zero_mul, zero_add, smul_eq_mul]
    rw [derivation_aeval_eq_pderiv3 z η (d k) k hk (hDigitSpec3 k hk) _ ((iterated_pderiv_vars_subset L _).trans (hp i)), iterated_pderiv_cons, mul_comm]

end

end CyclicIsogenyBounds.E.DualDerivationBounds

namespace CyclicIsogenyBounds.E.DualDerivationBounds

theorem degree_constants_le (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    eliminationOrder δ + 1 + eliminationUnknownCount z δ 1 * (2 * (δ ^ 2 * eliminationOrder δ) + eliminationUnknownCount z δ 1) + eliminationOrder δ ≤ δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have hDoublePowLeSucc : ∀ a b : ℕ, b = a + 1 → δ ^ a + δ ^ a ≤ δ ^ b := fun a b hb => by
    rw [hb, pow_succ]
    have := Nat.mul_le_mul_left (δ ^ a) (show 2 ≤ δ by omega)
    omega
  have hK : eliminationOrder δ ≤ δ ^ 14 := by
    unfold eliminationOrder rho2
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have hPowAddOneLe : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have := hDoublePowLeSucc 14 15 rfl
    have : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : eliminationOrder δ + 1 ≤ δ ^ 15 := by omega
  have hTenLePow : 10 ≤ δ ^ 15 := le_trans (by omega : 10 ≤ δ) (by simpa using hp 1 15 (by norm_num))
  have hN : eliminationUnknownCount z δ 1 ≤ δ ^ 166 := by
    unfold eliminationUnknownCount
    have a1 : (eliminationOrder δ * 1 + 1) ^ z ≤ δ ^ 150 :=
      calc (eliminationOrder δ * 1 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left (by omega) z
        _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = δ ^ 150 := by ring
    have a2 : (eliminationOrder δ * 1 + 1) ^ z * (eliminationOrder δ + 1) ≤ δ ^ 165 :=
      calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul a1 hK1
        _ = δ ^ 165 := by ring
    have a3 : 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 165 :=
      calc 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 15 * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul hTenLePow (Nat.pow_le_pow_left (by omega) 10)
        _ = δ ^ 165 := by ring
    have := hDoublePowLeSucc 165 166 rfl
    omega
  have hM : 2 * (δ ^ 2 * eliminationOrder δ) + eliminationUnknownCount z δ 1 ≤ δ ^ 167 := by
    have hSqMulOrderLe : δ ^ 2 * eliminationOrder δ ≤ δ ^ 16 :=
      calc δ ^ 2 * eliminationOrder δ ≤ δ ^ 2 * δ ^ 14 := Nat.mul_le_mul_left _ hK
        _ = δ ^ 16 := by ring
    have hDoublePowSixteen := hDoublePowLeSucc 16 17 rfl
    have hPowSeventeenLe := hp 17 166 (by norm_num)
    have hDoublePowLarge := hDoublePowLeSucc 166 167 rfl
    omega
  have hE : eliminationUnknownCount z δ 1 * (2 * (δ ^ 2 * eliminationOrder δ) + eliminationUnknownCount z δ 1) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hN hM
      _ = δ ^ 333 := by ring
  have c1 := hp 15 333 (by norm_num)
  have c2 := hp 14 333 (by norm_num)
  have hDoublePowLower := hDoublePowLeSucc 333 334 rfl
  have hDoublePowUpper := hDoublePowLeSucc 334 335 rfl
  have hPowLeFinal := hp 335 20000 (by norm_num)
  omega

end CyclicIsogenyBounds.E.DualDerivationBounds

namespace CyclicIsogenyBounds.E.DualDerivationBounds

open MvPolynomial

theorem exists_bounded_annihilator_of_kernel (h5 : IntegralEliminationExists) (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F) (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (ValuedField : Type) [Field ValuedField]
    [CharZero ValuedField] (η : Fin 10 → ValuedField) (d : Fin 10 → Derivation ℚ ValuedField ValuedField)
    (hδ : 1024 ≤ δ) (hS : IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m) (hG : IsGenericModel z δ ξ m η)
    (hDigitSpec3 : ∀ i : Fin 10, i.val < z → IsDualDerivationOn z η (d i) i)
    (hKer : ∀ i : Fin 10, i.val < z → d i (firstHalfEval lam η 0) = 0) :
    ∃ BoundedGeneratingFamily : Polynomial ℤ, BoundedGeneratingFamily ≠ 0 ∧ Polynomial.aeval (y 0) BoundedGeneratingFamily = 0 ∧ BoundedGeneratingFamily.natDegree ≤ eliminationOrder δ ∧
      ∀ n, (BoundedGeneratingFamily.coeff n).natAbs ≤ eliminationHeightBound2 z δ 1 (δ ^ 2) := by
  classical
  obtain ⟨hz, hL, hx, hT, -⟩ := hS
  have hδ2 : 1 ≤ δ ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, ⟨i0, hCoeffNeZero⟩, hb, A, -, hrel⟩ := h5 z δ 1 (δ ^ 2) m 1 (lam 0) hz hδ le_rfl hδ2 hT
    (by rw [totalDegree_one]; exact Nat.zero_le _) (hL.1 0).1.totalDegree_le
    (CyclicIsogenyBounds.G.Bounds20.coeff_norm_one_le2.trans Nat.one_le_two_pow) (hL.1 0).2
  set lv := aeval η (lam 0) with hlv
  have hDerivLvZero : ∀ i : Fin 10, i.val < z → d i lv = 0 := fun i hi => hKer i hi
  have hsum : ∑ i : Fin (eliminationOrder δ + 1), aeval η (b i) * lv ^ i.val = 0 := by
    have h := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, map_one, one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hzAux3 : z ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hG.2.2.2.1 j hzAux3, mul_zero]
  set U := Finset.univ.biUnion (fun i => (b i).support) with hU
  have hNonzero : (b i0).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨supportWitness, hSupportWitness⟩ := hNonzero
  obtain ⟨α, hAlphaMem6, hMaxDegree⟩ := Finset.exists_max_image U (fun β => Finsupp.degree β)
    ⟨supportWitness, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, hSupportWitness⟩⟩
  obtain ⟨coeffIndex, -, hAlphaMem3⟩ := Finset.mem_biUnion.mp hAlphaMem6
  have hmax : ∀ i, ∀ β ∈ (b i).support, α ≤ β → β = α := by
    intro i β hβ hle
    have h1 := hMaxDegree β (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩)
    have h2 : Finsupp.degree β = Finsupp.degree α + Finsupp.degree (β - α) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : β - α = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact le_antisymm (tsub_eq_zero_iff_le.mp h3) hle
  have hAlphaSupportLt : ∀ k, α k ≠ 0 → k.val < z := by
    intro k hk
    have hkv : k ∈ (b coeffIndex).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨α, hAlphaMem3, Finsupp.mem_support_iff.mpr hk⟩
    have := (hb coeffIndex).1 hkv
    simpa [lowerIndexFinset] using this
  set L := (Finsupp.toMultiset α).toList with hSlopeDef2
  have hCountEqAlpha : ∀ k, L.count k = α k := by
    intro k; rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hListIndexLt : ∀ k ∈ L, k.val < z := by
    intro k hk; apply hAlphaSupportLt; rw [← hCountEqAlpha]; exact (List.count_pos_iff.mpr hk).ne'
  have hListDerivRelation := iterated_dual_apply_sum_mul_pow z η d hDigitSpec3 lv hDerivLvZero L hListIndexLt b (fun i => (hb i).1)
  rw [hsum, iterated_derivation_zero2] at hListDerivRelation
  have hpd : ∀ i, iteratedPderiv2 L (b i) = C ((b i).coeff α * LaurentPoly L α) := by
    intro i
    conv_lhs => rw [as_sum (b i)]
    rw [iterated_pderiv_sum2, Finset.sum_eq_single α]
    · rw [iterated_pderiv_monomial2, show α - derivativeMultiIndex L = 0 by ext k; simp [derivative_multi_index_apply, hCountEqAlpha]]
      rfl
    · intro β hβ hNonzero
      have hW : LaurentPoly L β = 0 := by
        by_contra hcon
        apply hNonzero (hmax i β hβ ?_)
        intro k
        by_contra hk
        push_neg at hk
        apply hcon
        unfold LaurentPoly
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [hCountEqAlpha]; exact hk)]; rfl
      rw [iterated_pderiv_monomial2, hW, mul_zero, monomial_zero]
    · intro hα
      rw [iterated_pderiv_monomial2, notMem_support_iff.mp hα, zero_mul, monomial_zero]
  have hFactorNeZero : LaurentPoly L α ≠ 0 := by
    unfold LaurentPoly
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [hCountEqAlpha k, Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have hCoeffSumZero : ∑ i : Fin (eliminationOrder δ + 1), (((b i).coeff α : ℤ) : ValuedField) * lv ^ i.val = 0 := by
    simp only [hpd, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_mul, map_mul, map_intCast] at hListDerivRelation
    have h' : ∑ i : Fin (eliminationOrder δ + 1), (((b i).coeff α : ℤ) : ValuedField) * ((LaurentPoly L α : ℤ) : ValuedField) * lv ^ i.val =
        ((LaurentPoly L α : ℤ) : ValuedField) * ∑ i : Fin (eliminationOrder δ + 1), (((b i).coeff α : ℤ) : ValuedField) * lv ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hListDerivRelation] at h'
    exact ((mul_eq_zero.mp h'.symm).resolve_left (Int.cast_ne_zero.mpr hFactorNeZero))
  have hAevalSumZero : aeval η (∑ i : Fin (eliminationOrder δ + 1), C (((b i).coeff α : ℤ) : ℚ) * hqMem3 (lam 0) ^ i.val) = 0 := by
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_map_int_to_rat, eq_ratCast, Rat.cast_intCast]
    exact hCoeffSumZero
  have hParamSpec5 := hG.2.2.2.2.2.2 _ hAevalSumZero
  have hy0 : aeval ξ (lam 0) = y 0 := by
    rw [hx 0]; exact Fin.append_left y q (0 : Fin 5)
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_map_int_to_rat, hy0, eq_ratCast, Rat.cast_intCast] at hParamSpec5
  refine ⟨∑ i : Fin (eliminationOrder δ + 1), Polynomial.C ((b i).coeff α) * Polynomial.X ^ i.val, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun P : Polynomial ℤ => P.coeff coeffIndex.val) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single coeffIndex (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
    exact (mem_support_iff.mp hAlphaMem3) h
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
      map_intCast]
    exact hParamSpec5
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  · intro n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < eliminationOrder δ + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      have := (hb ⟨n, hn⟩).2.2 α
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h' => hn (by rw [h']; exact j.2)))]
      simp

end CyclicIsogenyBounds.E.DualDerivationBounds

namespace CyclicIsogenyBounds.E

theorem elimination_bound_of_dual_kernel (h5 : IntegralEliminationExists) : HeightBoundFromDerivations := by
  intro F _ _ y q z δ ξ lam mu m ValuedField _ _ η d hδ hS hG hDigitSpec3 hKer
  have hz : z ≤ 10 := hS.1
  obtain ⟨BoundedGeneratingFamily, hPolyNeZero, hPz, hDegreeBound, hcb⟩ :=
    DualDerivationBounds.exists_bounded_annihilator_of_kernel h5 F y q z δ ξ lam mu m ValuedField η d hδ hS hG hDigitSpec3 hKer
  have hh := CyclicIsogenyBounds.G.polynomial_root_height_bound F BoundedGeneratingFamily (y 0) hPolyNeZero hPz
  set K := eliminationOrder δ with hK
  set E := eliminationUnknownCount z δ 1 * (2 * (δ ^ 2 * K) + eliminationUnknownCount z δ 1) with hE
  have hScalePowEq : eliminationHeightBound2 z δ 1 (δ ^ 2) = 2 ^ E := by unfold eliminationHeightBound2; rfl
  have hnorm : CyclicIsogenyBounds.G.polynomialCoeffNorm2 BoundedGeneratingFamily ≤ 2 ^ (K + 1 + E) := by
    unfold CyclicIsogenyBounds.G.polynomialCoeffNorm2
    calc ∑ i ∈ BoundedGeneratingFamily.support, (BoundedGeneratingFamily.coeff i).natAbs ≤ ∑ i ∈ BoundedGeneratingFamily.support, eliminationHeightBound2 z δ 1 (δ ^ 2) :=
          Finset.sum_le_sum fun n _ => hcb n
      _ = BoundedGeneratingFamily.support.card * eliminationHeightBound2 z δ 1 (δ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (K + 1) * eliminationHeightBound2 z δ 1 (δ ^ 2) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (Polynomial.supp_subset_range_natDegree_succ.trans
            (Finset.range_mono (by omega)))).trans (Finset.card_range _).le)
      _ ≤ 2 ^ (K + 1) * 2 ^ E := by rw [hScalePowEq]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (K + 1 + E) := by rw [← pow_add]
  have hLogSizeLe : Real.log (CyclicIsogenyBounds.G.polynomialCoeffNorm2 BoundedGeneratingFamily) ≤ ((K + 1 + E : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ CyclicIsogenyBounds.G.polynomialCoeffNorm2 BoundedGeneratingFamily := CyclicIsogenyBounds.G.HeightEstimates12.one_le_polynomialCoeffNorm BoundedGeneratingFamily hPolyNeZero
    have h2 : (CyclicIsogenyBounds.G.polynomialCoeffNorm2 BoundedGeneratingFamily : ℝ) ≤ (2 : ℝ) ^ (K + 1 + E) := by exact_mod_cast hnorm
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ((K + 1 + E : ℕ) : ℝ) := Nat.cast_nonneg _
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ (K + 1 + E)) := Real.log_le_log (by linarith) h2
      _ = ((K + 1 + E : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 + E : ℕ) : ℝ) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hLogDegreeLe : Real.log (BoundedGeneratingFamily.natDegree : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hDegreeBound)
  have hfin : K + 1 + E + K ≤ degreeBound22 δ := by
    unfold degreeBound22; exact DualDerivationBounds.degree_constants_le z δ hz hδ
  calc affineHeight2 (y 0) ≤ _ := hh
    _ ≤ ((K + 1 + E : ℕ) : ℝ) + (K : ℝ) := add_le_add hLogSizeLe hLogDegreeLe
    _ ≤ (degreeBound22 δ : ℝ) := by exact_mod_cast hfin

end CyclicIsogenyBounds.E
