/- Reading edition
Uses truncated inverse power expansions and weighted polynomial evaluation to identify
substituted Witt relation coefficients and their counterparts after dehomogenization.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem map_aeval_int {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem signed_choose_succ_identity (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem sum_mul_one_add_of_pow_eq_zero {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_pow_eq_zero_of_coeff_zero_eq_zero {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem unitShiftedVariables_inl (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    unitShiftedVariables (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) := rfl

theorem unitShiftedVariables_pivot (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    unitShiftedVariables (ι := ι) (φ := φ) (s := s) p K n pairGradingTwist = 1 + pivotTailWitt p K n := rfl

theorem unitShiftedVariables_slot (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    unitShiftedVariables (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aeval_scaled_eq_inverse_mul_hom {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : ExtendedIndex2 ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt pairGradingTwist ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (weightedDegree2 w U) * aeval pt (hom (s := s) w (weightedDegree2 w U) U) := by
  classical
  have h1 : pt pairGradingTwist * b 1 = 1 := by rw [mul_comm, ← pow_one (pt pairGradingTwist), hb]
  have hu : IsUnit (pt pairGradingTwist) := ⟨⟨pt pairGradingTwist, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ weightedDegree2 w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt pairGradingTwist ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt pairGradingTwist ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (weightedDegree2 w U) * pt pairGradingTwist ^ (weightedDegree2 w U - Finsupp.weight w a) * pt pairGradingTwist ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (weightedDegree2 w U) * pt pairGradingTwist ^ (weightedDegree2 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem dehomogenize_X_pivot (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    dehomogenize6 (ι := ι) (φ := φ) (s := s) K n hn (X (special_sets_and_minimal_closure n hn)) = 1 := by
  rw [dehomogenize6]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem dehomogenize_X_of_ne2 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n))
    (hWitness : v ≠ special_sets_and_minimal_closure n hn) : dehomogenize6 K n hn (X v) = X v := by
  rw [dehomogenize6]
  refine (aeval_X _ _).trans ?_
  exact if_neg hWitness

theorem pivotTail_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [pivotTailWitt]

theorem truncate_truncatedInversePow (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (levelStepCount : ℕ) :
    WittVector.truncate n (truncatedInversePow (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n levelStepCount) *
      WittVector.truncate n (1 + pivotTailWitt (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n) ^ levelStepCount = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (pivotTailWitt (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1)) with hNSpec
  have hN : N ^ (m + 1) = 0 := by
    rw [hNSpec, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_pow_eq_zero_of_coeff_zero_eq_zero _ (pivotTail_coeff_zero p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ levelStepCount, WittVector.truncate (m + 1) (truncatedInversePow (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) levelStepCount) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((levelStepCount + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro levelStepCount
    simp only [truncatedInversePow, map_sum, map_mul, map_intCast, map_pow, hNSpec]
  rw [map_add, map_one, ← hNSpec]
  induction levelStepCount with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ levelStepCount ih =>
    rw [hB] at ih ⊢
    have step := sum_mul_one_add_of_pow_eq_zero N m hN (fun i => (-1 : ℤ) ^ i * ((levelStepCount + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((levelStepCount + i - 1).choose i : ℤ)) (by simp) (fun i => signed_choose_succ_identity levelStepCount i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ levelStepCount), ← mul_assoc, step, ih]

end

theorem witt_relation_coeff_identities : wittRelationCoefficientIdentities := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have hWittEq : ∀ x y : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply hWittEq
    have hTruncMap : ∀ l : ι, WittVector.truncate n (WittVector.map (scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
        (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l)) =
        WittVector.truncate n (unitShiftedVariables (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
          WittVector.truncate n (truncatedInversePow (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n (ackermannBound2 n k τ l)) := by
      intro l
      rw [← map_mul, unitShiftedVariables_inl]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [wittVariables, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaledSubstitution, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
          (originalWittRelations p n ρ i))
        = aeval (fun l => WittVector.truncate n (unitShiftedVariables (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
            WittVector.truncate n (truncatedInversePow (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n (ackermannBound2 n k τ l))) (ρ i) := by
          rw [show originalWittRelations p n ρ i = aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i) from rfl,
            map_aeval_int, map_aeval_int]
          simp only [Function.comp_def, hTruncMap]
      _ = WittVector.truncate n (truncatedInversePow (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n (weightedDegree2 (ackermannBound2 n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ unitShiftedVariables (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n)
              (hom (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i)) :=
          aeval_scaled_eq_inverse_mul_hom (ackermannBound2 n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
            (fun levelStepCount => WittVector.truncate n (truncatedInversePow p (PrimeCoordinates.PrimeFieldClosure p) n levelStepCount))
            (fun levelStepCount => by
              simp only [Function.comp_apply, unitShiftedVariables_pivot]
              exact truncate_truncatedInversePow p n hn levelStepCount)
      _ = _ := by rw [map_mul, map_aeval_int]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι φ s => n))).coeff m = 0 ∨
        (pivotTailWitt (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (pivotTail_coeff_zero p _ n)
      · exact Or.inl (h1 m h)
    have hMapEq : ∀ l : ExtendedIndex2 ι φ s, WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom
        (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) l) = unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [unitShiftedVariables_inl]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [wittVariables, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehomogenize_X_of_ne2 _ n hn _ (fun h => by
            have := congrArg (fun v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) => v.1.1) h
            simp [pairGradingTwist, special_sets_and_minimal_closure] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + pivotTailWitt p (PrimeCoordinates.PrimeFieldClosure p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [wittVariables, pivotTailWitt, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact dehomogenize_X_pivot _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact dehomogenize_X_of_ne2 _ n hn _ (fun h => by
              have := congrArg (fun v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) => v.1.2) h
              simp [special_sets_and_minimal_closure] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [unitShiftedVariables_slot]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [wittVariables, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehomogenize_X_of_ne2 _ n hn _ (fun h => by
            have := congrArg (fun v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) => v.1.1) h
            simp [pairGradingTwist, special_sets_and_minimal_closure] at this)
        · rw [dif_neg hm, map_zero]
    have hr : relationWittFamily (s := s) p n k τ ρ u (Sum.inl i) = aeval (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p))
        (hom (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i)) := rfl
    have hc : dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn ((aeval (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p))
        (hom (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom (aeval (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p))
          (hom (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, map_aeval_int]
    simp only [Function.comp_def, hMapEq]

end ArithmeticCore.E.PositivelyHomogeneous
