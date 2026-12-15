/- Reading edition
Verifies truncated inverse powers using a signed binomial recurrence and relates
transformed Witt relation coefficients to evaluations of homogenized polynomials after
specialization.
-/

import P.ExplicitBounds.W.WeightedWittHomogenizationData

open scoped BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
  {n : ℕ} (k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)

private theorem map_aeval_int {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P

private theorem signed_choose_recurrence (m i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((m + 1 + (i + 1) - 1).choose (i + 1) : ℤ) +
        (-1) ^ i * ((m + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((m + (i + 1) - 1).choose (i + 1) : ℤ) := by
  rw [show m + 1 + (i + 1) - 1 = m + i + 1 by omega, show m + 1 + i - 1 = m + i by omega,
    show m + (i + 1) - 1 = m + i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private theorem truncated_sum_mul_one_add {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (hx : x ^ (d + 1) = 0) (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (d + 1), (b i : R) * x ^ i := by
  have e : (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range d, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem pow_coeff_eq_zero_of_lt {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

omit [Fact p.Prime] in
private theorem homogenizingTail_coeff_zero (K : Type) [CommRing K] :
    (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [homogenizingTail]

private theorem truncate_inversePower_mul_pow (hn : 0 < n) (m : ℕ) :
    WittVector.truncate n (truncatedInversePower (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n m) *
      WittVector.truncate n (1 + homogenizingTail (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n) ^ m =
        1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (d + 1)
    (homogenizingTail (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) (d + 1)) with hN
  have hNilpotent : N ^ (d + 1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, pow_coeff_eq_zero_of_lt _ (homogenizingTail_coeff_zero _) (d + 1) i i.isLt]
    simp
  have hB : ∀ m, WittVector.truncate (d + 1)
      (truncatedInversePower (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) (d + 1) m) =
      ∑ i ∈ Finset.range (d + 1),
        (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : TruncatedWittVector p (d + 1) _) *
          N ^ i := by
    intro m
    rw [truncatedInversePower, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := truncated_sum_mul_one_add N d hNilpotent
      (fun i => (-1 : ℤ) ^ i * ((m + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ)) (by simp) (signed_choose_recurrence m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ m), ← mul_assoc, step, ih]

private theorem eval_scaled_eq_inv_mul_homogenized {R : Type*} [CommRing R] (w : ι → ℕ)
    (U : MvPolynomial ι ℤ) (x : LiftedVar ι φ s → R) (b : ℕ → R)
    (hb : ∀ m, b m * x homogVar ^ m = 1) :
    aeval (fun l => x (Sum.inl l) * b (w l)) U =
      b (weightedDegree w U) * aeval x (homogenizeWith (s := s) w (weightedDegree w U) U) := by
  classical
  have h1 : x homogVar * b 1 = 1 := by rw [mul_comm, ← pow_one (x homogVar), hb]
  have hu : IsUnit (x homogVar) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [homogenizeWith, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ weightedDegree w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL : (a.prod fun i e => b (w i) ^ e) * x homogVar ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR : b (weightedDegree w U) * x homogVar ^ (weightedDegree w U - Finsupp.weight w a) *
      x homogVar ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i e => b (w i) ^ e) =
      b (weightedDegree w U) * x homogVar ^ (weightedDegree w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

private theorem dehomogenize_homogenizingCoord (K : Type) [Field K] (hn : 0 < n) :
    dehomogenize (ι := ι) (φ := φ) (s := s) K n hn (X (homogenizingCoord n hn)) = 1 := by
  rw [dehomogenize, aeval_X, ite_eq_left rfl]

private theorem dehomogenize_X_of_ne (K : Type) [Field K] (hn : 0 < n)
    {v : CoordIndex (fun _ : LiftedVar ι φ s => n)} (hWitness : v ≠ homogenizingCoord n hn) :
    dehomogenize K n hn (X v) = X v := by
  rw [dehomogenize, aeval_X, ite_eq_right hWitness]

private theorem map_dehomogenize_wittVariables (hn : 0 < n) (l : LiftedVar ι φ s) :
    WittVector.map (dehomogenize (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom
      (wittVariables p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) l) =
        specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) n l := by
  have hNeBase : ∀ {l : LiftedVar ι φ s} {m : ℕ} (h : m < n), l ≠ homogVar ∨ m ≠ 0 →
      (⟨(l, m), h⟩ : CoordIndex (fun _ : LiftedVar ι φ s => n)) ≠ homogenizingCoord n hn := by
    rintro l m h hl he
    simp only [homogenizingCoord, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni : ∀ l, l ≠ homogVar → WittVector.map (dehomogenize (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom
      (wittVariables p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) l) =
        wittVariables p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [wittVariables, WittVector.coeff_mk]
    by_cases hm : m < n
    · rw [dite_eq_left hm]
      exact dehomogenize_X_of_ne _ hn (hNeBase hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd : ∀ m,
        (1 : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : LiftedVar ι φ s => n))).coeff m = 0 ∨
        (homogenizingTail (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (homogenizingTail_coeff_zero _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inr (Sum.inl ())) =
      1 + homogenizingTail p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [wittVariables, homogenizingTail, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact dehomogenize_homogenizingCoord _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm : m + 1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact dehomogenize_X_of_ne _ hn (hNeBase hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [homogVar])

theorem transformed_relation_coeff (i : κ) {j : ℕ} (hj : j < n) :
    (WittVector.map (weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
        (relationFamily p n ρ i)).coeff j =
      (truncatedInversePower p (PrimeCoordinates.PrimeFieldClosure p) n (weightedDegree (scaledWeight n k τ) (ρ i)) *
        aeval (specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
          (homogenizeWith (s := s) (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn : 0 < n := by omega
  suffices h : WittVector.truncate n (WittVector.map
      (weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
        (relationFamily p n ρ i)) =
      WittVector.truncate n
        (truncatedInversePower p (PrimeCoordinates.PrimeFieldClosure p) n (weightedDegree (scaledWeight n k τ) (ρ i)) *
          aeval (specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
            (homogenizeWith (s := s) (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx : ∀ l : ι, WittVector.truncate n (WittVector.map
      (weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
        (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l)) =
      WittVector.truncate n (specializedVariables (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
        WittVector.truncate n (truncatedInversePower p (PrimeCoordinates.PrimeFieldClosure p) n (scaledWeight n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm : (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
      simp [wittVariables, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, weightedHomogenization, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (specializedVariables (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl l)) *
          WittVector.truncate n (truncatedInversePower p (PrimeCoordinates.PrimeFieldClosure p) n (scaledWeight n k τ l)))
          (ρ i) := by
        rw [relationFamily, map_aeval_int, map_aeval_int]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (eval_scaled_eq_inv_mul_homogenized (scaledWeight n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
          (fun m => WittVector.truncate n (truncatedInversePower p (PrimeCoordinates.PrimeFieldClosure p) n m))
          (fun m => truncate_inversePower_mul_pow hn m)).trans ?_
        rw [map_mul, map_aeval_int]

theorem dehomogenize_extended_relation_coeff (hn : 0 < n) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ)
    {j : ℕ} (hj : j < n) :
    dehomogenize (PrimeCoordinates.PrimeFieldClosure p) n hn ((extendedRelationFamily (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
        (homogenizeWith (s := s) (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [extendedRelationFamily, loweredSystem]
  refine (WittVector.map_coeff (dehomogenize (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom _ j).symm.trans ?_
  have h : ⇑(WittVector.map (dehomogenize (PrimeCoordinates.PrimeFieldClosure p) n hn).toRingHom) ∘
      wittVariables p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) =
          specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) n :=
    funext (map_dehomogenize_wittVariables hn)
  rw [map_aeval_int, h]

end ArithBounds.WeightedHomogenization
