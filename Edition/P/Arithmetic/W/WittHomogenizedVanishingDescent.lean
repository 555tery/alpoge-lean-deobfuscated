/- Reading edition
Uses weighted Teichmüller scaling, truncation, and evaluation at a normalized homogenizing
coordinate to descend polynomial vanishing from scaled congruent representatives.
-/

import P.Arithmetic.V.VerschiebungTruncationAndInverse

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section importedLogarithmicGeneralBound

theorem ev_eq_of_truncate_eq2 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : CoordinateFamily p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : CoordPolynomial K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : CoordIndex (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem ev_ev_eq_ev_map {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {depPrime : ι' → ℕ} (z : CoordinateFamily p ι' K)
    (R : CoordinateFamily p ι (CoordPolynomial K depPrime)) (P : CoordPolynomial K dep) :
    ev K depPrime z (ev K dep R P) = ev K dep (CoordinateFamily.map (ev K depPrime z).toRingHom R) P := by
  change (ev K depPrime z).comp (aeval fun v : CoordIndex dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, CoordinateFamily.map, WittVector.map_coeff]
  rfl

end importedLogarithmicGeneralBound

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def scaleWittFamily (n k : ℕ) (τ : ι → ℝ) (c : K) (x : CoordinateFamily p (ExtendedIndex2 ι φ s) K) :
    CoordinateFamily p (ExtendedIndex2 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ extendedWeightNat n k τ v) * x v

theorem scale_witt_family_coeff (n k : ℕ) (τ : ι → ℝ) (c : K) (x : CoordinateFamily p (ExtendedIndex2 ι φ s) K)
    (v : ExtendedIndex2 ι φ s) (j : ℕ) :
    (scaleWittFamily n k τ c x v).coeff j = c⁻¹ ^ (extendedWeightNat n k τ v * p ^ j) * (x v).coeff j := by
  rw [scaleWittFamily, WittAuxiliary.teichmuller_mul_coeff2, ← pow_mul]

theorem ev_scaled_monomial {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : CoordinateFamily p (ExtendedIndex2 ι φ s) K)
    (b : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) (r : K) :
    ev K (fun _ : ExtendedIndex2 ι φ s => n) (scaleWittFamily n k τ c x) (monomial b r) =
      c⁻¹ ^ scaledCoordWeight p n k τ b * ev K (fun _ : ExtendedIndex2 ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, scale_witt_family_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (extendedWeightNat n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ scaledCoordWeight p n k τ b := by
    simp only [scaledCoordWeight, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem scaled_weight_add_hom_single {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : WittMultiIndex (fun _ :
    ExtendedIndex2 ι φ s => n)) (m : ℕ) :
    scaledCoordWeight p n k τ (a + Finsupp.single (special_sets_and_minimal_closure n hn) m) = scaledCoordWeight p n k τ a + m := by
  rw [scaledCoordWeight, scaledCoordWeight, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [special_sets_and_minimal_closure, extendedWeightNat, pairGradingTwist]

theorem ev_scaled_homogenization {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x :
    CoordinateFamily p (ExtendedIndex2 ι φ s) K)
    (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) (hF : ∀ a ∈ F.support, scaledCoordWeight p n k τ a ≤ N) :
    ev K (fun _ : ExtendedIndex2 ι φ s => n) (scaleWittFamily n k τ c x) (LocalModels p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : ExtendedIndex2 ι φ s => n) x (LocalModels p K n k hn τ N F) := by
  simp only [LocalModels, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ev_scaled_monomial, scaled_weight_add_hom_single, Nat.add_sub_cancel' (hF a ha)]

theorem ev_homogenization_of_coeff_zero_one {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x :
    CoordinateFamily p (ExtendedIndex2 ι φ s) K)
    (hx : (x pairGradingTwist).coeff 0 = 1) (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    ev K (fun _ : ExtendedIndex2 ι φ s => n) x (LocalModels p K n k hn τ N F) = ev K (fun _ : ExtendedIndex2 ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [LocalModels, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : ExtendedIndex2 ι φ s => n) x (monomial (Finsupp.single (special_sets_and_minimal_closure n hn)
      (N - scaledCoordWeight p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x pairGradingTwist).coeff 0) ^ (N - scaledCoordWeight p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem truncate_one_add_pivotTail_eval [CharP K p] {n : ℕ} (x : CoordinateFamily p (ExtendedIndex2 ι φ s) K)
    (hx : (x pairGradingTwist).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x pairGradingTwist) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x pairGradingTwist).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [pivotTailWitt, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [pivotTailWitt, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [pivotTailWitt, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, truncate_verschiebung_pow_eq_zero]

theorem exists_truncate_scaled_variable_eval [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : CoordinateFamily p (ExtendedIndex2 ι φ s) K)
    (hx : (x pairGradingTwist).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) * truncatedInversePow (ι := ι) (φ :=
            φ) (s := s) p K n (ackermannBound2 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x pairGradingTwist) ^ ackermannBound2 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := truncate_one_add_pivotTail_eval (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((ackermannBound2 n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [truncatedInversePow, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact one_add_pow_mul_neg_binomial_sum hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem scaled_coord_weight_le_of_index_weight_le {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a :
    WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n))
    (h : indexWeight p (extendedWeight n k τ) a ≤ E) : scaledCoordWeight p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ExtendedIndex2 ι φ s, extendedWeight n k τ t = (extendedWeightNat n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [extendedWeight, extendedWeightNat]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (scaledCoordWeight p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * indexWeight p (extendedWeight (m + 1) k τ) a := by
    simp only [scaledCoordWeight, indexWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, coordWeight]
    field_simp
    ring
  have h' : (scaledCoordWeight p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : scaledCoordWeight p (m + 1) k τ a ≤ p ^ m * E)


theorem hHeightPos3 : homogenizedVanishingDescent := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep hRepAux
  have ht : (q : ℤ) ^ hQIndep n k q J * z' pairGradingTwist ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep pairGradingTwist
  have hl : ∀ l, (q : ℤ) ^ (hQIndep n k q J * ackermannBound2 n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : PrimeCoordinates.PrimeFieldClosure p := ((z' pairGradingTwist : ℤ) : PrimeCoordinates.PrimeFieldClosure p) with hcEq
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' pairGradingTwist := (CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ hQIndep n k q J * z' pairGradingTwist :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ hQIndep n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : CoordinateFamily p (ExtendedIndex2 ι φ s) (PrimeCoordinates.PrimeFieldClosure p) :=
      integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z' with hxDef
  have hx0 : (x pairGradingTwist).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) (z' pairGradingTwist)
    simp only [hxDef, integerWittPoint, hcEq]
    exact h
  set x' := scaleWittFamily n k τ c x with hXPrimeEq
  have hx' : (x' pairGradingTwist).coeff 0 = 1 := by
    rw [hXPrimeEq, scale_witt_family_coeff, hx0]
    simp [extendedWeightNat, pairGradingTwist, hc]
  have hF : ∀ a ∈ (scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P).support,
      scaledCoordWeight p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => scaled_coord_weight_le_of_index_weight_le hn k τ E a (((Finsupp.mem_supported
        (PrimeCoordinates.PrimeFieldClosure p) _).mp hP) ha)
  have hF0 : ev (PrimeCoordinates.PrimeFieldClosure p) _ x' (scaledSubstitution (s := s) (φ :=
      φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) = 0 := by
    rw [← ev_homogenization_of_coeff_zero_one hn k τ (p ^ (n - 1) * E) x' hx', hXPrimeEq, ev_scaled_homogenization hn k τ _ c x _ hF]
    have h0 : ev (PrimeCoordinates.PrimeFieldClosure p) _ x (LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ
        (p ^ (n - 1) * E)
        (scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)) = 0 := hRepAux
    rw [h0, mul_zero]
  rw [show ev (PrimeCoordinates.PrimeFieldClosure p) _ x' (scaledSubstitution (s := s) (φ :=
      φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (CoordinateFamily.map (ev
          (PrimeCoordinates.PrimeFieldClosure p) _ x').toRingHom
        (fun l => wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl l) *
          truncatedInversePow (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n
              (ackermannBound2 n k τ l))) P from ev_ev_eq_ev_map x' _ P] at hF0
  rw [ev_eq_of_truncate_eq2 (w := integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := exists_truncate_scaled_variable_eval k τ x' hx' l
  have hInlCongr : z' (Sum.inl l) ≡ z l * z' pairGradingTwist ^ ackermannBound2 n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' pairGradingTwist ^ ackermannBound2 n k τ l)
    have h2 := (ht.pow (ackermannBound2 n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (hQIndep n k q J * ackermannBound2 n k τ l) * z' (Sum.inl l) * z' pairGradingTwist ^ ackermannBound2 n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ hQIndep n k q J * z' pairGradingTwist) ^ ackermannBound2 n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) *
        WittVector.truncate n ((z' pairGradingTwist : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure
            p)) ^ ackermannBound2 n k τ l := by
    rw [truncate_int_cast_eq_of_mod_eq n hInlCongr]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) :
      WittVector p (PrimeCoordinates.PrimeFieldClosure p)) *
      WittVector.truncate n (x' pairGradingTwist) ^ ackermannBound2 n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ ackermannBound2 n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ ackermannBound2 n k τ l) * ((z' (Sum.inl l) : ℤ) :
          WittVector p (PrimeCoordinates.PrimeFieldClosure p)) = _
      rw [map_pow]
    have e2 : x' pairGradingTwist = WittVector.teichmuller p c⁻¹ * ((z' pairGradingTwist : ℤ) :
        WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' pairGradingTwist : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end ArithmeticCore.E.PositivelyHomogeneous
