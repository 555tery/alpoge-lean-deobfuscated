/- Reading edition
Combines finite and archimedean determinant estimates through weighted sums over field
automorphisms, controlling the small prime correction and relating finite sums to averaged
place sums.
-/

import P.ExplicitBounds.L.LocalPlacesAndOrbitDeterminants

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.IdealPrimes
open NumberField IsDedekindDomain LocalOrbitDeterminants

namespace DeterminantPlaceSums

section NumberFieldEstimates
variable {L : Type} [Field L] [NumberField L]

def total_layout_size_le (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem weighted_place_sum_add (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    total_layout_size_le S (f + g) (f' + g') = total_layout_size_le S f f' + total_layout_size_le S g g' := by
  simp only [total_layout_size_le, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem weighted_place_sum_sub (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    total_layout_size_le S (f - g) (f' - g') = total_layout_size_le S f f' - total_layout_size_le S g g' := by
  simp only [total_layout_size_le, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem weighted_place_sum_sum (S : Finset Nat.Primes) {ι : Type} (t : Finset ι)
    (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : total_layout_size_le S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t,
        total_layout_size_le S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [total_layout_size_le]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                          weighted_place_sum_add, ih]

theorem weighted_place_sum_mono (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ}
    {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : total_layout_size_le S f f' ≤ total_layout_size_le S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _))
        (Finset.sum_le_sum fun h _ => hf' h)

def conjugateNormalizedOrder (w : Nat.Primes → Construction6.FinitePlace3 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
  fun q h => Construction6.normalizedOrder (w q) q (h y)

def positiveConjugateOrder (w : Nat.Primes → Construction6.FinitePlace3 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) →
    ℝ :=
  fun q h => max (Construction6.normalizedOrder (w q) q (h y)) 0

def conjugateNegLogNorm (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def positiveConjugateNegLogNorm (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem averaged_place_sum_mul_card (w : Nat.Primes → Construction6.FinitePlace3 L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L)
    (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (Construction6.normalizedOrder (w q) q (h y)) = 0) :
    Construction6.averagedPlaceSum w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      total_layout_size_le S (fun q h => φ (Construction6.normalizedOrder (w q) q (h y)))
          (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold Construction6.averagedPlaceSum total_layout_size_le
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra hqMem5
  exact hq (by simp [hS q hqMem5])

end NumberFieldEstimates

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def finiteDeterminantContribution (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d)
    (W : Construction6.FinitePlace3 L) (q : ℕ)
    (P : Fin d → Construction6.FinitePlace3 F) : ℝ :=
  ∑ a, (Construction6.localValuationContribution (Construction6.normalizedOrder W q) (σ (A a) x₀) -
      unitRamificationCorrection W (σ (A a) x₀)
      (Construction6.negLogValuation (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + Construction6.normalizedOrder W q (d.factorial :
        L)) + 1 else 0) -
    Construction6.normalizedOrder W q (Matrix.of fun a => inducedMap (A a)).det

theorem finite_sum_le_det_contribution (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d)
    {w : Construction6.FinitePlace3 L}
    {q : ℕ} (hw : Construction6.LiesAbovePrime w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → Construction6.FinitePlace3 F) :
    ∑ a, (max (Construction6.normalizedOrder w q (h (σ (A a) x₀))) 0 + Construction6.normalizedOrder w q (h
        (1 - σ (A a) x₀))) -
        ∑ a, unitRamificationCorrection (comapPlace h w) (σ (A a) x₀) (Construction6.negLogValuation (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + Construction6.normalizedOrder w q
            (d.factorial : L)) + 1 else 0) -
        Construction6.normalizedOrder w q (h (Matrix.of fun a => inducedMap (A a)).det) ≤
      finiteDeterminantContribution σ x₀ inducedMap A (comapPlace h w) q P := by
  have hLocalLogBound : ∀ y : L, max (Construction6.normalizedOrder w q (h y)) 0 + Construction6.normalizedOrder w q (h
      (1 - y)) ≤
      Construction6.localValuationContribution (Construction6.normalizedOrder (comapPlace h w) q) y := by
    intro y
    have := finite_order_sum_le_local_term (lies_over_comap_place h hw) y
    rwa [normalized_order_comap_place, normalized_order_comap_place] at this
  have hsum : ∑ a, (max (Construction6.normalizedOrder w q (h (σ (A a) x₀))) 0 +
      Construction6.normalizedOrder w q (h (1 - σ (A a) x₀))) -
      ∑ a, unitRamificationCorrection (comapPlace h w) (σ (A a) x₀) (Construction6.negLogValuation (P (A a)) (q : F)).toNat ≤
      ∑ a, (Construction6.localValuationContribution (Construction6.normalizedOrder (comapPlace h w) q) (σ (A a) x₀) -
        unitRamificationCorrection (comapPlace h w) (σ (A a) x₀) (Construction6.negLogValuation (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [hLocalLogBound (σ (A a) x₀)]
  unfold finiteDeterminantContribution
  simp only [normalized_order_comap_place, map_natCast]
  linarith

def archDeterminantContribution (x : Fin d → L) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, Construction6.localValuationContribution (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
    (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => inducedMap (A a)).det‖

theorem arch_sum_le_det_contribution (x : Fin d → L) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ)
    (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ
            (h (Matrix.of fun a => inducedMap (A a)).det)‖ ≤
      archDeterminantContribution x inducedMap A (τ.comp (h : L →+* L)) := by
  have hLocalLogBound : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ
      (h (1 - x (A a)))‖ - Real.log 2 ≤ Construction6.localValuationContribution
          (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖)
          (x (A a)) :=
    fun a => arch_log_sum_le_local_term (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hLocalLogBound a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  unfold archDeterminantContribution
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => inducedMap (A a)).det‖ =
      ‖τ (h (Matrix.of fun a => inducedMap (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem unit_correction_of_restriction (τ : F →ₐ[ℚ] L) {P : Construction6.FinitePlace3 F} {W : Construction6.FinitePlace3 L}
    (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    unitRamificationCorrection W (τ x₀) (Construction6.negLogValuation P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
          1 then 1 - 1 / (Construction6.negLogValuation P (q : F) : ℝ) else 1 := by
  have e1 := valuation_eq_one_iff_of_restriction hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact valuation_eq_one_iff_of_restriction hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((Construction6.negLogValuation P (q : F)).toNat : ℕ) : ℝ) = (Construction6.negLogValuation P (q : F)
      : ℝ) := by
    have h0 : ((Construction6.negLogValuation P (q : F)).toNat : ℤ) = Construction6.negLogValuation P (q : F) :=
      Int.toNat_of_nonneg (order_nonneg_of_valuation_le_one (valuation_nat_cast_le_one P q))
    exact_mod_cast h0
  unfold unitRamificationCorrection
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem small_prime_correction_sum_le (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have hLogTwoLeOne4 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hTermLe2 : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have hLogBound28 := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hOrderLogNonneg : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) hLogBound28
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G :=
          mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log
              (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have hSmallPrimeSumLe : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const,
        nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) *
        (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum hTermLe2
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S,
        (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end DeterminantPlaceSums

open DeterminantPlaceSums in
theorem determinant_inputs_imply : Construction6.DeterminantInputsImply := by
  intro hRestriction hFI hIP hRpowLe hL hAAux hTrans hLogNonneg hA L F _ _ _ _ _ d s σ x₀ ζ inducedMap A hd hgen hAux
  classical
  have hDPos : 0 < d := hd ▸ Module.finrank_pos
  have hDLeAutCard : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrank_le_card_aut_of_embedding (σ ⟨0, hDPos⟩)
  have hAutCardPos : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hDPos.trans_le hDLeAutCard
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, hDPos⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, hDPos⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => exists_lies_over_prime (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    exists_range_eq_approxClosure ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔
      (comapPlace h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, valuation_comap_place]
    rfl
  choose H hWeightedBounds hErrorBound using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    exists_finite_orbit_det_bound hRestriction hFI hIP hRpowLe hL σ x₀ ζ inducedMap A hgen hAux hDLeAutCard
        (lies_over_comap_place h (hw₀ q)) (P q h)
        (hPc q h)
  choose hWeightRelation2 _ hCoprimeBound using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => finiteDeterminantContribution σ x₀ inducedMap A (comapPlace h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose chosenIndex2 hChosenSpec hTermLe using fun h : L ≃ₐ[ℚ] L =>
    exists_arch_orbit_det_bound hL ζ (fun i => σ i x₀) inducedMap A hgen.ne hAux (τ₀.comp (h : L →+* L))
  obtain ⟨maxIndex, -, hMaxImage⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => archDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (h : L →+* L)))
        Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → Construction6.OrbitIndex d | Construction6.dependentJacobianDet ζ
      (fun i => σ i x₀) inducedMap J ≠ 0},
      nonunitPrimes (Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap J)) ∪
      (⋃ b ∈ {b : Construction6.OrbitIndex d | b.base_proof ζ (fun i => σ i x₀) ≠ 0},
      nonunitPrimes (b.base_proof ζ (fun i => σ i x₀))) ∪
      (nonunitPrimes (Matrix.of fun a => inducedMap (A a)).det ∪ nonunitPrimes ((d.factorial : ℕ) : L)) ∪ ⋃ i,
      (nonunitPrimes (σ i x₀) ∪ nonunitPrimes (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J hIndexJ => finite_nonunit_primes_of_ne_zero hIndexJ).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => finite_nonunit_primes_of_ne_zero hb)).union
      ((finite_nonunit_primes_of_ne_zero hAux).union (finite_nonunit_primes_of_ne_zero hfac))).union
      (Set.finite_iUnion fun i => (finite_nonunit_primes_of_ne_zero (hgen.ne i).1).union
          (finite_nonunit_primes_of_ne_zero (hsub i)))
  set S := hfin.toFinset with hS
  have hNonzeroJOutside : ∀ q ∉ S, ∀ J, Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap J ≠ 0 →
      q ∉ nonunitPrimes (Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap J) :=
    fun q hq J hIndexJ hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) hIndexJ hb)))))
  have hNonzeroBOutside : ∀ q ∉ S, ∀ b : Construction6.OrbitIndex d, b.base_proof ζ (fun i => σ i x₀) ≠ 0 →
      q ∉ nonunitPrimes (b.base_proof ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have hDetOutside : ∀ q ∉ S, q ∉ nonunitPrimes (Matrix.of fun a => inducedMap (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have hFactorialOutside : ∀ q ∉ S, q ∉ nonunitPrimes ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have hConjugatesOutside : ∀ q ∉ S, ∀ i, q ∉ nonunitPrimes (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have hOneSubOutside : ∀ q ∉ S, ∀ i, q ∉ nonunitPrimes (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have hAutOutside : ∀ y : L, (∀ q ∉ S, q ∉ nonunitPrimes y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L,
      Construction6.normalizedOrder (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← normalized_order_comap_place]
    exact normalized_order_zero_off_exceptional (lies_over_comap_place h (hw₀ q)) (hy q hq)
  refine ⟨fun q => comapPlace (hWeightRelation2 q) (w₀ q), fun q => H q (hWeightRelation2 q), τ₀.comp (maxIndex : L →+* L),
    chosenIndex2 maxIndex, fun q => ⟨lies_over_comap_place _ (hw₀ q), hWeightedBounds q (hWeightRelation2 q)⟩, (hChosenSpec maxIndex).1,
    (hChosenSpec maxIndex).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-Construction6.normalizedOrder (comapPlace (hWeightRelation2 q) (w₀ q)) q (Construction6.dependentJacobianDet ζ
          (fun i => σ i x₀) inducedMap (H q (hWeightRelation2 q))) -
        Construction6.nonunitIndicator ζ
            (fun i => σ i x₀) (comapPlace (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q))) * Real.log
            (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra hqMem5
    apply hq
    have hIndexJ := (hWeightedBounds q (hWeightRelation2 q)).1
    have hO := lies_over_comap_place (hWeightRelation2 q) (hw₀ q)
    have h1 := normalized_order_zero_off_exceptional hO (hNonzeroJOutside q hqMem5 _ hIndexJ)
    have h2 : Construction6.nonunitIndicator ζ
        (fun i => σ i x₀) (comapPlace (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q)) = 0 := by
      unfold Construction6.nonunitIndicator
      have hValuation : ∀ a, (comapPlace (hWeightRelation2 q) (w₀ q)).valuation L
          ((H q (hWeightRelation2 q) a).base_proof ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra hWitness
          exact hNonzeroBOutside q hqMem5 _ (base_ne_zero_of_det_ne_zero hIndexJ a) ⟨_, hO, hWitness⟩
      simp only [hValuation, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hAutCardEq : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have hLayoutBound : total_layout_size_le S (fun q h => finiteDeterminantContribution σ x₀ inducedMap A (comapPlace h (w₀ q)) q (P q h))
      (fun h => archDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-Construction6.normalizedOrder (comapPlace (hWeightRelation2 q) (w₀ q)) q
        (Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap (H q (hWeightRelation2 q))) -
        Construction6.nonunitIndicator ζ
            (fun i => σ i x₀) (comapPlace (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (maxIndex : L →+* L))
            (Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap (chosenIndex2 maxIndex))‖) := by
    unfold total_layout_size_le
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, finiteDeterminantContribution σ x₀ inducedMap A (comapPlace h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * finiteDeterminantContribution σ x₀ inducedMap A (comapPlace (hWeightRelation2 q) (w₀ q)) q
              (P q (hWeightRelation2 q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, finiteDeterminantContribution σ x₀ inducedMap A (comapPlace (hWeightRelation2 q) (w₀ q)) q
              (P q (hWeightRelation2 q)) :=
              Finset.sum_le_sum fun h _ => hCoprimeBound q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hLogBound28 := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * finiteDeterminantContribution σ x₀ inducedMap A (comapPlace (hWeightRelation2 q) (w₀ q)) q
            (P q (hWeightRelation2 q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 hLogBound28
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hErrorBound q (hWeightRelation2 q)) hLogBound28) hAutCardPos.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, archDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (maxIndex : L →+* L)) :=
            Finset.sum_le_sum fun h _ => hMaxImage h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * archDeterminantContribution (fun i => σ i x₀) inducedMap A
            (τ₀.comp (maxIndex : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hTermLe maxIndex) hAutCardPos.le
  have hLayoutDiffBound : total_layout_size_le S ((∑ a, (positiveConjugateOrder w₀ (σ (A a) x₀) +
      conjugateNormalizedOrder w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        unitRamificationCorrection (comapPlace h (w₀ q)) (σ (A a) x₀) (Construction6.negLogValuation (P q h (A a)) ((q : ℕ) :
            F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + Construction6.normalizedOrder (w₀ q) q (d.factorial : L)) + 1 else 0) -
      conjugateNormalizedOrder w₀ (Matrix.of fun a => inducedMap (A a)).det)
      ((∑ a, (positiveConjugateNegLogNorm τ₀ (σ (A a) x₀) + conjugateNegLogNorm τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - conjugateNegLogNorm τ₀
      (Matrix.of fun a => inducedMap (A a)).det) ≤
          total_layout_size_le S (fun q h => finiteDeterminantContribution σ x₀ inducedMap A (comapPlace h (w₀ q)) q (P q h))
        (fun h => archDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (h : L →+* L))) := by
    refine weighted_place_sum_mono S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, positiveConjugateOrder, conjugateNormalizedOrder]
      exact finite_sum_le_det_contribution σ x₀ inducedMap A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, positiveConjugateNegLogNorm, conjugateNegLogNorm,
        Finset.sum_const_zero, sub_zero]
      exact arch_sum_le_det_contribution (fun i => σ i x₀) inducedMap A τ₀ h
  rw [weighted_place_sum_sub, weighted_place_sum_sub, weighted_place_sum_sub, weighted_place_sum_sum,
      weighted_place_sum_sum] at hLayoutDiffBound
  simp only [weighted_place_sum_add] at hLayoutDiffBound
  have hHeightLe : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * StatementData.ht x₀ ≤
      total_layout_size_le S (positiveConjugateOrder w₀ (σ (A a) x₀)) (positiveConjugateNegLogNorm τ₀ (σ (A a) x₀)) := by
    intro a
    have e := averaged_place_sum_mul_card w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [hAutOutside _ (fun q hq => hConjugatesOutside q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * Construction6.averagedPlaceSum w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (hLogNonneg hTrans L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) hAutCardPos.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have hOutsideEstimate : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ nonunitPrimes y) →
      total_layout_size_le S (conjugateNormalizedOrder w₀ y) (conjugateNegLogNorm τ₀ y) = 0 := by
    intro y hy hyS
    have e := averaged_place_sum_mul_card w₀ τ₀ id y S (fun q hq h => by simp [hAutOutside _ hyS q hq h])
    rw [hAAux L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have hLayoutBoundEach : ∀ a, total_layout_size_le S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      unitRamificationCorrection (comapPlace h (w₀ q)) (σ (A a) x₀) (Construction6.negLogValuation (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ Nat.card (L ≃ₐ[ℚ] L) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := hA hTrans L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1
        (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ hAutCardPos, hd] at e
    have he : total_layout_size_le S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        unitRamificationCorrection (comapPlace h (w₀ q)) (σ (A a) x₀) (Construction6.negLogValuation (P q h (A a)) ((q : ℕ) :
            F)).toNat)
        (fun _ => 0) = ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L,
          (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) =
              1 then 1 - 1 / (Construction6.negLogValuation (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) *
                  Real.log (q : ℕ) := by
      unfold total_layout_size_le
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [unit_correction_of_restriction (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have hFactorialLogSum : ∑ q ∈ S, Construction6.normalizedOrder (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) =
      Real.log (d.factorial : ℝ) := by
    have e := hOutsideEstimate _ hfac hFactorialOutside
    unfold total_layout_size_le conjugateNormalizedOrder conjugateNegLogNorm at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hAutCardEq] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (∑ q ∈ S, Construction6.normalizedOrder (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) - Real.log
            (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left hAutCardPos.ne']
  have hSmallPrimeLayout : total_layout_size_le S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + Construction6.normalizedOrder (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 *
          s * Real.log 2) := by
    have hc := small_prime_correction_sum_le S (Nat.card (L ≃ₐ[ℚ] L)) s
        (fun q => Construction6.normalizedOrder (w₀ q) q (d.factorial : L))
      (fun q => normalized_order_nonneg (hw₀ q) (valuation_nat_cast_le_one _ _))
    rw [hFactorialLogSum] at hc
    unfold total_layout_size_le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hAutCardEq]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hAutCardPos.le
    linarith
  have hScaledHeightLeSum : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * StatementData.ht x₀) ≤ ∑ a : Fin s,
      (total_layout_size_le S (positiveConjugateOrder w₀ (σ (A a) x₀)) (positiveConjugateNegLogNorm τ₀ (σ (A a) x₀)) +
        total_layout_size_le S (conjugateNormalizedOrder w₀ (1 - σ (A a) x₀)) (conjugateNegLogNorm τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (hHeightLe a).trans_eq (add_zero _).symm |>.trans_eq
          (congrArg _ (hOutsideEstimate _ (hsub (A a)) fun q hq => hOneSubOutside q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hSumLayoutBound : ∑ a : Fin s, total_layout_size_le S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      unitRamificationCorrection (comapPlace h (w₀ q)) (σ (A a) x₀) (Construction6.negLogValuation (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ s * (Nat.card (L ≃ₐ[ℚ] L) *
          (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hLayoutBoundEach a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hAuxEstimate := hOutsideEstimate _ hAux hDetOutside
  have hMainBound : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
      (s * (StatementData.ht x₀ - (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
          (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-Construction6.normalizedOrder (comapPlace (hWeightRelation2 q) (w₀ q)) q
        (Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap (H q (hWeightRelation2 q))) -
        Construction6.nonunitIndicator ζ
            (fun i => σ i x₀) (comapPlace (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (maxIndex : L →+* L))
            (Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap (chosenIndex2 maxIndex))‖) := by
    have hMainBound2 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (s * (StatementData.ht x₀ - (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
            (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * StatementData.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [hMainBound2]
    refine le_trans ?_ (hLayoutDiffBound.trans hLayoutBound)
    rw [hAuxEstimate, sub_zero]
    exact sub_le_sub (sub_le_sub hScaledHeightLeSum hSumLayoutBound) hSmallPrimeLayout
  have hCancelledBound := le_of_mul_le_mul_left hMainBound hAutCardPos
  have hLogTwoLeOne4 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hAutCardNonneg : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := hAutCardPos.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤
        (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have hScaledFirstBound := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have hScaledSecondBound := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have hScaledLogTwoLe := mul_le_mul_of_nonneg_left hLogTwoLeOne4 hsn
    nlinarith
  have hHeightDiffEq : (s : ℝ) * (StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (StatementData.ht x₀ - (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [hHeightDiffEq]
  linarith

end ArithBounds.ProjectiveEstimates.IdealPrimes
