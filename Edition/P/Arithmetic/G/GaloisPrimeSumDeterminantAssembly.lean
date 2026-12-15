/- Reading edition
Defines weighted sums over primes and Galois automorphisms, proves their linearity and
monotonicity, and combines local and archimedean determinant estimates with averaged place
sums to assemble the determinant inputs statement.
-/

module
public import P.Arithmetic.P.PlaceValuationToolkit

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain Unramified3

namespace DeterminantAssembly

section NumberFieldEstimates
variable {L : Type} [Field L] [NumberField L]

def total_layout_size_le (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem place_sum_add2 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    total_layout_size_le S (f + g) (f' + g') = total_layout_size_le S f f' + total_layout_size_le S g g' := by
  simp only [total_layout_size_le, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem place_sum_sub (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    total_layout_size_le S (f - g) (f' - g') = total_layout_size_le S f f' - total_layout_size_le S g g' := by
  simp only [total_layout_size_le, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem place_sum_finset_sum (S : Finset Nat.Primes) {ι : Type} (t : Finset ι) (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : total_layout_size_le S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t, total_layout_size_le S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [total_layout_size_le]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, place_sum_add2, ih]

theorem place_sum_mono (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ} {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : total_layout_size_le S f f' ≤ total_layout_size_le S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _)) (Finset.sum_le_sum fun h _ => hf' h)

def finiteValuation (w : Nat.Primes → pairConsistencyIndicator L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q h => normalizedValue2 (w q) q (h y)

def positiveFiniteValuation (w : Nat.Primes → pairConsistencyIndicator L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q h => max (normalizedValue2 (w q) q (h y)) 0

def archimedeanValuation (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def positiveArchimedeanValuation (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem averaged_place_sum_mul_card_eq_place_sum (w : Nat.Primes → pairConsistencyIndicator L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (normalizedValue2 (w q) q (h y)) = 0) :
    galoisLocalAverage w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      total_layout_size_le S (fun q h => φ (normalizedValue2 (w q) q (h y))) (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold galoisLocalAverage total_layout_size_le
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra hQMem21
  exact hq (by simp [hS q hQMem21])

end NumberFieldEstimates

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def finiteDeterminantContribution (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d) (W : pairConsistencyIndicator L) (q : ℕ)
    (P : Fin d → pairConsistencyIndicator F) : ℝ :=
  ∑ a, (localContribution (normalizedValue2 W q) (σ (A a) x₀) - localRamificationWeight2 W (σ (A a) x₀) (ord2 (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + normalizedValue2 W q (d.factorial : L)) + 1 else 0) -
    normalizedValue2 W q (Matrix.of fun a => inducedMap (A a)).det

theorem le_finite_determinant_contribution_comap (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d) {w : pairConsistencyIndicator L}
    {q : ℕ} (hw : Over w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → pairConsistencyIndicator F) :
    ∑ a, (max (normalizedValue2 w q (h (σ (A a) x₀))) 0 + normalizedValue2 w q (h (1 - σ (A a) x₀))) -
        ∑ a, localRamificationWeight2 (comapAut h w) (σ (A a) x₀) (ord2 (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + normalizedValue2 w q (d.factorial : L)) + 1 else 0) -
        normalizedValue2 w q (h (Matrix.of fun a => inducedMap (A a)).det) ≤
      finiteDeterminantContribution σ x₀ inducedMap A (comapAut h w) q P := by
  have hValuationLe3 : ∀ y : L, max (normalizedValue2 w q (h y)) 0 + normalizedValue2 w q (h (1 - y)) ≤ localContribution (normalizedValue2 (comapAut h w) q) y := by
    intro y
    have := adic_local_contribution_lower_bound (over_comap_aut h hw) y
    rwa [normalized_ord_comap_aut, normalized_ord_comap_aut] at this
  have hsum : ∑ a, (max (normalizedValue2 w q (h (σ (A a) x₀))) 0 + normalizedValue2 w q (h (1 - σ (A a) x₀))) -
      ∑ a, localRamificationWeight2 (comapAut h w) (σ (A a) x₀) (ord2 (P (A a)) (q : F)).toNat ≤
      ∑ a, (localContribution (normalizedValue2 (comapAut h w) q) (σ (A a) x₀) -
        localRamificationWeight2 (comapAut h w) (σ (A a) x₀) (ord2 (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [hValuationLe3 (σ (A a) x₀)]
  unfold finiteDeterminantContribution
  simp only [normalized_ord_comap_aut, map_natCast]
  linarith

def archimedeanDeterminantContribution (x : Fin d → L) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, localContribution (fun y => -Real.log ‖φ y‖) (x (A a)) - s * (Real.log 2 - Real.log (d.factorial : ℝ)) +
    Real.log ‖φ (Matrix.of fun a => inducedMap (A a)).det‖

theorem le_archimedean_determinant_contribution (x : Fin d → L) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ) (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ (h (Matrix.of fun a => inducedMap (A a)).det)‖ ≤
      archimedeanDeterminantContribution x inducedMap A (τ.comp (h : L →+* L)) := by
  have hValuationLe3 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖ - Real.log 2 ≤
      localContribution (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖) (x (A a)) :=
    fun a => archimedean_local_contribution_lower_bound (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hValuationLe3 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold archimedeanDeterminantContribution
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => inducedMap (A a)).det‖ = ‖τ (h (Matrix.of fun a => inducedMap (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem unit_ramification_correction_eq_of_embedding (τ : F →ₐ[ℚ] L) {P : pairConsistencyIndicator F} {W : pairConsistencyIndicator L} (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    localRamificationWeight2 W (τ x₀) (ord2 P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (ord2 P (q : F) : ℝ) else 1 := by
  have e1 := valuation_eq_one_iff_of_restriction hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact valuation_eq_one_iff_of_restriction hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((ord2 P (q : F)).toNat : ℕ) : ℝ) = (ord2 P (q : F) : ℝ) := by
    have h0 : ((ord2 P (q : F)).toNat : ℤ) = ord2 P (q : F) :=
      Int.toNat_of_nonneg (ord_nonneg_of_valuation_le_one (valuation_nat_cast_le_one P q))
    exact_mod_cast h0
  unfold localRamificationWeight2
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem small_prime_log_error_sum_le (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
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
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G := mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have hSmallPrimeSumLe : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const, nsmul_eq_mul]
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
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum hTermLe2
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end DeterminantAssembly

open DeterminantAssembly in
theorem determinant_inputs_imply : HeightDescentOfLocalBounds := by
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
  choose w₀ hw₀ using fun q : Nat.Primes => exists_over_prime (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    exists_range_eq_approxClosure ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔ (comapAut h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, valuation_comap_aut2]
    rfl
  choose H liesOverPlace hErrorBound using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    local_orbit_determinant_inequality hRestriction hFI hIP hRpowLe hL σ x₀ ζ inducedMap A hgen hAux hDLeAutCard (over_comap_aut h (hw₀ q)) (P q h) (hPc q h)
  choose hWeightRelation2 _ hCoprimeBound using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => finiteDeterminantContribution σ x₀ inducedMap A (comapAut h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose sigmaImage hSigmaBound5 hTermLe using fun h : L ≃ₐ[ℚ] L =>
    exists_orbit_det_log_norm_lower_bound hL ζ (fun i => σ i x₀) inducedMap A hgen.ne hAux (τ₀.comp (h : L →+* L))
  obtain ⟨maxIndex, -, hMaxImage⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => archimedeanDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (h : L →+* L))) Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → OrbitIndex d | jacobian5 ζ (fun i => σ i x₀) inducedMap J ≠ 0},
      primeSupport2 (jacobian5 ζ (fun i => σ i x₀) inducedMap J)) ∪
      (⋃ b ∈ {b : OrbitIndex d | b.base_proof ζ (fun i => σ i x₀) ≠ 0}, primeSupport2 (b.base_proof ζ (fun i => σ i x₀))) ∪
      (primeSupport2 (Matrix.of fun a => inducedMap (A a)).det ∪ primeSupport2 ((d.factorial : ℕ) : L)) ∪
      ⋃ i, (primeSupport2 (σ i x₀) ∪ primeSupport2 (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J hIndexJ => finite_prime_support hIndexJ).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => finite_prime_support hb)).union
      ((finite_prime_support hAux).union (finite_prime_support hfac))).union
      (Set.finite_iUnion fun i => (finite_prime_support (hgen.ne i).1).union (finite_prime_support (hsub i)))
  set S := hfin.toFinset with hS
  have hDetUnram : ∀ q ∉ S, ∀ J, jacobian5 ζ (fun i => σ i x₀) inducedMap J ≠ 0 → q ∉ primeSupport2 (jacobian5 ζ (fun i => σ i x₀) inducedMap J) :=
    fun q hq J hIndexJ hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) hIndexJ hb)))))
  have hBaseUnram : ∀ q ∉ S, ∀ b : OrbitIndex d, b.base_proof ζ (fun i => σ i x₀) ≠ 0 → q ∉ primeSupport2 (b.base_proof ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have hDetOutside : ∀ q ∉ S, q ∉ primeSupport2 (Matrix.of fun a => inducedMap (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have hFactorialOutside : ∀ q ∉ S, q ∉ primeSupport2 ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have hConjugatesOutside : ∀ q ∉ S, ∀ i, q ∉ primeSupport2 (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have hOneSubOutside : ∀ q ∉ S, ∀ i, q ∉ primeSupport2 (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have hValZero : ∀ y : L, (∀ q ∉ S, q ∉ primeSupport2 y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, normalizedValue2 (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← normalized_ord_comap_aut]
    exact normalized_ord_eq_zero_of_not_mem_support (over_comap_aut h (hw₀ q)) (hy q hq)
  refine ⟨fun q => comapAut (hWeightRelation2 q) (w₀ q), fun q => H q (hWeightRelation2 q), τ₀.comp (maxIndex : L →+* L), sigmaImage maxIndex,
    fun q => ⟨over_comap_aut _ (hw₀ q), liesOverPlace q (hWeightRelation2 q)⟩, (hSigmaBound5 maxIndex).1, (hSigmaBound5 maxIndex).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-normalizedValue2 (comapAut (hWeightRelation2 q) (w₀ q)) q (jacobian5 ζ (fun i => σ i x₀) inducedMap (H q (hWeightRelation2 q))) -
        nonunitBaseIndicator ζ (fun i => σ i x₀) (comapAut (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q))) * Real.log (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra hQMem21
    apply hq
    have hIndexJ := (liesOverPlace q (hWeightRelation2 q)).1
    have hO := over_comap_aut (hWeightRelation2 q) (hw₀ q)
    have h1 := normalized_ord_eq_zero_of_not_mem_support hO (hDetUnram q hQMem21 _ hIndexJ)
    have h2 : nonunitBaseIndicator ζ (fun i => σ i x₀) (comapAut (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q)) = 0 := by
      unfold nonunitBaseIndicator
      have hValOne : ∀ a, (comapAut (hWeightRelation2 q) (w₀ q)).valuation L ((H q (hWeightRelation2 q) a).base_proof ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra hWitness
          exact hBaseUnram q hQMem21 _ (orbit_base_ne_zero_of_det_ne_zero hIndexJ a) ⟨_, hO, hWitness⟩
      simp only [hValOne, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hAutCardEq : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have hLayoutBound : total_layout_size_le S (fun q h => finiteDeterminantContribution σ x₀ inducedMap A (comapAut h (w₀ q)) q (P q h))
      (fun h => archimedeanDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-normalizedValue2 (comapAut (hWeightRelation2 q) (w₀ q)) q
        (jacobian5 ζ (fun i => σ i x₀) inducedMap (H q (hWeightRelation2 q))) -
        nonunitBaseIndicator ζ (fun i => σ i x₀) (comapAut (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q))) * Real.log (q : ℕ) +
        Real.log ‖(τ₀.comp (maxIndex : L →+* L)) (jacobian5 ζ (fun i => σ i x₀) inducedMap (sigmaImage maxIndex))‖) := by
    unfold total_layout_size_le
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, finiteDeterminantContribution σ x₀ inducedMap A (comapAut h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * finiteDeterminantContribution σ x₀ inducedMap A (comapAut (hWeightRelation2 q) (w₀ q)) q (P q (hWeightRelation2 q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, finiteDeterminantContribution σ x₀ inducedMap A (comapAut (hWeightRelation2 q) (w₀ q)) q (P q (hWeightRelation2 q)) :=
              Finset.sum_le_sum fun h _ => hCoprimeBound q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hLogBound28 := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * finiteDeterminantContribution σ x₀ inducedMap A (comapAut (hWeightRelation2 q) (w₀ q)) q (P q (hWeightRelation2 q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 hLogBound28
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hErrorBound q (hWeightRelation2 q)) hLogBound28) hAutCardPos.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, archimedeanDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (maxIndex : L →+* L)) :=
            Finset.sum_le_sum fun h _ => hMaxImage h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * archimedeanDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (maxIndex : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hTermLe maxIndex) hAutCardPos.le
  have hLayoutDiffBound : total_layout_size_le S ((∑ a, (positiveFiniteValuation w₀ (σ (A a) x₀) + finiteValuation w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        localRamificationWeight2 (comapAut h (w₀ q)) (σ (A a) x₀) (ord2 (P q h (A a)) ((q : ℕ) : F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + normalizedValue2 (w₀ q) q (d.factorial : L)) + 1 else 0) -
      finiteValuation w₀ (Matrix.of fun a => inducedMap (A a)).det)
      ((∑ a, (positiveArchimedeanValuation τ₀ (σ (A a) x₀) + archimedeanValuation τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - archimedeanValuation τ₀ (Matrix.of fun a => inducedMap (A a)).det) ≤
      total_layout_size_le S (fun q h => finiteDeterminantContribution σ x₀ inducedMap A (comapAut h (w₀ q)) q (P q h))
        (fun h => archimedeanDeterminantContribution (fun i => σ i x₀) inducedMap A (τ₀.comp (h : L →+* L))) := by
    refine place_sum_mono S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, positiveFiniteValuation, finiteValuation]
      exact le_finite_determinant_contribution_comap σ x₀ inducedMap A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, positiveArchimedeanValuation, archimedeanValuation, Finset.sum_const_zero,
        sub_zero]
      exact le_archimedean_determinant_contribution (fun i => σ i x₀) inducedMap A τ₀ h
  rw [place_sum_sub, place_sum_sub, place_sum_sub, place_sum_finset_sum, place_sum_finset_sum] at hLayoutDiffBound
  simp only [place_sum_add2] at hLayoutDiffBound
  have hHtLe : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * StatementData.ht x₀ ≤ total_layout_size_le S (positiveFiniteValuation w₀ (σ (A a) x₀)) (positiveArchimedeanValuation τ₀ (σ (A a) x₀)) := by
    intro a
    have e := averaged_place_sum_mul_card_eq_place_sum w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [hValZero _ (fun q hq => hConjugatesOutside q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * galoisLocalAverage w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (hLogNonneg hTrans L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) hAutCardPos.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have hLayoutZero : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ primeSupport2 y) → total_layout_size_le S (finiteValuation w₀ y) (archimedeanValuation τ₀ y) = 0 := by
    intro y hy hyS
    have e := averaged_place_sum_mul_card_eq_place_sum w₀ τ₀ id y S (fun q hq h => by simp [hValZero _ hyS q hq h])
    rw [hAAux L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have hLayoutBoundEach : ∀ a, total_layout_size_le S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      localRamificationWeight2 (comapAut h (w₀ q)) (σ (A a) x₀) (ord2 (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := hA hTrans L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1 (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ hAutCardPos, hd] at e
    have he : total_layout_size_le S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        localRamificationWeight2 (comapAut h (w₀ q)) (σ (A a) x₀) (ord2 (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) =
        ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L, (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) = 1
          then 1 - 1 / (ord2 (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) * Real.log (q : ℕ) := by
      unfold total_layout_size_le
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [unit_ramification_correction_eq_of_embedding (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have hLogFactorial : ∑ q ∈ S, normalizedValue2 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) = Real.log (d.factorial : ℝ) := by
    have e := hLayoutZero _ hfac hFactorialOutside
    unfold total_layout_size_le finiteValuation archimedeanValuation at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hAutCardEq] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (∑ q ∈ S, normalizedValue2 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) -
        Real.log (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left hAutCardPos.ne']
  have hSmallPrimeLayout : total_layout_size_le S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + normalizedValue2 (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2) := by
    have hc := small_prime_log_error_sum_le S (Nat.card (L ≃ₐ[ℚ] L)) s (fun q => normalizedValue2 (w₀ q) q (d.factorial : L))
      (fun q => normalized_ord_nonneg_of_valuation_le_one (hw₀ q) (valuation_nat_cast_le_one _ _))
    rw [hLogFactorial] at hc
    unfold total_layout_size_le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hAutCardEq]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hAutCardPos.le
    linarith
  have hScaledHeightLeSum : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * StatementData.ht x₀) ≤ ∑ a : Fin s,
      (total_layout_size_le S (positiveFiniteValuation w₀ (σ (A a) x₀)) (positiveArchimedeanValuation τ₀ (σ (A a) x₀)) +
        total_layout_size_le S (finiteValuation w₀ (1 - σ (A a) x₀)) (archimedeanValuation τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (hHtLe a).trans_eq (add_zero _).symm |>.trans_eq (congrArg _ (hLayoutZero _ (hsub (A a)) fun q hq => hOneSubOutside q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hSumLayoutBound : ∑ a : Fin s, total_layout_size_le S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      localRamificationWeight2 (comapAut h (w₀ q)) (σ (A a) x₀) (ord2 (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) ≤
      s * (Nat.card (L ≃ₐ[ℚ] L) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hLayoutBoundEach a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hHeightBound := hLayoutZero _ hAux hDetOutside
  have hMainIneq : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (s * (StatementData.ht x₀ - (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) -
      ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-normalizedValue2 (comapAut (hWeightRelation2 q) (w₀ q)) q
        (jacobian5 ζ (fun i => σ i x₀) inducedMap (H q (hWeightRelation2 q))) -
        nonunitBaseIndicator ζ (fun i => σ i x₀) (comapAut (hWeightRelation2 q) (w₀ q)) (H q (hWeightRelation2 q))) * Real.log (q : ℕ) +
        Real.log ‖(τ₀.comp (maxIndex : L →+* L)) (jacobian5 ζ (fun i => σ i x₀) inducedMap (sigmaImage maxIndex))‖) := by
    have hMainIneq2 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (s * (StatementData.ht x₀ - (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) -
        ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * StatementData.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [hMainIneq2]
    refine le_trans ?_ (hLayoutDiffBound.trans hLayoutBound)
    rw [hHeightBound, sub_zero]
    exact sub_le_sub (sub_le_sub hScaledHeightLeSum hSumLayoutBound) hSmallPrimeLayout
  have hCancelledBound := le_of_mul_le_mul_left hMainIneq hAutCardPos
  have hLogTwoLeOne4 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hAutCardNonneg : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := hAutCardPos.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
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

end ArithmeticCore.UniformSelection.PolyNorms
