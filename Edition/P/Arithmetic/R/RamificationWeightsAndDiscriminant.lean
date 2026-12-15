/- Reading edition
Combines prime ideal divisibility in the different with orbit counting to bound averaged
ramification weights by the logarithmic radical and normalized logarithmic discriminant.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

section Lemmas
variable {F : Type} [Field F] [NumberField F]

theorem valuation_algebra_map_lt_one_iff_mem (P : pairConsistencyIndicator F) (r : 𝓞 F) :
    P.valuation F (algebraMap (𝓞 F) F r) < 1 ↔ r ∈ P.asIdeal := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]

theorem eq_of_valuation_lt_one_iff {P P' : pairConsistencyIndicator F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  apply HeightOneSpectrum.ext
  ext r
  rw [← valuation_algebra_map_lt_one_iff_mem, ← valuation_algebra_map_lt_one_iff_mem, h]

theorem nat_cast_mem_of_valuation_lt_one (P : pairConsistencyIndicator F) (q : ℕ) (h : P.valuation F (q : F) < 1) :
    (q : 𝓞 F) ∈ P.asIdeal := by
  rw [← valuation_algebra_map_lt_one_iff_mem, map_natCast]
  exact h

theorem valuation_nat_cast_eq_exp_neg_ord (P : pairConsistencyIndicator F) (q : ℕ) (hq : q ≠ 0) :
    P.valuation F (q : F) = WithZero.exp (-ord2 P (q : F)) := by
  unfold ord2
  rw [neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq)

theorem ord_nat_cast_nonneg (P : pairConsistencyIndicator F) (q : ℕ) (hq : q ≠ 0) : 0 ≤ ord2 P (q : F) := by
  have h1 : P.valuation F (q : F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one P _
  rw [valuation_nat_cast_eq_exp_neg_ord P q hq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega

theorem one_le_ord_nat_cast_of_mem (P : pairConsistencyIndicator F) (q : ℕ) (hq : q ≠ 0) (hmem : (q : 𝓞 F) ∈ P.asIdeal) :
    1 ≤ ord2 P (q : F) := by
  have h1 : P.valuation F (q : F) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, valuation_algebra_map_lt_one_iff_mem]
    exact hmem
  rw [valuation_nat_cast_eq_exp_neg_ord P q hq, ← WithZero.exp_zero] at h1
  have h2 : ¬ (0 : ℤ) ≤ -ord2 P (q : F) := fun h => (not_le.mpr h1) (WithZero.exp_le_exp.mpr h)
  omega

theorem as_ideal_pow_ord_dvd_span_nat_cast (P : pairConsistencyIndicator F) (q : ℕ) (hq : q ≠ 0) :
    P.asIdeal ^ (ord2 P (q : F)).toNat ∣ Ideal.span {(q : 𝓞 F)} := by
  have hWitness : P.valuation F (q : F) = P.intValuation (q : 𝓞 F) := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← hWitness, valuation_nat_cast_eq_exp_neg_ord P q hq,
    Int.toNat_of_nonneg (ord_nat_cast_nonneg P q hq)]

theorem as_ideal_pow_ord_sub_one_dvd_different (P : pairConsistencyIndicator F) (q : ℕ) (hq : q.Prime) :
    P.asIdeal ^ ((ord2 P (q : F)).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  haveI : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(q : ℤ)}) P.asIdeal _
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact as_ideal_pow_ord_dvd_span_nat_cast P q hq.ne_zero

theorem is_coprime_as_ideal_pow_of_ne2 {P P' : pairConsistencyIndicator F} (h : P ≠ P') (a b : ℕ) :
    IsCoprime (P.asIdeal ^ a) (P'.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne P.isMaximal P'.isMaximal fun h' => h (HeightOneSpectrum.ext h'))).pow

theorem prime_eq_of_mem_as_ideal {P : pairConsistencyIndicator F} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqMemIdeal : (q : 𝓞 F) ∈ P.asIdeal) (hrMemIdeal : (r : 𝓞 F) ∈ P.asIdeal) : q = r := by
  by_contra hNonzero
  obtain ⟨u, v, huv⟩ :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hr).mpr hNonzero)).map (Int.castRingHom (𝓞 F))
  apply P.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left u hqMemIdeal) (P.asIdeal.mul_mem_left v hrMemIdeal)

theorem finite_valuation_ne_one8 {y : F} (hy : y ≠ 0) : {v : pairConsistencyIndicator F | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hunit : ∀ (v : pairConsistencyIndicator F) (r : 𝓞 F), r ∉ v.asIdeal → v.valuation F (algebraMap (𝓞 F) F r) = 1 := by
    intro v r hr
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one v r)
      (not_lt.mp fun h => hr ((HeightOneSpectrum.intValuation_lt_one_iff_mem v r).mp h))
  refine ((Ideal.finite_factors (I := Ideal.span {a}) ?_).union
    (Ideal.finite_factors (I := Ideal.span {b}) ?_)).subset ?_
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · intro v hWitness
    simp only [Set.mem_setOf_eq, Set.mem_union, Ideal.dvd_span_singleton] at hWitness ⊢
    by_contra hc
    push_neg at hc
    exact hWitness (by rw [map_div₀, hunit v a hc.1, hunit v b hc.2, div_one])

theorem sum_log_norm_nonunit_le_finsum {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (U : Finset (pairConsistencyIndicator F)) :
    ∑ v ∈ U, (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ∑ᶠ (v : pairConsistencyIndicator F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hfin : {v : pairConsistencyIndicator F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    rw [Set.setOf_or]
    exact (finite_valuation_ne_one8 hx0).union (finite_valuation_ne_one8 (sub_ne_zero.mpr hx1))
  rw [show (∑ᶠ (v : pairConsistencyIndicator F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ v ∈ {v : pairConsistencyIndicator F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal) from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => Real.log_natCast_nonneg _
  intro v hWitness
  rw [Set.Finite.mem_toFinset]
  exact (Finset.mem_filter.mp hWitness).2

theorem sum_mul_log_norm_le_log_abs_discr2 {ι : Type} (T : Finset ι) (Q : ι → pairConsistencyIndicator F) (k : ι → ℕ)
    (hdvd : (∏ a ∈ T, (Q a).asIdeal ^ k a) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal) ≤ Real.log |(discr F : ℝ)| := by
  have hpos : ∀ a, 0 < Ideal.absNorm (Q a).asIdeal := fun a =>
    Nat.pos_of_ne_zero fun h => (Q a).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  have hNormProdPos : (0 : ℝ) < ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun a _ => pow_pos (hpos a) _)
  calc ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal)
      = Real.log ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Nat.cast_pow, Real.log_pow]
        · intro a _
          exact_mod_cast (pow_pos (hpos a) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) := Real.log_le_log hNormProdPos (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

def localRamificationWeight (x : F) (q : ℕ) (P : pairConsistencyIndicator F) : ℝ :=
  if P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1 then 1 - 1 / (ord2 P (q : F) : ℝ) else 1

theorem local_ramification_weight_mul_ord (x : F) (q : ℕ) (P : pairConsistencyIndicator F) (he : 1 ≤ ord2 P (q : F)) :
    localRamificationWeight x q P * (ord2 P (q : F) : ℝ) =
      (((ord2 P (q : F)).toNat - 1 : ℕ) : ℝ) +
        if P.valuation F x ≠ 1 ∨ P.valuation F (x - 1) ≠ 1 then 1 else 0 := by
  have hEstimate20 := Int.toNat_of_nonneg (show 0 ≤ ord2 P (q : F) by omega)
  have hcast : (((ord2 P (q : F)).toNat - 1 : ℕ) : ℝ) = (ord2 P (q : F) : ℝ) - 1 := by
    have h1 : 1 ≤ (ord2 P (q : F)).toNat := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    congr 1
    exact_mod_cast hEstimate20
  have hNonzero : (ord2 P (q : F) : ℝ) ≠ 0 := by exact_mod_cast (show ord2 P (q : F) ≠ 0 by omega)
  rw [hcast, localRamificationWeight]
  by_cases h : P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1
  · rw [if_pos h, if_neg (by tauto), sub_mul, one_div, inv_mul_cancel₀ hNonzero]
    ring
  · rw [if_neg h, if_pos (by tauto)]
    ring

end Lemmas

theorem ramified_prime_sum_bound : RadicalDiscriminantBoundOfPrimeCount := by
  intro baseField L F _ _ _ _ _ σ w x P S hw hx0 hx1 hP
  classical
  have hn : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hN : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := Nat.cast_pos.mpr Nat.card_pos
  have hqMemIdeal2 : ∀ (q : Nat.Primes) (g : L ≃ₐ[ℚ] L), ((q : ℕ) : 𝓞 F) ∈ (P q g).asIdeal := by
    intro q g
    apply nat_cast_mem_of_valuation_lt_one
    rw [hP q g, map_natCast σ, map_natCast g, ← map_natCast (algebraMap (𝓞 L) L),
      valuation_algebra_map_lt_one_iff_mem]
    exact (hw q).2
  have step : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, localRamificationWeight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
          Module.finrank ℚ F =
        Nat.card (L ≃ₐ[ℚ] L) * ∑ b ∈ Finset.univ.image (P q),
          localRamificationWeight x (q : ℕ) b * (ord2 b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    intro q
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_comp (fun b => localRamificationWeight x (q : ℕ) b * Real.log ((q : ℕ) : ℝ)) (P q),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hcard : (Nat.card {g : L ≃ₐ[ℚ] L //
        ∀ y : F, (P q g₀).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1} : ℝ) =
        ((Finset.univ.filter fun g => P q g = P q g₀).card : ℝ) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => P q g = P q g₀) fun g =>
          ⟨fun h => eq_of_valuation_lt_one_iff fun y => (hP q g y).trans (h y).symm,
            fun h => by rw [← h]; exact hP q g⟩),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have key := baseField L F σ (w q) q (P q g₀) (hw q) (hqMemIdeal2 q g₀)
    rw [nsmul_eq_mul, ← hcard]
    linear_combination localRamificationWeight x (q : ℕ) (P q g₀) * key
  set T := S.sigma fun q => Finset.univ.image (P q) with hT
  have hPrimeMemIdeal : ∀ a ∈ T, ((a.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by
    intro a ha
    obtain ⟨-, hb⟩ := Finset.mem_sigma.mp ha
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hb
    rw [← hg]
    exact hqMemIdeal2 a.1 g
  have hinj : ∀ a ∈ T, ∀ b ∈ T, a.2 = b.2 → a = b := by
    intro a ha b hb h
    have hb' : ((b.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by rw [h]; exact hPrimeMemIdeal b hb
    exact Sigma.ext (Subtype.ext (prime_eq_of_mem_as_ideal a.1.2 b.1.2 (hPrimeMemIdeal a ha) hb')) (heq_of_eq h)
  have hA := sum_mul_log_norm_le_log_abs_discr2 T (fun a => a.2) (fun a => (ord2 a.2 ((a.1 : ℕ) : F)).toNat - 1)
    (Finset.prod_dvd_of_coprime
      (fun a ha b hb hab => is_coprime_as_ideal_pow_of_ne2 (fun h => hab (hinj a ha b hb h)) _ _)
      fun a _ => as_ideal_pow_ord_sub_one_dvd_different a.2 a.1 a.1.2)
  have hB : ∑ a ∈ T, (if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm a.2.asIdeal) else 0) ≤
      ∑ᶠ (v : pairConsistencyIndicator F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ v ∈ T.image (fun a => a.2), (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
            Real.log (Ideal.absNorm v.asIdeal) else 0) :=
          (Finset.sum_image (s := T) (g := fun a => a.2) fun a ha b hb h => hinj a ha b hb h).symm
      _ ≤ _ := sum_log_norm_nonunit_le_finsum hx0 hx1 _
  have hsum : ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
      localRamificationWeight x (q : ℕ) b * (ord2 b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) ≤
      Real.log |(discr F : ℝ)| + ∑ᶠ (v : pairConsistencyIndicator F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ a ∈ T, localRamificationWeight x (a.1 : ℕ) a.2 * (ord2 a.2 ((a.1 : ℕ) : F) : ℝ) *
            Real.log (Ideal.absNorm a.2.asIdeal) :=
          (Finset.sum_sigma S (fun q => Finset.univ.image (P q)) fun a =>
            localRamificationWeight x (a.1 : ℕ) a.2 * (ord2 a.2 ((a.1 : ℕ) : F) : ℝ) *
              Real.log (Ideal.absNorm a.2.asIdeal)).symm
      _ = ∑ a ∈ T, ((((ord2 a.2 ((a.1 : ℕ) : F)).toNat - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm a.2.asIdeal) +
            if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
              Real.log (Ideal.absNorm a.2.asIdeal) else 0) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [local_ramification_weight_mul_ord x _ _ (one_le_ord_nat_cast_of_mem _ _ a.1.2.ne_zero (hPrimeMemIdeal a ha))]
          split_ifs <;> ring
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add hA hB
  have imported_bound_spec : (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, localRamificationWeight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
        Module.finrank ℚ F =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
        localRamificationWeight x (q : ℕ) b * (ord2 b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => step q
  show (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, localRamificationWeight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) /
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≤ StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
  rw [StatementData.logarithmicRadical2, ← add_div, div_le_div_iff₀ hN hn, imported_bound_spec, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le

end ArithmeticCore.UniformSelection.PolyNorms
