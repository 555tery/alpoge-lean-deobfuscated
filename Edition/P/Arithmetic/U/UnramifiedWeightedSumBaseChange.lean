/- Reading edition
Sums inertia degrees over unramified prime fibers to show that normalized local weight
sums cannot decrease under extensions unramified away from the specified integer.
-/

module
public import P.Arithmetic.L.LocalWeightsAndRadicalReduction
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module
open scoped Classical

private lemma finite_projective_vanishing_order_support {F : Type} [Field F] [NumberField F] (z : F) :
    {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz, projectiveVanishingOrder]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset fun v hWitness => ?_
  have h1 : v.valuation F z ≠ 1 := fun h1 => hWitness (by simp [projectiveVanishingOrder, h1])
  have h0 : v.valuation F z ≠ 0 := by simpa using hz
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

private lemma order_ne_zero_of_weight_ne_zero {F : Type} [Field F] [NumberField F] {m k : ℕ} {x : F}
    {v : HeightOneSpectrum (𝓞 F)} (h : localOrderWeight m k x v ≠ 0) :
    projectiveVanishingOrder v x ≠ 0 ∨ projectiveVanishingOrder v (x - 1728) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold localOrderWeight orderWeight
  simp [hc.1, hc.2]

private lemma finite_support_weight_mul_log_norm {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (localOrderWeight m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
  ((finite_projective_vanishing_order_support x).union (finite_projective_vanishing_order_support (x - 1728))).subset fun _ hWitness =>
    order_ne_zero_of_weight_ne_zero (Nat.cast_ne_zero.mp (left_ne_zero_of_mul hWitness))

private lemma valuation_eq_one_of_weight_ne_zero {F : Type} [Field F] [NumberField F] {m k : ℕ}
    {x : F} {v : HeightOneSpectrum (𝓞 F)} (h : localOrderWeight m k x v ≠ 0) : v.valuation F (m : F) = 1 := by
  by_contra hc
  exact h (by simp [localOrderWeight, hc])

section Extension

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_algebra_map_of_unramified (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : F) :
    w.valuation L (algebraMap F L y) = v.valuation F y := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver L v w y,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]

private lemma local_weight_eq_of_unramified (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m k : ℕ) (x : F) :
    localOrderWeight m k (algebraMap F L x) w = localOrderWeight m k x v := by
  have hWitness := valuation_algebra_map_of_unramified v w hvw he
  have h1728 : algebraMap F L x - 1728 = algebraMap F L (x - 1728) := by rw [map_sub, map_ofNat]
  have hm : ((m : ℕ) : L) = algebraMap F L (m : F) := by simp
  unfold localOrderWeight projectiveVanishingOrder
  rw [h1728, hm, hWitness, hWitness, hWitness]

omit [NumberField F] [NumberField L] in
private lemma bijOn_asIdeal_primesOver (v : HeightOneSpectrum (𝓞 F)) :
    Set.BijOn (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal)
      {w | w.asIdeal.under (𝓞 F) = v.asIdeal} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨fun w hw => ⟨w.isPrime, ⟨(Set.mem_ofPred_eq ▸ hw).symm⟩⟩,
    fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h, fun P hP => ?_⟩
  obtain ⟨hPp, hPl⟩ := hP
  exact ⟨⟨P, hPp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPl.over.symm, rfl⟩

private lemma finite_primesOver2 (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.primesOver (𝓞 L)).Finite := by
  rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot]
  exact Finset.finite_toSet _

private lemma finite_primes_above4 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  have h := bijOn_asIdeal_primesOver (L := L) v
  exact Set.Finite.of_finite_image (h.image_eq ▸ finite_primesOver2 v) h.injOn

private lemma sum_inertiaDeg_eq_finrank2 (v : HeightOneSpectrum (𝓞 F))
    (he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) = finrank F L := by
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := (finite_primesOver2 v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hsum
  have hPointwise : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) =
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
    intro w hw
    rw [he w hw, one_mul]
  rw [finsum_mem_eq_of_bijOn
      (g := fun P : Ideal (𝓞 L) => ((P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) : ℝ))
      _ (bijOn_asIdeal_primesOver v) hPointwise, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Nat.cast_sum,
    hsum]

private lemma weighted_fiber_sum_eq_finrank_mul (m k : ℕ) (x : F)
    (hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hg : localOrderWeight m k x v ≠ 0) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (localOrderWeight m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank F L * ((localOrderWeight m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hm := valuation_eq_one_of_weight_ne_zero hg
  have he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w hw => hunr v w hw hm
  have hPointwise : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (localOrderWeight m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        ((localOrderWeight m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) * (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) := by
    intro w hw
    have hvw : w.asIdeal.under (𝓞 F) = v.asIdeal := hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
    rw [local_weight_eq_of_unramified v w hvw (he w hvw), ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.cast_pow, Real.log_pow]
    ring
  rw [finsum_mem_congr rfl hPointwise, ← mul_finsum_mem, sum_inertiaDeg_eq_finrank2 v he]
  ring

end Extension

theorem weighted_sum_base_change_bound : WeightedSumBaseChangeBound := by
  intro F L _ _ _ _ _ x m k hunr
  set normalizedPairLimit : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => (localOrderWeight m k x v : ℝ) * log (Ideal.absNorm v.asIdeal) with hMem44
  set transferCost2 : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => (localOrderWeight m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) with hTermDef
  have hsF : (Function.support normalizedPairLimit).Finite := finite_support_weight_mul_log_norm m k x
  have hsL : (Function.support transferCost2).Finite := finite_support_weight_mul_log_norm m k (algebraMap F L x)
  have hTermNonneg25 : ∀ w, 0 ≤ transferCost2 w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hdisj : (Function.support normalizedPairLimit).PairwiseDisjoint
      fun v => {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal} := by
    intro v₁ _ v₂ _ hNonzero
    refine Set.disjoint_left.mpr fun w h₁ h₂ => hNonzero (HeightOneSpectrum.ext ?_)
    have e₁ : w.asIdeal.under (𝓞 F) = v₁.asIdeal := h₁
    have e₂ : w.asIdeal.under (𝓞 F) = v₂.asIdeal := h₂
    exact e₁.symm.trans e₂
  have key : (finrank F L : ℝ) * ∑ᶠ v, normalizedPairLimit v ≤ ∑ᶠ w, transferCost2 w := by
    calc (finrank F L : ℝ) * ∑ᶠ v, normalizedPairLimit v = ∑ᶠ v ∈ Function.support normalizedPairLimit,
        (finrank F L : ℝ) * normalizedPairLimit v := by
          rw [← finsum_mem_support, mul_finsum_mem]
      _ = ∑ᶠ v ∈ Function.support normalizedPairLimit, ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, transferCost2 w := by
          refine finsum_mem_congr rfl fun v hWitness => (weighted_fiber_sum_eq_finrank_mul m k x hunr v ?_).symm
          exact fun h => hWitness (by simp [hMem44, h])
      _ = ∑ᶠ w ∈ ⋃ v ∈ Function.support normalizedPairLimit, {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, transferCost2 w :=
          (finsum_mem_biUnion hdisj hsF fun v _ => finite_primes_above4 v).symm
      _ ≤ ∑ᶠ w, transferCost2 w := by
          rw [finsum_mem_def]
          exact finsum_le_finsum (hsL.subset fun w hw => (Set.indicator_apply_ne_zero.mp hw).2) hsL
            (Set.indicator_le_self' fun w _ => hTermNonneg25 w)
  have hd : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hFAux3 : (0 : ℝ) < finrank F L := by exact_mod_cast Module.finrank_pos
  rw [hd, div_le_div_iff₀ hF (mul_pos hF hFAux3)]
  calc (∑ᶠ v, normalizedPairLimit v) * (finrank ℚ F * finrank F L) = (finrank F L * ∑ᶠ v, normalizedPairLimit v) * finrank ℚ F := by ring
    _ ≤ (∑ᶠ w, transferCost2 w) * finrank ℚ F := mul_le_mul_of_nonneg_right key hF.le

end ArithmeticCore.ExtendedVars.RationalPlaces
