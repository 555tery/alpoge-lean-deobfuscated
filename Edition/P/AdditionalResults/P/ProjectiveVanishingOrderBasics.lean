/- Reading edition
Establishes basic properties of the order of x at a finite prime, including
multiplicativity, behavior of x − 1, orders of integers and the absolute value as a norm
power.
-/

module
public import P.AdditionalResults.P.PlaceSetsForJInvariantHeights

@[expose] public section

namespace NumberFieldHeights

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

variable (v : HeightOneSpectrum (𝓞 F))

theorem vanishingOrder_zero : projectiveVanishingOrder v (0 : F) = 0 := by
  simp [projectiveVanishingOrder]

theorem vanishingOrder_ne_zero_iff {x : F} (hx : x ≠ 0) : projectiveVanishingOrder v x ≠ 0 ↔ v.valuation F x ≠ 1 := by
  have hWitness : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold projectiveVanishingOrder
  rw [ne_eq, neg_eq_zero, not_iff_not]
  constructor
  · intro h
    rw [← WithZero.exp_log hWitness, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

theorem projectiveVanishingOrder_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y := by
  unfold projectiveVanishingOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

theorem vanishingOrder_natCast_of_dvd_pow {n m k : ℕ} (hn : (n : 𝓞 F) ∉ v.asIdeal) (hm : m ∣ n ^ k) :
    projectiveVanishingOrder v (m : F) = 0 := by
  have hm' : (m : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hdvd : (m : 𝓞 F) ∣ (n : 𝓞 F) ^ k := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast hm
    exact hn (v.isPrime.mem_of_pow_mem k (Ideal.mem_of_dvd _ hdvd h))
  unfold projectiveVanishingOrder
  rw [← map_natCast (algebraMap (𝓞 F) F) m, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hm', WithZero.log_one, neg_zero]

theorem one_le_vanishingOrder_natCast {n : ℕ} (hnNonneg : n ≠ 0) (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ projectiveVanishingOrder v (n : F) := by
  have hZeroAux2 : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hnNonneg
  have hlt : v.intValuation (n : 𝓞 F) < 1 := (v.intValuation_lt_one_iff_mem _).2 hn
  have hNonzero : v.intValuation (n : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hZeroAux2
  have hlog : WithZero.log (v.intValuation (n : 𝓞 F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp hNonzero).2 (by rwa [WithZero.exp_zero])
  unfold projectiveVanishingOrder
  rw [← map_natCast (algebraMap (𝓞 F) F) n, HeightOneSpectrum.valuation_of_algebraMap]
  omega

theorem vanishingOrder_sub_one_of_neg {x : F} (hx : projectiveVanishingOrder v x < 0) : projectiveVanishingOrder v (x -
    1) = projectiveVanishingOrder v x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [projectiveVanishingOrder] at hx
  have hWitness : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hgt : 1 < v.valuation F x := by
    have h0 : (0 : ℤ) < WithZero.log (v.valuation F x) := by
      unfold projectiveVanishingOrder at hx
      omega
    simpa using (WithZero.lt_log_iff_exp_lt hWitness).1 h0
  unfold projectiveVanishingOrder
  rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]

theorem vanishingOrder_sub_one_of_pos {x : F} (hx : 0 < projectiveVanishingOrder v x) : projectiveVanishingOrder v (x - 1) = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [projectiveVanishingOrder] at hx
  have hWitness : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hlt : v.valuation F x < 1 := by
    have h0 : WithZero.log (v.valuation F x) < (0 : ℤ) := by
      unfold projectiveVanishingOrder at hx
      omega
    simpa using (WithZero.log_lt_iff_lt_exp hWitness).1 h0
  unfold projectiveVanishingOrder
  rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one, WithZero.log_one,
    neg_zero]

theorem vanishingOrder_sub_one_nonneg {x : F} (hx : 0 ≤ projectiveVanishingOrder v x) : 0 ≤ projectiveVanishingOrder v (x - 1) := by
  have hle : v.valuation F x ≤ 1 := by
    have h0 : WithZero.log (v.valuation F x) ≤ (0 : ℤ) := by
      unfold projectiveVanishingOrder at hx
      omega
    simpa using WithZero.le_exp_of_log_le h0
  have hle' : v.valuation F (x - 1) ≤ 1 :=
    Valuation.map_sub_le _ hle (by rw [map_one])
  unfold projectiveVanishingOrder
  rw [Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (v.valuation F (x - 1)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using hle')

theorem finitePlace_eq_absNorm_zpow {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-projectiveVanishingOrder v x) := by
  have hWitness : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hWitness,
    WithZero.toAdd_unzero_eq_log hWitness]
  simp [projectiveVanishingOrder]

end NumberFieldHeights
