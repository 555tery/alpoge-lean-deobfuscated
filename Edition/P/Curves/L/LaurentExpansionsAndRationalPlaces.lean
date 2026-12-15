/- Reading edition
Constructs power series expansions by successive division by a uniformizer and relates
rational valuation rings to Laurent series embeddings through nonnegative order.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace laurent_expansions_and_places

open Polynomial

section Digits

variable {k R : Type} [Field k] [CommRing R] (ι : k →+* R) (ϖ : R)
  (hd : ∀ x : R, ∃ c : k, ϖ ∣ x - ι c)

def residueDigit (x : R) : k := (hd x).choose

theorem uniformizer_dvd_sub_digit (x : R) : ϖ ∣ x - ι (residueDigit ι ϖ hd x) := (hd x).choose_spec

def exists_power_series_correction (x : R) : R := (uniformizer_dvd_sub_digit ι ϖ hd x).choose

theorem sub_digit_eq_uniformizer_mul_correction (x : R) : x - ι (residueDigit ι ϖ hd x) = ϖ * exists_power_series_correction ι ϖ hd x :=
  (uniformizer_dvd_sub_digit ι ϖ hd x).choose_spec

def expansionDigit (n : ℕ) (x : R) : k := residueDigit ι ϖ hd ((exists_power_series_correction ι ϖ hd)^[n] x)

theorem digit_eq_of_dvd_sub (hϖ : ¬IsUnit ϖ) {x : R} {a : k} (h : ϖ ∣ x - ι a) :
    residueDigit ι ϖ hd x = a := by
  by_contra hNonzero
  have h2 : ϖ ∣ ι (a - residueDigit ι ϖ hd x) := by
    have := dvd_sub (uniformizer_dvd_sub_digit ι ϖ hd x) h
    rw [map_sub]
    convert this using 1
    ring
  exact hϖ (isUnit_of_dvd_unit h2 ((sub_ne_zero.2 (Ne.symm hNonzero)).isUnit.map ι))

def polynomial_action (x : R) : PowerSeries k := PowerSeries.mk fun n => expansionDigit ι ϖ hd n x

theorem coeff_expansion (x : R) (i : ℕ) :
    PowerSeries.coeff i (polynomial_action ι ϖ hd x) = expansionDigit ι ϖ hd i x :=
  PowerSeries.coeff_mk _ _

theorem eq_eval_trunc_add_pow_mul_iterate (n : ℕ) (x : R) :
    x = (PowerSeries.trunc n (polynomial_action ι ϖ hd x)).eval₂ ι ϖ + ϖ ^ n * (exists_power_series_correction ι ϖ hd)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PowerSeries.trunc_succ, eval₂_add, eval₂_monomial, Function.iterate_succ_apply',
      coeff_expansion]
    have := sub_digit_eq_uniformizer_mul_correction ι ϖ hd ((exists_power_series_correction ι ϖ hd)^[n] x)
    unfold expansionDigit
    linear_combination ih + ϖ ^ n * this

variable [IsDomain R]

theorem digit_eq_coeff_of_truncation (hϖ : ¬IsUnit ϖ) (hVarpiPos : ϖ ≠ 0) : ∀ (n : ℕ) (x : R) (p : k[X]) (y : R),
    x = p.eval₂ ι ϖ + ϖ ^ n * y → ∀ i < n, expansionDigit ι ϖ hd i x = p.coeff i := by
  intro n
  induction n with
  | zero => intro x p y _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro x p y hx i hi
    have hp : p.eval₂ ι ϖ = ϖ * p.divX.eval₂ ι ϖ + ι (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    have h1 : x - ι (p.coeff 0) = ϖ * (p.divX.eval₂ ι ϖ + ϖ ^ n * y) := by
      rw [hx, hp]; ring
    have hdNonneg : residueDigit ι ϖ hd x = p.coeff 0 := digit_eq_of_dvd_sub ι ϖ hd hϖ ⟨_, h1⟩
    have hs : exists_power_series_correction ι ϖ hd x = p.divX.eval₂ ι ϖ + ϖ ^ n * y := by
      apply mul_left_cancel₀ hVarpiPos
      rw [← sub_digit_eq_uniformizer_mul_correction, hdNonneg, h1]
    rcases i with _ | i
    · exact hdNonneg
    · have := ih (exists_power_series_correction ι ϖ hd x) p.divX y hs i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      unfold expansionDigit
      rw [Function.iterate_succ_apply]
      exact this

variable (hϖ : ¬IsUnit ϖ) (hVarpiPos : ϖ ≠ 0)
include hϖ hVarpiPos

theorem expansion_map_constant (c : k) : polynomial_action ι ϖ hd (ι c) = PowerSeries.C c := by
  ext i
  rw [coeff_expansion,
    digit_eq_coeff_of_truncation ι ϖ hd hϖ hVarpiPos (i + 1) (ι c) (Polynomial.C c) 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_C, PowerSeries.coeff_C]

theorem expansion_uniformizer : polynomial_action ι ϖ hd ϖ = PowerSeries.X := by
  ext i
  rw [coeff_expansion, digit_eq_coeff_of_truncation ι ϖ hd hϖ hVarpiPos (i + 1) ϖ Polynomial.X 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem expansion_add (x y : R) :
    polynomial_action ι ϖ hd (x + y) = polynomial_action ι ϖ hd x + polynomial_action ι ϖ hd y := by
  ext i
  have hx := eq_eval_trunc_add_pow_mul_iterate ι ϖ hd (i + 1) x
  have hy := eq_eval_trunc_add_pow_mul_iterate ι ϖ hd (i + 1) y
  have := digit_eq_coeff_of_truncation ι ϖ hd hϖ hVarpiPos (i + 1) (x + y)
    (PowerSeries.trunc (i + 1) (polynomial_action ι ϖ hd x) + PowerSeries.trunc (i + 1) (polynomial_action ι ϖ hd y))
    ((exists_power_series_correction ι ϖ hd)^[i + 1] x + (exists_power_series_correction ι ϖ hd)^[i + 1] y)
    (by rw [eval₂_add]; linear_combination hx + hy) i (Nat.lt_succ_self i)
  rw [map_add]
  simp only [coeff_expansion] at this ⊢
  rw [this, Polynomial.coeff_add]
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte, coeff_expansion]

theorem expansion_mul (x y : R) :
    polynomial_action ι ϖ hd (x * y) = polynomial_action ι ϖ hd x * polynomial_action ι ϖ hd y := by
  ext i
  have hx := eq_eval_trunc_add_pow_mul_iterate ι ϖ hd (i + 1) x
  have hy := eq_eval_trunc_add_pow_mul_iterate ι ϖ hd (i + 1) y
  set a := PowerSeries.trunc (i + 1) (polynomial_action ι ϖ hd x)
  set b := PowerSeries.trunc (i + 1) (polynomial_action ι ϖ hd y)
  set s := (exists_power_series_correction ι ϖ hd)^[i + 1] x
  set t := (exists_power_series_correction ι ϖ hd)^[i + 1] y
  have := digit_eq_coeff_of_truncation ι ϖ hd hϖ hVarpiPos (i + 1) (x * y) (a * b)
    (a.eval₂ ι ϖ * t + s * b.eval₂ ι ϖ + ϖ ^ (i + 1) * s * t)
    (by rw [eval₂_mul]; linear_combination y * hx + (a.eval₂ ι ϖ + ϖ ^ (i + 1) * s) * hy)
    i (Nat.lt_succ_self i)
  rw [coeff_expansion, this, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self i),
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

def J : R →+* PowerSeries k where
  toFun := polynomial_action ι ϖ hd
  map_one' := by simpa using expansion_map_constant ι ϖ hd hϖ hVarpiPos 1
  map_mul' := expansion_mul ι ϖ hd hϖ hVarpiPos
  map_zero' := by simpa using expansion_map_constant ι ϖ hd hϖ hVarpiPos 0
  map_add' := expansion_add ι ϖ hd hϖ hVarpiPos

end Digits

end laurent_expansions_and_places

namespace laurent_expansions_and_places

open scoped LaurentSeries

section ChineseRemainderApprox

variable {k : Type} [Field k]

theorem ofPowerSeries_order_nonneg (g : PowerSeries k) : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  by_cases hg : g = 0
  · simp [hg]
  · have hNonzero : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    by_contra hlt
    have hlt := not_le.1 hlt
    exact (mt HahnSeries.coeff_order_eq_zero.1 hNonzero) (by simp [PowerSeries.coeff_coe, hlt])

theorem one_le_order_of_constant_coeff_eq_zero (g : PowerSeries k) (hg : g ≠ 0) (h0 : PowerSeries.coeff 0 g = 0) :
    1 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  have hNonzero : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [HahnSeries.le_order_iff_forall hNonzero]
  intro j hj
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have : j = 0 := by omega
    subst this
    simpa using h0

theorem order_add_order_inv (x : k⸨X⸩) (hx : x ≠ 0) : x.order + x⁻¹.order = 0 := by
  rw [← HahnSeries.order_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, HahnSeries.order_one]

def nonnegativeOrderSubring (k : Type) [Field k] : ValuationSubring k⸨X⸩ where
  carrier := {x | 0 ≤ x.order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a = 0
    · simp [h]
    by_cases h' : b = 0
    · simp [h']
    rw [HahnSeries.order_mul h h']
    omega
  one_mem' := by simp [HahnSeries.order_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a + b = 0
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : x = 0
    · simp [h]
    have := order_add_order_inv x h
    omega

theorem mem_orderRing_iff (x : k⸨X⸩) : x ∈ nonnegativeOrderSubring k ↔ 0 ≤ x.order := Iff.rfl

end ChineseRemainderApprox

theorem inv_mem_of_isUnit {K : Type} [Field K] {P : ValuationSubring K} {a : P}
    (h : IsUnit a) : (a : K)⁻¹ ∈ P := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : (a : K) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

end laurent_expansions_and_places

namespace laurent_expansions_and_places

open scoped LaurentSeries

theorem algebra_map_eq_C {k : Type} [Field k] (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem order_map_constant_nonneg {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (c : k) :
    0 ≤ (j.toRingHom (algebraMap k K c)).order := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [algebra_map_eq_C, HahnSeries.order_C]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_rational_place_of_expansion (j : K →ₐ[k] k⸨X⸩) :
    ∃ P ∈ rationalValuationRings k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  refine ⟨(nonnegativeOrderSubring k).comap j.toRingHom, ⟨fun c => ?_, fun y hy => ?_⟩, fun f => Iff.rfl⟩
  · exact order_map_constant_nonneg j c
  · set c := (j y).coeff 0
    set z := y - algebraMap k K c
    have hz : z ∈ (nonnegativeOrderSubring k).comap j.toRingHom := sub_mem hy (by
      exact order_map_constant_nonneg j c)
    refine ⟨c, ?_⟩
    change ((nonnegativeOrderSubring k).comap j.toRingHom).valuation z < 1
    by_cases hZero : z = 0
    · rw [hZero, map_zero]; exact zero_lt_one
    have h := ((nonnegativeOrderSubring k).comap j.toRingHom).valuation_lt_one_iff ⟨z, hz⟩
    simp only at h
    refine h.1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinv := inv_mem_of_isUnit hu
    simp only [ValuationSubring.mem_comap, mem_orderRing_iff] at hinv hz
    have hzAux3 : (j.toRingHom z) ≠ 0 := by simpa using hZero
    have hc0 : (j.toRingHom z).coeff 0 = 0 := by
      simp [z, c, HahnSeries.coeff_sub, algebra_map_eq_C, HahnSeries.C_apply]
    have h1 : 1 ≤ (j.toRingHom z).order := by
      rw [HahnSeries.le_order_iff_forall hzAux3]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h2 | h2
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h2 hz)
      · rw [h2]; exact hc0
    have := order_add_order_inv _ hzAux3
    rw [map_inv₀] at hinv
    omega

end laurent_expansions_and_places

namespace laurent_expansions_and_places

open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_expansion_of_rational_dvr (P : ValuationSubring K) (hP : P ∈ rationalValuationRings k K)
    [IsDiscreteValuationRing P] :
    ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  obtain ⟨hk, hres⟩ := hP
  let ι : k →+* P := (algebraMap k K).codRestrict P hk
  obtain ⟨ϖ, hirr⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hϖ : ¬IsUnit ϖ := hirr.not_isUnit
  have hVarpiPos : ϖ ≠ 0 := hirr.ne_zero
  have hmax : ∀ x : P, x ∈ IsLocalRing.maximalIdeal P ↔ ϖ ∣ x := fun x => by
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hd : ∀ x : P, ∃ c : k, ϖ ∣ x - ι c := by
    intro x
    obtain ⟨c, hc⟩ := hres x x.2
    refine ⟨c, (hmax _).1 ((P.valuation_lt_one_iff _).2 ?_)⟩
    simpa [ι] using hc
  let cayleyMatrix := J ι ϖ hd hϖ hVarpiPos
  have hUniformizerEqX : cayleyMatrix ϖ = PowerSeries.X := expansion_uniformizer ι ϖ hd hϖ hVarpiPos
  have hWitness2 : ∀ c, cayleyMatrix (ι c) = PowerSeries.C c := expansion_map_constant ι ϖ hd hϖ hVarpiPos
  have h0 : ∀ x, PowerSeries.coeff 0 (cayleyMatrix x) = residueDigit ι ϖ hd x := fun x => by
    show PowerSeries.coeff 0 (polynomial_action ι ϖ hd x) = _
    rw [coeff_expansion]
    rfl
  have hinj : Function.Injective cayleyMatrix := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hNonzero
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hNonzero hirr
    rw [map_mul, map_pow, hUniformizerEqX] at hx
    have hc := PowerSeries.coeff_mul_X_pow (cayleyMatrix u) n 0
    rw [zero_add, hx, map_zero, h0] at hc
    have hWeightEq := uniformizer_dvd_sub_digit ι ϖ hd u
    rw [← hc, map_zero, sub_zero] at hWeightEq
    exact hϖ (isUnit_of_dvd_unit hWeightEq u.isUnit)
  let g : P →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp cayleyMatrix
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let realScaledPeriod : K →+* k⸨X⸩ := IsFractionRing.lift hg
  have hjBound3 : ∀ x : P, realScaledPeriod (x : K) = g x := fun x => IsFractionRing.lift_algebraMap hg x
  let j : K →ₐ[k] k⸨X⸩ :=
    { realScaledPeriod with
      commutes' := fun c => by
        change realScaledPeriod ((ι c : P) : K) = _
        rw [hjBound3, RingHom.comp_apply, hWitness2, HahnSeries.ofPowerSeries_C, algebra_map_eq_C] }
  have hj : ∀ f, j f = realScaledPeriod f := fun _ => rfl
  refine ⟨j, ⟨(ϖ : K), ?_⟩, fun f => ⟨fun hf' => ?_, fun hf => ?_⟩⟩
  · rw [hj, hjBound3, RingHom.comp_apply, hUniformizerEqX, HahnSeries.ofPowerSeries_X,
      HahnSeries.order_single one_ne_zero]
  · by_contra hf
    have hfNeZero2 : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
    have hfi : f⁻¹ ∈ P := (P.mem_or_inv_mem f).resolve_left hf
    let y : P := ⟨f⁻¹, hfi⟩
    have hy0 : y ≠ 0 := fun h => inv_ne_zero hfNeZero2 (congrArg Subtype.val h)
    have hY2 : ¬IsUnit y := fun hu => hf (by simpa [y] using inv_mem_of_isUnit hu)
    have hdy : residueDigit ι ϖ hd y = 0 := digit_eq_of_dvd_sub ι ϖ hd hϖ (by
      rw [map_zero, sub_zero]
      exact (hmax y).1 ((IsLocalRing.mem_maximalIdeal _).2 hY2))
    have h1 : 1 ≤ (j f⁻¹).order := by
      change 1 ≤ (realScaledPeriod ((y : P) : K)).order
      rw [hjBound3, RingHom.comp_apply]
      exact one_le_order_of_constant_coeff_eq_zero _ (fun h => hy0 (hinj (by rw [h, map_zero]))) (by rw [h0, hdy])
    have := order_add_order_inv (j f) ((map_ne_zero j).2 hfNeZero2)
    rw [← map_inv₀] at this
    omega
  · change 0 ≤ (realScaledPeriod ((⟨f, hf⟩ : P) : K)).order
    rw [hjBound3, RingHom.comp_apply]
    exact ofPowerSeries_order_nonneg _

end laurent_expansions_and_places

theorem laurent_expansions_and_places : RationalPlacesAndLaurentEmbeddings := by
  intro k K _ _ _
  exact ⟨fun P hP _ => laurent_expansions_and_places.exists_expansion_of_rational_dvr P hP,
    fun j => laurent_expansions_and_places.exists_rational_place_of_expansion j⟩

end ArithmeticCore.SmoothCurveData
