/- Reading edition
Constructs a polynomial relation from the generic differential condition and specializes
it to establish the fiber condition at infinity outside finitely many rational parameters.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace FiniteExceptionalDifferentialFibers

def evalTriple2 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (s : BivariateRatPolynomial[X]) : B :=
  s.eval₂ (aevalAeval t u).toRingHom w

lemma algHom_map_aevalAeval {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →ₐ[ℚ] C) (x y : B) (p : BivariateRatPolynomial) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ C).symm.injective (by simp)
  exact congr($this p)

lemma aeval_aeval_eq_eval_two {B : Type} [CommRing B] [Algebra ℚ B] (x y : B) (p : BivariateRatPolynomial) :
    aevalAeval x y p = p.eval₂ (aeval x).toRingHom y := by
  have : aevalAeval x y = (eval₂RingHom (aeval x).toRingHom y).toRatAlgHom :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this p)

lemma aevalAeval_C_X_X (p : BivariateRatPolynomial) : aevalAeval (R := ℚ) (C X : BivariateRatPolynomial) X p = p := by
  have : aevalAeval (R := ℚ) (C X : BivariateRatPolynomial) X = AlgHom.id ℚ BivariateRatPolynomial :=
    (aevalAevalEquiv ℚ BivariateRatPolynomial).symm.injective (by simp)
  exact congr($this p)

lemma ringHom_map_evalTriple {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →+* C) (t u w : B) (s : BivariateRatPolynomial[X]) : φ (evalTriple2 t u w s) = evalTriple2 (φ t) (φ u) (φ w) s := by
  unfold evalTriple2
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => algHom_map_aevalAeval φ.toRatAlgHom t u p

lemma aeval_aeval_mem_subalgebra {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {x y : B}
    (hx : x ∈ S) (hy : y ∈ S) (p : BivariateRatPolynomial) : aevalAeval x y p ∈ S := by
  have := algHom_map_aevalAeval S.val ⟨x, hx⟩ ⟨y, hy⟩ p
  simp only [Subalgebra.coe_val] at this
  exact this ▸ (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ p).2

lemma evalTriple_mem_subalgebra {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {t u w : B}
    (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (s : BivariateRatPolynomial[X]) : evalTriple2 t u w s ∈ S := by
  have := ringHom_map_evalTriple S.val.toRingHom ⟨t, ht⟩ ⟨u, hu⟩ ⟨w, hw⟩ s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  exact this ▸ (evalTriple2 (⟨t, ht⟩ : S) ⟨u, hu⟩ ⟨w, hw⟩ s).2

def coefficientRelation (c : BivariateRatPolynomial) (s : BivariateRatPolynomial[X]) : BivariateRatPolynomial[X] := C c - C X * X * s

lemma evalTriple_monicRelation {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (c : BivariateRatPolynomial) (s : BivariateRatPolynomial[X]) :
    evalTriple2 t u w (coefficientRelation c s) = aevalAeval t u c - u * w * evalTriple2 t u w s := by
  simp [evalTriple2, coefficientRelation]

lemma specialize_cleared_relation (f A : BivariateRatPolynomial) (δ : BivariateRatPolynomial[X]) (hA : A ≠ 0)
    (hrel : evalTriple2 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹) δ = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] (x ρ : Ω) (hx : x ≠ 0) (hα : aevalAeval x ρ A ≠ 0) :
    evalTriple2 (aevalAeval x ρ f) (aevalAeval x ρ A * (x * aevalAeval x ρ A)⁻¹)
      (aevalAeval x ρ (derivative f) * (x * aevalAeval x ρ A)⁻¹) δ = 0 := by
  set m : BivariateRatPolynomial := C X * A
  have hm0 : m ≠ 0 := mul_ne_zero (by simp) hA
  have hMul1 : IsUnit (algebraMap BivariateRatPolynomial E m) :=
    (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr hm0 |>.isUnit
  have hEstimateAux17 : IsUnit ((aevalAeval x ρ).toRingHom m) := by
    refine Ne.isUnit ?_
    change aevalAeval x ρ (C X * A) ≠ 0
    rw [map_mul, aevalAeval_X]
    exact mul_ne_zero hx hα
  let R := Localization.Away m
  let localizationLift2 : R →+* E := IsLocalization.Away.lift m hMul1
  let liftHom6 : R →+* Ω := IsLocalization.Away.lift m hEstimateAux17
  let κ : R := IsLocalization.Away.invSelf m
  have hκ : κ * algebraMap BivariateRatPolynomial R m = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := R) m
  have hE : ∀ p, localizationLift2 (algebraMap BivariateRatPolynomial R p) = ι p := fun p => IsLocalization.lift_eq _ p
  have hOmegaPos : ∀ p, liftHom6 (algebraMap BivariateRatPolynomial R p) = aevalAeval x ρ p := fun p => IsLocalization.lift_eq _ p
  have hRangeLe3 : localizationLift2 κ = (ι m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hE, ← map_mul, hκ, map_one]
  have hLiftInv : liftHom6 κ = (aevalAeval x ρ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hOmegaPos, ← map_mul, hκ, map_one]
  set r := evalTriple2 (algebraMap BivariateRatPolynomial R f) (algebraMap BivariateRatPolynomial R A * κ)
    (algebraMap BivariateRatPolynomial R (derivative f) * κ) δ
  have hEstimateAux2 : localizationLift2 r = 0 := by
    rw [ringHom_map_evalTriple]
    simpa only [map_mul, hE, hRangeLe3] using hrel
  have hLiftZero2 : liftHom6 r = 0 := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := R) m r
    have h1 := congr(localizationLift2 $hp)
    rw [map_mul, hEstimateAux2, zero_mul, hE] at h1
    have hp0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mp h1.symm
    have h2 := congr(liftHom6 $hp)
    rw [map_mul, hp0, map_zero, map_zero, map_pow, hOmegaPos] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hEstimateAux17.ne_zero)
  rw [ringHom_map_evalTriple] at hLiftZero2
  simpa only [map_mul, hOmegaPos, hLiftInv, m, aevalAeval_X] using hLiftZero2

lemma valuation_ratCast_eq_one4 {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω)
    (hQ : ∀ q : ℚ, (q : Ω) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : Ω) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hQ q)
  have h2 := (O.valuation_le_one_iff _).mpr (hQ q⁻¹)
  have hNonzero : O.valuation (q : Ω) ≠ 0 := by simpa using hq
  rw [Rat.cast_inv, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hNonzero)).mp h2)

lemma monic_and_nat_degree_sub_const {f : BivariateRatPolynomial} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : ℚ) :
    (f - C (C a)).Monic ∧ (f - C (C a)).natDegree = f.natDegree := by
  refine ⟨hf.sub_of_left ?_, natDegree_sub_C⟩
  calc degree (C (C a)) ≤ 0 := degree_C_le
    _ < degree f := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd

theorem fiber_differential_of_relation (f A c : BivariateRatPolynomial) (s : BivariateRatPolynomial[X]) (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hA : A ≠ 0) (hrel : aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ *
      (ι (derivative f) / (ι (C X) * ι A)) *
        evalTriple2 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s)
    (a : ℚ) (ha : (c.coeff 0).eval a ≠ 0) : FiberDifferentialAtInfinity (f - C (C a)) (A %ₘ (f - C (C a))) := by
  obtain ⟨hG, hG2⟩ := monic_and_nat_degree_sub_const hf hd a
  refine ⟨natDegree_modByMonic_lt _ hG (fun h => by
    have := congr_arg natDegree h
    rw [natDegree_one, hG2] at this
    omega), ?_⟩
  intro Ω _ _ O x ρ hQ hXIntegral hRoot5
  have hfa2 : aevalAeval x ρ f = algebraMap ℚ Ω a := by
    rw [map_sub, aevalAeval_C, aeval_C, sub_eq_zero] at hRoot5
    exact hRoot5
  have hCongr3 : aevalAeval x ρ (A %ₘ (f - C (C a))) = aevalAeval x ρ A := by
    rw [modByMonic_eq_sub_mul_div A (f - C (C a)), map_sub, map_mul, hRoot5, zero_mul, sub_zero]
  have hDerivative : derivative (f - C (C a)) = derivative f := by simp
  rw [hCongr3, hDerivative]
  set α := aevalAeval x ρ A with hAlphaEq2
  set d := aevalAeval x ρ (derivative f) with hdDef2
  have hx0 : x ≠ 0 := fun h => hXIntegral (h ▸ O.zero_mem)
  by_cases hdNonneg : d = 0
  · simp [hdNonneg]
  by_cases hα0 : α = 0
  · simp [hα0]
  by_contra hW
  push Not at hW
  have hIotaANe : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr hA
  have hIotaAux : ι (C X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr (by simp)
  have hRelation12 : evalTriple2 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹)
      (coefficientRelation c s) = 0 := by
    have e1 : ι A * (ι (C X * A))⁻¹ = (ι (C X))⁻¹ := by
      simp only [ι, map_mul] at hIotaANe hIotaAux ⊢
      field_simp
    have e2 : ι (derivative f) * (ι (C X * A))⁻¹ = ι (derivative f) / (ι (C X) * ι A) := by
      simp only [ι, map_mul, div_eq_mul_inv]
    rw [e1, e2, evalTriple_monicRelation, hrel, sub_self]
  have hPoint4 := specialize_cleared_relation f A (coefficientRelation c s) hA hRelation12 x ρ hx0 hα0
  have e3 : α * (x * α)⁻¹ = x⁻¹ := by field_simp
  have hEstimate12 : d * (x * α)⁻¹ = (x * α / d)⁻¹ := by field_simp
  rw [← hAlphaEq2, ← hdDef2, e3, hEstimate12, hfa2, evalTriple_monicRelation, sub_eq_zero] at hPoint4
  set W := x * α / d
  set v := O.valuation
  let ForAllBoundedTorusModels : Subalgebra ℚ Ω := { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
  have hvx : 1 < v x := not_le.mp fun h => hXIntegral ((O.valuation_le_one_iff x).mp h)
  have hvu : v x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hvx
  have hvw : v W⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hW
  have hmem : ∀ z : Ω, v z ≤ 1 → z ∈ ForAllBoundedTorusModels := fun z hz => (O.valuation_le_one_iff z).mp hz
  have hs : v (evalTriple2 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr
      (evalTriple_mem_subalgebra ForAllBoundedTorusModels (ForAllBoundedTorusModels.algebraMap_mem a) (hmem _ hvu.le) (hmem _ hvw) s)
  have hR : v (x⁻¹ * W⁻¹ * evalTriple2 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) < 1 := by
    rw [map_mul, map_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvw hs)) hvu
  have hc : aevalAeval (algebraMap ℚ Ω a) x⁻¹ c = x⁻¹ * aevalAeval (algebraMap ℚ Ω a) x⁻¹ c.divX +
      (((c.coeff 0).eval a : ℚ) : Ω) := by
    conv_lhs => rw [← X_mul_divX_add c]
    rw [map_add, map_mul, aevalAeval_Y, aevalAeval_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 1
  have hL : v (aevalAeval (algebraMap ℚ Ω a) x⁻¹ c) = 1 := by
    rw [hc, Valuation.map_add_eq_of_lt_right, valuation_ratCast_eq_one4 O hQ ha]
    rw [valuation_ratCast_eq_one4 O hQ ha, map_mul]
    have := (O.valuation_le_one_iff _).mpr
      (aeval_aeval_mem_subalgebra ForAllBoundedTorusModels (ForAllBoundedTorusModels.algebraMap_mem a) (hmem _ hvu.le) c.divX)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hvu
  rw [hPoint4] at hL
  exact (hR.trans_eq hL.symm).false

def localizedSubring2 (t u w : E) : Subring E where
  carrier := {e | ∃ c : BivariateRatPolynomial, c.coeff 0 ≠ 0 ∧ ∃ s : BivariateRatPolynomial[X], e * aevalAeval t u c = evalTriple2 t u w s}
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * s₂, ?_⟩
    simp only [map_mul, evalTriple2, eval₂_mul] at hs₁ hs₂ ⊢
    linear_combination (e₂ * aevalAeval t u c₂) * hs₁ + eval₂ (aevalAeval t u).toRingHom w s₁ * hs₂
  one_mem' := ⟨1, by simp, 1, by simp [evalTriple2]⟩
  add_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * C c₂ + s₂ * C c₁, ?_⟩
    simp only [map_mul, evalTriple2, eval₂_mul, eval₂_add, eval₂_C] at hs₁ hs₂ ⊢
    linear_combination aevalAeval t u c₂ * hs₁ + aevalAeval t u c₁ * hs₂
  zero_mem' := ⟨1, by simp, 0, by simp [evalTriple2]⟩
  neg_mem' := by
    rintro e ⟨c, h, s, hs⟩
    exact ⟨c, h, -s, by simp only [evalTriple2, eval₂_neg] at hs ⊢; linear_combination -hs⟩

lemma evalTriple_mem_localizedEvalSubring (t u w : E) (s : BivariateRatPolynomial[X]) : evalTriple2 t u w s ∈ localizedSubring2 t u w :=
  ⟨1, by simp, s, by simp⟩

lemma inv_aevalAeval_mem_localizedSubring (t u w : E) {c : BivariateRatPolynomial} (hc : c.coeff 0 ≠ 0) (h : aevalAeval t u c ≠ 0) :
    (aevalAeval t u c)⁻¹ ∈ localizedSubring2 t u w :=
  ⟨c, hc, 1, by rw [evalTriple2, eval₂_one]; exact inv_mul_cancel₀ h⟩

lemma adjoin_simple_mem_localizedSubring (t u w : E) {e : E} (he : e ∈ ℚ⟮t⟯) : e ∈ localizedSubring2 t u w := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff ℚ e).mp he
  have hr : aeval t r ∈ localizedSubring2 t u w := by
    simpa [evalTriple2] using evalTriple_mem_localizedEvalSubring t u w (C (C r))
  by_cases hq : aeval t q = 0
  · simp [hq]
  have hqPos2 : (C q : BivariateRatPolynomial).coeff 0 ≠ 0 := by
    rw [coeff_C_zero]
    rintro rfl
    simp at hq
  have := inv_aevalAeval_mem_localizedSubring t u w hqPos2 (by simpa using hq)
  rw [aevalAeval_C] at this
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hr this

lemma embed_eq_aevalAeval (g : BivariateRatPolynomial) : ι g = aevalAeval (ι (C X)) (ι X) g := by
  have := algHom_map_aevalAeval (algebraMap BivariateRatPolynomial E).toRatAlgHom (C X) X g
  rw [aevalAeval_C_X_X] at this
  exact this

lemma scaled_ratio_isAlgebraic (f A : BivariateRatPolynomial) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsAlgebraic (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
      (ι (C X) * ι A / ι (derivative f)) := by
  set D := (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
  have hxD : ι (C X) ∈ D := ⟨X, aevalAeval_Y _ _⟩
  have hTPow3 : ι f ∈ D := ⟨C X, aevalAeval_X _ _⟩
  let κ : ℚ[X] →+* D := (aeval (⟨ι (C X), hxD⟩ : D)).toRingHom
  have hκ : (algebraMap D E).comp κ = (aeval (ι (C X))).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [κ]
    · simp [κ]
  have hy : IsIntegral D (ι X) := by
    refine ⟨f.map κ - C ⟨ι f, hTPow3⟩, (hf.map κ).sub_of_left ?_, ?_⟩
    · rw [hf.degree_map κ, degree_eq_natDegree hf.ne_zero]
      exact degree_C_le.trans_lt (by exact_mod_cast hd)
    · rw [eval₂_sub, eval₂_map, hκ, eval₂_C, ← aeval_aeval_eq_eval_two, ← embed_eq_aevalAeval]
      exact sub_eq_zero.mpr rfl
  have hint : ∀ g : BivariateRatPolynomial, IsIntegral D (ι g) := fun g => by
    rw [embed_eq_aevalAeval]
    exact aeval_aeval_mem_subalgebra ((integralClosure D E).restrictScalars ℚ)
      (isIntegral_algebraMap (x := (⟨ι (C X), hxD⟩ : D))) hy g
  have e : ι (C X) * ι A / ι (derivative f) = ι (C X * A) * (ι (derivative f))⁻¹ := by
    simp only [ι, map_mul, div_eq_mul_inv]
  rw [e]
  exact (hint _).isAlgebraic.mul (IsAlgebraic.inv_iff.mpr (hint _).isAlgebraic)

lemma mul_div_derivative_mem_valuation_subring (f A : BivariateRatPolynomial) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (w : E) (V : ValuationSubring E)
    (hB : ∀ e ∈ localizedSubring2 (ι f) (ι (C X))⁻¹ w, e ∈ V) (hu : V.valuation (ι (C X))⁻¹ = 1) :
    ι (C X) * ι A / ι (derivative f) ∈ V := by
  set x₁ := ι (C X)
  set t := ι f
  set z := x₁ * ι A / ι (derivative f)
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr (by simp)
  have hvx : V.valuation x₁ = 1 := by
    rw [map_inv₀, inv_eq_one] at hu
    exact hu
  let halfSupportIntegral2 : Subalgebra ℚ E := { V.toSubring with algebraMap_mem' := fun q => hB _ (by
    simpa [evalTriple2] using evalTriple_mem_localizedEvalSubring t x₁⁻¹ w (C (C (C q)))) }
  have hxV : x₁ ∈ halfSupportIntegral2 := (V.valuation_le_one_iff _).mp hvx.le
  have htV : t ∈ halfSupportIntegral2 := hB _ (by simpa [evalTriple2] using evalTriple_mem_localizedEvalSubring t x₁⁻¹ w (C (C X)))
  set D := (aevalAeval (R := ℚ) t x₁).range
  have hDVAux : ∀ r : D, (r : E) ∈ V := by
    rintro ⟨_, g, rfl⟩
    exact aeval_aeval_mem_subalgebra halfSupportIntegral2 htV hxV g
  obtain ⟨r, hr0, hint⟩ := (scaled_ratio_isAlgebraic f A hf hd).exists_integral_multiple
  let φ : D →+* V := (algebraMap D E).codRestrict V.toSubring hDVAux
  have hint' : IsIntegral V (r • z) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have hZEstimate : V.valuation ((r : E) * z) ≤ 1 := by
    have e : (r : E) * z = algebraMap V E y := by rw [hy]; rfl
    rw [e]
    exact V.valuation_le_one y
  obtain ⟨g, hg⟩ := r.2
  replace hg : aevalAeval t x₁ g = r := hg
  have hEstimate22 : (r : E) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hEstimate22 (by rw [← hg, map_zero])
  set N := g.natDegree
  have hc0 : (reflect N g).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hg0
  have hcx : aevalAeval t x₁⁻¹ (reflect N g) * x₁ ^ N = r := by
    let _ := invertibleOfNonzero hx₁
    rw [← hg, aeval_aeval_eq_eval_two, aeval_aeval_eq_eval_two, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow _ _ _ _ le_rfl
  have hc : aevalAeval t x₁⁻¹ (reflect N g) ≠ 0 := fun h => hEstimate22 (by rw [← hcx, h, zero_mul])
  have hvc : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) = 1 := by
    have hm := evalTriple_mem_localizedEvalSubring t x₁⁻¹ w (C (reflect N g))
    simp only [evalTriple2, eval₂_C] at hm
    have h1 := (V.valuation_le_one_iff _).mpr (hB _ hm)
    have h2 := (V.valuation_le_one_iff _).mpr (hB _ (inv_aevalAeval_mem_localizedSubring t x₁⁻¹ w hc0 hc))
    have hNonzero : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) ≠ 0 := by simpa using hc
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hNonzero)).mp h2)
  have hvAux2 : V.valuation (r : E) = 1 := by
    rw [← hcx, map_mul, map_pow, hvc, hvx, one_pow, one_mul]
  rw [map_mul, hvAux2, one_mul] at hZEstimate
  exact (V.valuation_le_one_iff _).mp hZEstimate

theorem exists_relation_nonzero_constant_coeff (f A : BivariateRatPolynomial) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hA : A ≠ 0)
    (hG : GenericDifferentialAtInfinity f A) : ∃ c : BivariateRatPolynomial, c.coeff 0 ≠ 0 ∧ ∃ s : BivariateRatPolynomial[X],
      aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ * (ι (derivative f) / (ι (C X) * ι A)) *
        evalTriple2 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s := by
  set x₁ := ι (C X)
  set t := ι f
  set u := x₁⁻¹
  set w := ι (derivative f) / (x₁ * ι A)
  set B := localizedSubring2 t u w
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr (by simp)
  have hIotaANe : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr hA
  have hfy : ι (derivative f) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr fun h => ?_
    have := derivative_eq_zero.mp h
    omega
  have hzw : x₁ * ι A / ι (derivative f) * w = 1 := by
    simp only [w]
    field_simp
  have huB : u ∈ B := by simpa [evalTriple2] using evalTriple_mem_localizedEvalSubring t u w (C X)
  have hwB : w ∈ B := by simpa [evalTriple2] using evalTriple_mem_localizedEvalSubring t u w X
  by_contra hno
  push Not at hno
  let I : Ideal B := Ideal.span {⟨u * w, B.mul_mem huB hwB⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I)
    obtain ⟨c, hc0, s, hs⟩ := e.2
    apply hno c hc0 s
    have heBound2 : (e : E) * (u * w) = 1 := congr_arg Subtype.val he
    calc aevalAeval t u c = (e * (u * w)) * aevalAeval t u c := by rw [heBound2, one_mul]
      _ = u * w * (e * aevalAeval t u c) := by ring
      _ = u * w * evalTriple2 t u w s := by rw [hs]
  obtain ⟨V, hBRel2, hUnit⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hB : ∀ e ∈ B, e ∈ V := fun e he => hBRel2 he
  have huw : V.valuation (u * w) < 1 :=
    (V.mem_nonunits_iff).mp (hUnit ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hvu := (V.valuation_le_one_iff u).mpr (hB _ huB)
  have hvw := (V.valuation_le_one_iff w).mpr (hB _ hwB)
  rcases lt_or_eq_of_le hvu with hlt | heq
  · have hat : IsGenericPlaceAtInfinity f V := by
      refine ⟨fun c hc => hB c (adjoin_simple_mem_localizedSubring t u w hc), fun hx => ?_⟩
      have h1 := (V.valuation_le_one_iff x₁).mpr hx
      have : V.valuation (x₁ * u) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hlt
      rw [mul_inv_cancel₀ hx₁, map_one] at this
      exact lt_irrefl _ this
    have hz := hG V hat
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hvw) hz
    rw [hzw, map_one] at this
    exact lt_irrefl _ this
  · rw [map_mul, heq, one_mul] at huw
    have hzV := (V.valuation_le_one_iff _).mpr (mul_div_derivative_mem_valuation_subring f A hf hd w V hB heq)
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hzV) huw
    rw [hzw, map_one] at this
    exact lt_irrefl _ this

end FiniteExceptionalDifferentialFibers

theorem finite_exceptional_differential_fibers : FiniteExceptionalDifferentialFibers := by
  intro f A hf hd hG
  by_cases hA : A = 0
  · refine Set.Finite.subset Set.finite_empty fun a ha => ha ?_
    obtain ⟨hG', hG2⟩ := FiniteExceptionalDifferentialFibers.monic_and_nat_degree_sub_const hf hd a
    refine ⟨?_, fun Ω _ _ O x ρ _ _ _ => ?_⟩
    · rw [hA, zero_modByMonic, natDegree_zero, hG2]
      omega
    · simp [hA]
  obtain ⟨c, hc0, s, hrel⟩ := FiniteExceptionalDifferentialFibers.exists_relation_nonzero_constant_coeff f A hf hd hA hG
  exact (finite_setOfPred_isRoot hc0).subset fun a ha =>
    by_contra fun hRoot5 => ha (FiniteExceptionalDifferentialFibers.fiber_differential_of_relation f A c s hf hd hA hrel a hRoot5)

end ArithmeticCore.Deduction2.RationalValues2
