/- Reading edition
Characterizes units and divisibility in Witt vectors, proves uniqueness from reduction and
constructs simple residue roots that lift to Witt vectors.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

private lemma ResidueClosureWittVectors.coeff_zero_ne_zero_of_isUnit (P : Nat.Primes) {x : ResidueClosureWittVectors P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : ResidueClosureWittVectors P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero (P : Nat.Primes) (x : ResidueClosureWittVectors P) :
    x ∈ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (ResidueClosureWittVectors.coeff_zero_ne_zero_of_isUnit P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : ResidueClosureWittVectors P), mul_assoc]
      exact dvd_mul_right _ _

theorem ResidueClosureWittVectors.isUnit_iff_coeff_zero_ne_zero (P : Nat.Primes) (x : ResidueClosureWittVectors P) : IsUnit x ↔
    x.coeff 0 ≠ 0 :=
  ⟨ResidueClosureWittVectors.coeff_zero_ne_zero_of_isUnit P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem ResidueClosureWittVectors.eq_zero_of_all_prime_powers_dvd (P : Nat.Primes) (x : ResidueClosureWittVectors P)
    (h : ∀ k : ℕ, ((P : ℕ) : ResidueClosureWittVectors P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : ResidueClosureWittVectors P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : ResidueClosureWittVectors P) ∣ (b : ResidueClosureWittVectors P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem prime_not_mem_reduction_ker_sq (P : Nat.Primes) (τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.upper_companion ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hMapEq12 : (RingHom.ker (Pair.upper_companion ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hMapEq12 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : ResidueClosureWittVectors P).coeff 0 = 0 :=
    (ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero P _).mp (Ideal.mem_span_singleton_self _)
  have hNonzero : ((P : ℕ) : ResidueClosureWittVectors P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have hPMulWEqOne : ((P : ℕ) : ResidueClosureWittVectors P) * w = 1 := by
    refine (mul_left_cancel₀ hNonzero ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (ResidueClosureWittVectors.isUnit_iff_coeff_zero_ne_zero P _).mp (IsUnit.of_mul_eq_one _ hPMulWEqOne) hz

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem pow_succ_dvd_sub_pow {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2

omit [NumberField 𝔽] in
private theorem prime_mem_reduction_ker (P : Nat.Primes) (τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.upper_companion ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

private theorem exists_pow_mod_reduction_ker (P : Nat.Primes) (τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P) (a : 𝓞 𝔽) :
    ∃ y, a - y ^ (P : ℕ) ∈ RingHom.ker (Pair.upper_companion ⟨P, τ⟩) := by
  set 𝔭 := RingHom.ker (Pair.upper_companion ⟨P, τ⟩)
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := prime_mem_reduction_ker P τ
  have hNonzero : 𝔭 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hP
    exact P.2.ne_zero (by exact_mod_cast hP)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := 𝔭.finiteQuotientOfFreeOfNeBot hNonzero
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨z, hz⟩ := surjective_frobenius (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) (Ideal.Quotient.mk 𝔭 a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hz, frobenius_def]

theorem witt_hom_ext_of_coeff_zero (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* ResidueClosureWittVectors P)
    (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.upper_companion ⟨P, τ⟩)
  have hcoeff : ∀ x y : ResidueClosureWittVectors P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : ResidueClosureWittVectors P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, hSMulMultiple⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (prime_mem_reduction_ker P τ)
    obtain ⟨J, hIndexJ⟩ := Ideal.dvd_iff_le.2 hle
    have hJNotLe : ¬ J ≤ 𝔭 := fun hJLePrime => prime_not_mem_reduction_ker_sq P τ (by
      have h1 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := hIndexJ ▸ Ideal.mem_span_singleton_self _
      rw [sq]
      exact Ideal.mul_mono_right hJLePrime h1)
    obtain ⟨s, hSMemJ, hs⟩ := Set.not_subset.1 hJNotLe
    refine ⟨s, hs, fun m hm => ?_⟩
    have h1 : m * s ∈ Ideal.span {((P : ℕ) : 𝓞 𝔽)} := hIndexJ ▸ Ideal.mul_mem_mul hm hSMemJ
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨z, by rw [mul_comm s, ← hz, mul_comm]⟩
  have hunit : IsUnit (τ s) := (ResidueClosureWittVectors.isUnit_iff_coeff_zero_ne_zero P _).2 fun h0 =>
      hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : ResidueClosureWittVectors P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero, hcoeff, h,
        sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : ResidueClosureWittVectors P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := hSMulMultiple m hm
        have h1 : ((P : ℕ) : ResidueClosureWittVectors P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub,
            pow_succ' _ (k + 1)]
          exact mul_dvd_mul_left _ (ih z)
        have h2 : ((P : ℕ) : ResidueClosureWittVectors P) ^ (k + 1 + 1) ∣ (τ s - τ' s) * τ' m := by
          rw [pow_succ]
          exact mul_dvd_mul (ih s) (hdvd m hm)
        have h3 : τ s * (τ m - τ' m) = (τ s * τ m - τ' s * τ' m) - (τ s - τ' s) * τ' m := by ring
        have h4 := dvd_sub h1 h2
        rw [← h3] at h4
        exact hunit.dvd_mul_left.1 h4
      intro a
      obtain ⟨y, hy⟩ := exists_pow_mod_reduction_ker P τ a
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) +
          (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (pow_succ_dvd_sub_pow _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (ResidueClosureWittVectors.eq_zero_of_all_prime_powers_dvd P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

theorem witt_reduction_properties : WittResidueKernelAndUniqueness := fun _ _ _ P =>
  ⟨fun τ => prime_not_mem_reduction_ker_sq P τ, fun τ τ' h => witt_hom_ext_of_coeff_zero P τ τ' h⟩

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem exists_complement_and_generator (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algClosureZMod P)
    (hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2) :
    ∃ (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽), Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J ∧ ¬ J ≤
        RingHom.ker ψ ∧ θ ∈ J ∧
      ψ θ ≠ 0 ∧ ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q) := by
  classical
  set 𝔭 := RingHom.ker ψ with hWithinBounds3
  have hPMemP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact CharP.cast_eq_zero (algClosureZMod P) (P : ℕ)
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hNonzero : 𝔭 ≠ ⊥ := fun h => hP0 (by rw [h] at hPMemP; simpa using hPMemP)
  obtain ⟨J, hIndexJ⟩ : 𝔭 ∣ Ideal.span {((P : ℕ) : 𝓞 𝔽)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hPMemP)
  have hJNotLe : ¬ J ≤ 𝔭 := by
    intro h
    apply hP
    have : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 ^ 2 := by
      rw [hIndexJ, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨j, hjMemJ, hj⟩ := SetLike.not_le_iff_exists.mp hJNotLe
  have hj0 : ψ j ≠ 0 := fun h => hj (RingHom.mem_ker.mpr h)
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 hNonzero
  have : Finite ψ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange ψ).toEquiv
  have hF : IsField ψ.range := Finite.isField_of_domain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ψ.range)ˣ)
  have hPsiNeZero : (⟨ψ j, j, rfl⟩ : ψ.range) ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hPsiNeZero
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp ((g : ψ.range) * u).2
  have hPsiTJ : ψ (t * j) = (g : ψ.range) := by
    rw [map_mul, ht]
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [Subring.coe_mul, mul_assoc, mul_comm (u : algClosureZMod P), this, mul_one]
  refine ⟨J, t * j, hIndexJ, hJNotLe, J.mul_mem_left t hjMemJ, ?_, fun x => ?_⟩
  · rw [hPsiTJ]; exact fun h => g.ne_zero (Subtype.ext h)
  · by_cases hx : ψ x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxF : (⟨ψ x, x, rfl⟩ : ψ.range) ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨v, hvInv⟩ := hF.mul_inv_cancel hxF
      obtain ⟨k, hk⟩ :=
        (mem_powers_iff_mem_zpowers).mpr (hg (Units.mkOfMulEqOne _ _ hvInv))
      refine ⟨X ^ k, ?_⟩
      have := congrArg (fun w : (ψ.range)ˣ => ((w : ψ.range) : algClosureZMod P)) hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Subring.coe_pow] at this
      simp [map_pow, hPsiTJ, this]

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial
open scoped TensorProduct

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma algebraMap_quotient_intCast {I : Ideal ℤ} {X : Type*} [Ring X] [Algebra (ℤ ⧸ I) X] (n : ℤ) :
    algebraMap (ℤ ⧸ I) X (Ideal.Quotient.mk I n) = n := by
  rw [← RingHom.comp_apply,
    RingHom.ext_int ((algebraMap (ℤ ⧸ I) X).comp (Ideal.Quotient.mk I)) (Int.castRingHom X)]
  rfl

private lemma mul_charpoly_map_quotient (I : Ideal ℤ) (S : Type*) [CommRing S] [Module.Free ℤ S]
    [Module.Finite ℤ S] [Module.Free (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))]
    [Module.Finite (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))] (θ : S) :
    (LinearMap.mul ℤ S θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      (LinearMap.mul (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S)) (Ideal.Quotient.mk _ θ)).charpoly := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← e.symm.toLinearEquiv.charpoly_conj]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : e (Ideal.Quotient.mk _ s) = (1 : ℤ ⧸ I) ⊗ₜ[ℤ] s := rfl
  have h2 : e.symm ((1 : ℤ ⧸ I) ⊗ₜ[ℤ] (θ * s)) = Ideal.Quotient.mk _ (θ * s) :=
      e.symm_apply_eq.mpr rfl
  rw [LinearEquiv.conj_apply_apply]
  erw [h1, LinearMap.baseChange_tmul, LinearMap.mul_apply', h2]
  rw [LinearMap.mul_apply', map_mul]

theorem generator_is_simple_charpoly_root (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algClosureZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hIndexJ : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hJNotLeKer : ¬ J ≤ RingHom.ker ψ) (hθ : θ ∈ J)
    (hThetaMap : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) :
    ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (algClosureZMod P))).IsRoot (ψ θ) ∧
      ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (algClosureZMod P))).derivative.eval
          (ψ θ) ≠ 0 := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set I : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hI
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime P
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod P).symm.toEquiv
  set 𝔭 := RingHom.ker ψ with hWithinBounds3
  have hmem : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := by
    rw [← hIndexJ]
    exact Ideal.mem_span_singleton_self _
  have hPMem2 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := (Ideal.mul_le_left (I := 𝔭) (J := J)) hmem
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap (𝓞 𝔽) 𝔽) h
    rw [map_natCast, map_zero] at h'
    exact P.2.ne_zero (Nat.cast_eq_zero.mp h')
  have hMaximal : 𝔭.IsMaximal := by
    refine Ideal.IsPrime.isMaximal (RingHom.ker_isPrime ψ) fun h => hP0 ?_
    rwa [h, Ideal.mem_bot] at hPMem2
  have hsup : 𝔭 ⊔ J = ⊤ := by
    by_contra h
    exact hJNotLeKer ((hMaximal.eq_of_le h le_sup_left) ▸ le_sup_right)
  have hcop : IsCoprime 𝔭 J := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hIS : I.map (algebraMap ℤ (𝓞 𝔽)) = 𝔭 ⊓ J := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast, hIndexJ, Ideal.mul_eq_inf_of_coprime hsup]
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_left))
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_right))
  let e : (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) ≃ₐ[ℤ ⧸ I] (𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J) :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hIS).trans
      (Ideal.quotientInfEquivQuotientProd 𝔭 J hcop)) fun x => by
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [algebraMap_quotient_intCast, algebraMap_quotient_intCast, map_intCast]
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) :=
    Module.Finite.equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 𝔽) I).symm.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) ((𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J)) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) :=
    Module.Finite.of_surjective (LinearMap.fst (ℤ ⧸ I) _ (𝓞 𝔽 ⧸ J)) Prod.fst_surjective
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) :=
    Module.Finite.of_surjective (LinearMap.snd (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) _) Prod.snd_surjective
  let : Field (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  set t : 𝓞 𝔽 ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 θ with ht
  have ht0 : t ≠ 0 := fun h => hThetaMap <| by
    rwa [ht, Ideal.Quotient.eq_zero_iff_mem, hWithinBounds3, RingHom.mem_ker] at h
  have htJ : Ideal.Quotient.mk J θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hθ
  have hint : IsIntegral (ℤ ⧸ I) t := IsIntegral.of_finite _ t
  have hadj : Algebra.adjoin (ℤ ⧸ I) {t} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := hgen y
    have hy : Ideal.Quotient.mk 𝔭 y = aeval t q := by
      rw [ht, ← Ideal.Quotient.mkₐ_eq_mk ℤ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq, RingHom.mem_ker, map_sub, hq, sub_self]
    rw [hy, ← Polynomial.aeval_map_algebraMap (ℤ ⧸ I)]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hF : (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).charpoly = minpoly (ℤ ⧸ I) t := by
    have h := charpoly_leftMulMatrix (PowerBasis.ofAdjoinEqTop hint hadj)
    rwa [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix, PowerBasis.ofAdjoinEqTop_gen,
      Algebra.coe_lmul_eq_mul] at h
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := by
    rw [mul_charpoly_map_quotient, ← e.toLinearEquiv.charpoly_conj]
    have hconj : e.toLinearEquiv.conj (LinearMap.mul (ℤ ⧸ I) _ (Ideal.Quotient.mk _ θ)) =
        (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).prodMap 0 := by
      have he : e (Ideal.Quotient.mk _ θ) = (t, 0) := by
        refine Prod.ext ?_ ?_
        · exact Ideal.quotientInfEquivQuotientProd_fst 𝔭 J hcop _
        · exact (Ideal.quotientInfEquivQuotientProd_snd 𝔭 J hcop _).trans htJ
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply]
      simp only [AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
      rw [map_mul, he]
      erw [AlgEquiv.apply_symm_apply]
      exact Prod.ext rfl (zero_mul _)
    rw [hconj, LinearMap.charpoly_prodMap, hF, LinearMap.charpoly_zero]
  let φ : 𝓞 𝔽 ⧸ 𝔭 →+* algClosureZMod P := RingHom.kerLift ψ
  have hcast : Int.castRingHom (algClosureZMod P) =
      (φ.comp (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).comp (Int.castRingHom (ℤ ⧸ I)) := RingHom.ext_int _ _
  have hPsiTheta : ψ θ = φ t := (RingHom.kerLift_mk ψ θ).symm
  have hMapEq12 : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (algClosureZMod P)) =
      ((minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J)).map
        (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).map φ := by
    rw [hcast, ← Polynomial.map_map, ← Polynomial.map_map, hχ]
  have hsep : (minpoly (ℤ ⧸ I) t).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [hMapEq12, hPsiTheta]
  constructor
  · refine Polynomial.IsRoot.map ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, minpoly.aeval,
      zero_mul]
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      map_ne_zero_iff _ φ.injective, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.derivative_mul,
      map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_pow, Polynomial.aeval_X]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ ht0)

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

theorem exists_witt_lift_of_simple_root (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : algClosureZMod P)
    (hy : (f.map (Int.castRingHom (algClosureZMod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (algClosureZMod P))).derivative.eval y ≠ 0) :
    ∃ b : ResidueClosureWittVectors P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : ResidueClosureWittVectors P), ((h.map (Int.castRingHom (ResidueClosureWittVectors P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (algClosureZMod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (ResidueClosureWittVectors P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (ResidueClosureWittVectors P)))
      (Int.castRingHom (algClosureZMod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (ResidueClosureWittVectors P)[X] := f.map (Int.castRingHom (ResidueClosureWittVectors P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := algClosureZMod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)})
      (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub

end ArithmeticCore.NumberFields

end
