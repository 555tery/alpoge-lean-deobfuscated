/- Reading edition
Bounds the ℓ-adic valuation of an ideal norm by the field degree times m using
restrictions on prime ideal powers above ℓ.
-/

module
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open NumberField Module UniqueFactorizationMonoid

private lemma not_dvd_abs_norm_of_not_mem {F : Type*} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) {P : Ideal (𝓞 F)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hLogP2 : (l : 𝓞 F) ∉ P) :
    ¬ l ∣ Ideal.absNorm P := by
  have : P.IsMaximal := hP.isMaximal hP0
  obtain ⟨p, n, -, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [hN]
  intro hdvd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hdvd)
  exact hLogP2 hpP

private lemma abs_norm_span_nat_pow {F : Type*} [Field F] [NumberField F] (l m : ℕ) :
    Ideal.absNorm (Ideal.span {(l : 𝓞 F)} ^ m) = l ^ (finrank ℚ F * m) := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (l : ℤ)
  rw [map_natCast, RingOfIntegers.rank] at h
  rw [map_pow, Ideal.absNorm_span_singleton, h, pow_mul, Int.natAbs_pow, Int.natAbs_natCast]

theorem padic_val_abs_norm_le_finrank_mul {F : Type*} [Field F] [NumberField F] {l m : ℕ}
    (hl : l.Prime) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (h : ∀ P : Ideal (𝓞 F), P.IsPrime → (l : 𝓞 F) ∈ P → ∀ e : ℕ,
      P ^ e ∣ Ideal.span {(l : 𝓞 F)} → ¬ P ^ (e + 1) ∣ Ideal.span {(l : 𝓞 F)} → ¬ P ^ (e * m) ∣ I) :
    padicValNat l (Ideal.absNorm I) ≤ finrank ℚ F * m := by
  classical
  have := Fact.mk hl
  have hL : Ideal.span {(l : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hl.ne_zero
  have hprime : ∀ P ∈ normalizedFactors I, Prime P := fun P hP => prime_of_normalized_factor P hP
  let A := ((normalizedFactors I).filter (fun P => (l : 𝓞 F) ∈ P)).prod
  let B := ((normalizedFactors I).filter (fun P => (l : 𝓞 F) ∉ P)).prod
  have hIFactor : I = A * B := by
    rw [← Multiset.prod_add, Multiset.filter_add_not, Ideal.prod_normalizedFactors_eq_self hI]
  have hNonneg : A ≠ ⊥ := fun h0 => hI (by rw [hIFactor, h0, Submodule.bot_mul])
  have hB0 : B ≠ ⊥ := fun h0 => hI (by rw [hIFactor, h0, Submodule.mul_bot])
  have hAbsLogLe : ¬ l ∣ Ideal.absNorm B := by
    rw [map_multiset_prod]
    intro hd
    obtain ⟨x, hx, hdx⟩ := hl.prime.exists_mem_multiset_dvd hd
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hPs, hLogP2⟩ := Multiset.mem_filter.mp hP
    have hPp := hprime P hPs
    exact not_dvd_abs_norm_of_not_mem hl (Ideal.isPrime_of_prime hPp) hPp.ne_zero hLogP2 hdx
  have hADvd : A ∣ Ideal.span {(l : 𝓞 F)} ^ m := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hNonneg (pow_ne_zero _ hL),
      normalizedFactors_prod_of_prime (fun P hP => hprime P (Multiset.mem_of_mem_filter hP)),
      normalizedFactors_pow, Multiset.le_iff_count]
    intro P
    rw [Multiset.count_filter, Multiset.count_nsmul]
    split_ifs with hLogP2
    · by_cases hPs : P ∈ normalizedFactors I
      · have hPp := hprime P hPs
        have hLogQLe : emultiplicity P (Ideal.span {(l : 𝓞 F)}) =
            (normalizedFactors (Ideal.span {(l : 𝓞 F)})).count P := by
          rw [emultiplicity_eq_count_normalizedFactors hPp.irreducible hL, normalize_eq]
        have hIntegralAux : emultiplicity P I = (normalizedFactors I).count P := by
          rw [emultiplicity_eq_count_normalizedFactors hPp.irreducible hI, normalize_eq]
        have h1 : P ^ (normalizedFactors (Ideal.span {(l : 𝓞 F)})).count P ∣
            Ideal.span {(l : 𝓞 F)} := pow_dvd_iff_le_emultiplicity.mpr hLogQLe.ge
        have h2 : ¬ P ^ ((normalizedFactors (Ideal.span {(l : 𝓞 F)})).count P + 1) ∣
            Ideal.span {(l : 𝓞 F)} := by
          rw [pow_dvd_iff_le_emultiplicity, hLogQLe]
          norm_cast
          omega
        have h3 := h P (Ideal.isPrime_of_prime hPp) hLogP2 _ h1 h2
        rw [pow_dvd_iff_le_emultiplicity, hIntegralAux, not_le] at h3
        norm_cast at h3
        exact h3.le.trans_eq (Nat.mul_comm _ _)
      · rw [Multiset.count_eq_zero.mpr hPs]
        exact Nat.zero_le _
    · exact Nat.zero_le _
  have hAN : Ideal.absNorm A ∣ l ^ (finrank ℚ F * m) :=
    abs_norm_span_nat_pow (F := F) l m ▸ map_dvd Ideal.absNorm hADvd
  obtain ⟨k, hk, hPowEstimate⟩ := (Nat.dvd_prime_pow hl).mp hAN
  rw [hIFactor, map_mul,
    padicValNat.mul (by rwa [Ne, Ideal.absNorm_eq_zero_iff]) (by rwa [Ne, Ideal.absNorm_eq_zero_iff]),
    hPowEstimate, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hAbsLogLe, add_zero]
  exact hk

end ArithmeticResults.DegreeTheory
