/- Reading edition
Uses denominator clearing and Frobenius compatibility to transfer polynomial vanishing at
scaled number field coordinates to Witt vector evaluations.
-/

import P.NumberFields.A.ArithmeticTupleCompatibilityStatementsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2

namespace ScaledLiftCompatibility

theorem pow_mul_prod_eq_prod_scaled_pow {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem is_unit_prime_cast_of_ne {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : IsUnit (q :
    ResidueClosureWittVectors p) := by
  have : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : ResidueClosureWittVectors p).coeff 0 = (q : PrimeCoordinates.PrimeFieldClosure p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem cast_pow_mul_iterate_frobenius {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : ResidueClosureWittVectors p) :
    (q : ResidueClosureWittVectors p) ^ a * (⇑(WittVector.frobenius (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)))^[m] ((q : ResidueClosureWittVectors p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul, map_pow, map_natCast]

theorem eval_map_eq_zero_of_scaled_root {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* ResidueClosureWittVectors p) (q : ℕ) (hq : IsUnit (q : ResidueClosureWittVectors p)) (hQNonneg2 :
        (q : F) ≠ 0) (y : ι → 𝓞 F) (e : ι → ℕ)
    (z : ι → ResidueClosureWittVectors p) (P : MvPolynomial ι (𝓞 F)) (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : ResidueClosureWittVectors p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with hDDef
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d * ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hNSpec
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hNSpec, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), pow_mul_prod_eq_prod_scaled_pow (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ hQNonneg2)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : ResidueClosureWittVectors p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, hNSpec, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : ResidueClosureWittVectors p) ^ D), pow_mul_prod_eq_prod_scaled_pow (q :
        ResidueClosureWittVectors p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem eval_natCast_map_comm {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ) (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end ScaledLiftCompatibility

open ScaledLiftCompatibility in
theorem scaled_lift_compatibility_holds : ScaledLiftCompatibility := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have hQNonneg2 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => eval_map_eq_zero_of_scaled_root σ q (is_unit_prime_cast_of_ne hq hpq) hQNonneg2 y e z (ρ c) (hρ c) hz⟩
  rw [vertexWittFamily, CoordinateFamily.iterateFrobenius2, cast_pow_mul_iterate_frobenius]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [inputTupleValue, integralInputTuple, inputDenominatorExp]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [inputTupleValue, integralInputTuple, inputDenominatorExp]
    · exact hz _
    · simp only [inputTupleValue, integralInputTuple, inputDenominatorExp]
      split_ifs
      · exact hz m
      · simp
    · simp [inputTupleValue, integralInputTuple, inputDenominatorExp]
  · simp only [inputDenominatorExp, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [inputTupleValue, integralInputTuple, apply_ite σ, -eval_map, eval_natCast_map_comm]

end ArithmeticCore.NumberFields.PrimeSelectionBound
