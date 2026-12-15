/- Reading edition
Combines iterated Frobenius coefficient identities with estimates for finite Teichmüller
sums to approximate Witt translations by torus products with error bounded by c/pᴰ.
-/

import P.NumberFields.W.WittProductApproximationReductionsPart2
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace WittTranslationApproximation

variable {p : ℕ} [Fact p.Prime]

theorem iterate_inv_frobenius_pow (j : ℕ) (s : PrimeFieldClosure p) : (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j]
    (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem iterate_frobenius_coeff2 (k j : ℕ) (x : ResidueClosureWittVectors p) :
    ((WittVector.frobenius : ResidueClosureWittVectors p →+* ResidueClosureWittVectors p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem inverse_frobenius_coeff_of_iterate {m D j : ℕ} (hj : j ≤ m) {x z : ResidueClosureWittVectors p}
    (hx : (WittVector.frobenius : ResidueClosureWittVectors p →+* ResidueClosureWittVectors p)^[D + m] x = z) :
    inverseIterateFrobenius D ((frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [inverseIterateFrobenius, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    iterate_frobenius_coeff2, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, iterate_inv_frobenius_pow]

theorem zmod_prime_pow_val_cast {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : ResidueClosureWittVectors p) =
    (p : ResidueClosureWittVectors p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem is_frame_pair_row4 [NeZero p] (y : ResidueClosureWittVectors p) : IsFrame2 (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [pairRow] at h0

variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n} {V : Bool →
    SampleDomain → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → GradingRep W.M}

theorem approx_teichmuller_sum_action (hU : TorusTranslationApproximation ξ V L) (a : Unit × Fin n →
    ℝ≥0) (l : List (ZMod (p ^ n) × PrimeFieldClosure p)) (y : ResidueClosureWittVectors p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (unitAction2 (l.map fun q => conjugatedTorusPair L D q.1
        (inverseIterateFrobenius D q.2)).prod • ξ V (pairRow y) a)
      (ξ V (pairRow (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : ResidueClosureWittVectors p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using ControlledApprox.refl2 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : ResidueClosureWittVectors p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hDFirst hDSecond
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : ResidueClosureWittVectors p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hDFirst.smul _).trans hDSecond

end WittTranslationApproximation

open WittTranslationApproximation in
theorem witt_translation_approximation : WittTranslationApproximation := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PrimeFieldClosure p := fun j => (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := approx_teichmuller_sum_action hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : ResidueClosureWittVectors p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : ResidueClosureWittVectors p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zmod_prime_pow_val_cast j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : ResidueClosureWittVectors p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have hXiEq : ξ V (pairRow (y + z)) a = ξ V (pairRow (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p :
      ResidueClosureWittVectors p) ^ i)) a := by
    refine hT.congr V _ _ a hV (is_frame_pair_row4 _) fun _ b => ?_
    cases b
    · simp [pairRow]
    · simpa [pairRow, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [hXiEq, ← sum_eq]
  convert hD using 3
  rw [wittTorusProduct, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, inverse_frobenius_coeff_of_iterate (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
