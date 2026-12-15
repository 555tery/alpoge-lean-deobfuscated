/- Reading edition
Factors conjugated torus pairs into four torus actions and composes geometric
approximation estimates using the Teichmüller lift of −1 for odd primes.
-/

import P.NumberFields.W.WittProductApproximationReductionsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

namespace TorusPairApproximationOfShears

theorem geometric_approx_smul_trans {p : ℕ} {L : Type} [CompleteValuedLattice L] {e f : ℕ → ValPreservingAut L} {x : ℕ → Filtration2 L} {y z : Filtration2 L}
    (h : HasGeometricApproximation p (fun D => e D • x D) y) (h' : HasGeometricApproximation p (fun D => f D • y) z) :
    HasGeometricApproximation p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_neg_one_of_ne_two2 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PrimeFieldClosure p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PrimeFieldClosure p) * WittVector.teichmuller p (-1 : PrimeFieldClosure p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : ResidueClosureWittVectors p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PrimeFieldClosure p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem quadraticRootUnit_neg_one (D : ℕ) : inverseFrobeniusUnit D (-1 : (PrimeFieldClosure p)ˣ) = -1 :=
  Units.ext (by simp [inverseFrobeniusUnit])

variable {W : ResidueClosureModel p} {n : ℕ}

theorem torusPair_eq_signed_shears (L : ZMod (p ^ n) → GradingRep W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PrimeFieldClosure p)ˣ) :
    unitAction2 (conjugatedTorusPair L D w (inverseIterateFrobenius D (u : PrimeFieldClosure p))) =
      unitAction2 ((L 0).tor p D (inverseFrobeniusUnit D u⁻¹)) * unitAction2 ((L (w * 2⁻¹)).tor p D (inverseFrobeniusUnit D (-1))) *
        unitAction2 ((L 0).tor p D (inverseFrobeniusUnit D (-1))) * unitAction2 ((L 0).tor p D (inverseFrobeniusUnit D u)) := by
  have h : inverseIterateFrobenius D (u : PrimeFieldClosure p) ≠ 0 := (inverseFrobeniusUnit D u).ne_zero
  have hu : Units.mk0 (inverseIterateFrobenius D (u : PrimeFieldClosure p)) h = inverseFrobeniusUnit D u := Units.ext rfl
  have hi : inverseFrobeniusUnit D u⁻¹ = (inverseFrobeniusUnit D u)⁻¹ := map_inv (Units.map _) u
  unfold conjugatedTorusPair
  simp only [h, ↓reduceDIte]
  rw [hu, torusReflectionPair, hi, quadraticRootUnit_neg_one]
  simp only [map_mul, map_inv, mul_assoc]

end TorusPairApproximationOfShears

open TorusPairApproximationOfShears in
theorem torus_pair_approximation_of_shears : TorusPairApproximationOfShears := by
  intro p _ _ W n ζ ξ V L hp hL hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : inverseIterateFrobenius D (0 : PrimeFieldClosure p) = 0 := map_zero _
    beta_reduce
    simp only [root, conjugatedTorusPair_zero, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact ControlledApprox.refl2 _ le_rfl
  · set u := Units.mk0 t ht
    have step := geometric_approx_smul_trans (geometric_approx_smul_trans (geometric_approx_smul_trans (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PrimeFieldClosure p) from rfl, torusPair_eq_signed_shears, mul_smul, mul_smul, mul_smul]
    · have hframe : IsFrame2 (pairRow (y + WittVector.teichmuller p t * (w.val : ResidueClosureWittVectors p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [pairRow] at h1
      refine hL.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [pairRow]
      · simp only [pairRow, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, teichmuller_neg_one_of_ne_two2 hp]
        rw [show (u : PrimeFieldClosure p) = t from rfl]
        have hTeichMulInv : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : ResidueClosureWittVectors p) ^ n ∣ (w.val : ResidueClosureWittVectors p) - 2 * ((w * 2⁻¹).val : ResidueClosureWittVectors p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (ResidueClosureWittVectors p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTeichMulInv

end ArithmeticCore.NumberFields.AuxiliaryEstimates
