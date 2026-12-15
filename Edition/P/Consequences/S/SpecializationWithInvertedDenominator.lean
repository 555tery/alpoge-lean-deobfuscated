/- Reading edition
Constructs a partial evaluation map realizing a polynomial specialization whose domain
contains the inverse of a chosen polynomial value remaining nonzero after specialization.
-/

module
public import P.Consequences.G.GenericFramesAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CodimensionTwoHeightTransfer
open MvPolynomial

theorem exists_point_of_specialization_ne {k K F n : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (ξ : n → K) (x : n → F) (hx : ∀ p : MvPolynomial n k, aeval ξ p = 0 → aeval x p = 0)
    (q : MvPolynomial n k) (hq : aeval x q ≠ 0) :
    ∃ z : ArithmeticCore.V.RationalPoint2 K F, (aeval ξ q)⁻¹ ∈ z.A ∧ ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A ∧
        z.val (aeval ξ p) = aeval x p := by
  classical
  have hEvalQNe2 : aeval ξ q ≠ 0 := fun h => hq (hx q h)
  let L := Localization.Away q
  let evalLift2 : L →+* K := IsLocalization.Away.lift q (g := (aeval ξ).toRingHom) (isUnit_iff_ne_zero.mpr hEvalQNe2)
  let evalLiftX : L →+* F := IsLocalization.Away.lift q (g := (aeval x).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  have hY : ∀ a, evalLift2 (algebraMap _ L a) = aeval ξ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hX : ∀ a, evalLiftX (algebraMap _ L a) = aeval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hKer : RingHom.ker evalLift2.rangeRestrict ≤ RingHom.ker evalLiftX := by
    intro h hh
    rw [RingHom.mem_ker] at hh ⊢
    have hh' : evalLift2 h = 0 := by
      have := congrArg Subtype.val hh
      simpa using this
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj q h
    have hYAux3 := congrArg evalLift2 ha
    have hXStep := congrArg evalLiftX ha
    rw [map_mul, hh', zero_mul, hY] at hYAux3
    have ha0 : aeval x a = 0 := hx a hYAux3.symm
    rw [map_mul, map_pow, hX, hX, ha0] at hXStep
    exact (mul_eq_zero.mp hXStep).resolve_right (pow_ne_zero _ hq)
  let φ : evalLift2.range →+* F := evalLift2.rangeRestrict.liftOfSurjective evalLift2.rangeRestrict_surjective ⟨evalLiftX, hKer⟩
  have hφ : ∀ a, φ (evalLift2.rangeRestrict a) = evalLiftX a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ _ a
  refine ⟨⟨evalLift2.range, φ⟩, ⟨IsLocalization.Away.invSelf q, ?_⟩, fun p => ⟨⟨algebraMap _ L p, hY p⟩, ?_⟩⟩
  · have h1 : aeval ξ q * evalLift2 (IsLocalization.Away.invSelf q) = 1 := by
      rw [← hY, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_right h1
  · have hmem : aeval ξ p ∈ evalLift2.range := ⟨algebraMap _ L p, hY p⟩
    simp only [ArithmeticCore.V.RationalPoint2.val, dif_pos hmem]
    have : (⟨aeval ξ p, hmem⟩ : evalLift2.range) = evalLift2.rangeRestrict (algebraMap _ L p) :=
      Subtype.ext (hY p).symm
    rw [this, hφ, hX]

end ArithmeticResults.LogCotangent2.CodimensionTwoHeightTransfer
