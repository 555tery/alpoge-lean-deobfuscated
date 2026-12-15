/- Reading edition
Combines a logarithmic house bound for integer subtraction with injectivity of reduction
modulo primes larger than twice the integer bound.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

private theorem logHouse_sub_int_le (hF : LogNormAndHouseBounds) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : logHouse (s - (N : 𝓞 F)) ≤ logHouse s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, hNegProp, -⟩ := hF s (-(N : 𝓞 F))
  have hAbsNLeH : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hHLeExp : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (hAbsNLeH.trans hHLeExp)
  rw [sub_eq_add_neg]
  linarith

private theorem eq_of_zmod_eq_of_abs_le {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨hLower, hUpper⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem bounded_integer_reduction_estimate : BoundedIntegerReduction := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hRed⟩ := S.additionLawsExistIff.saturated_of_lift_base.red C
  have hTwoKRNonneg : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : logWeightedSumBound g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hTwoKRNonneg)⟩
  have m1 := L.bound_of_rel hfg hg' S.inv_sq_pos
  have hSizeLe : ∀ v, logNorm2 (s - (N v : A.CoordPolynomial)) ≤ T := fun v =>
    (hF (s - (N v : A.CoordPolynomial)) 0).2.1.trans ((logHouse_sub_int_le hF s (C.le v)).trans hT)
  have hAll := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.CoordPolynomial))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (hSizeLe v)
  have hInjMod : S.ForMostGoodPrimes 0 fun P : A.pairConsistencyIndicator => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (eq_of_zmod_eq_of_abs_le (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and hInjMod hAll) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : ResidueClosureWittVectors P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hRed P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end ArithmeticCore.NumberFields.SlopeEstimates
