/- Reading edition
Establishes compatibility of graph equations with coefficient maps, logarithmic house
estimates, Frobenius nonvanishing, bounded Bézout identities, and factorization over Witt
vectors.
-/

import P.NumberFields.W.WittGraphRadicalBoundParameters
import P.Arithmetic.B.BinaryShearsAndBoundedBezoutIdentities
import P.Arithmetic.B.BinaryFormEvaluationAndPrimeLoss
import P.Arithmetic.S.StageEstimatesAndWittFormSplitting

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open MvPolynomial

theorem map_graph_witt_family : GraphWittFamilyMap := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [auxiliaryPolynomialSystem, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end ArithmeticCore.NumberFields.CoordDual

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open NumberField ArithmeticCore.HeightElimination

variable {F : Type} [Field F] [NumberField F]

private theorem max_one_house_pos (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem max_one_mul_le {u v : ℝ} (hWitness : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hWitness (zero_le_one.trans (le_max_left _ _)))

private theorem logHouse_mul_le (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := by
  unfold logHouse
  rw [← Real.log_mul (max_one_house_pos _).ne' (max_one_house_pos _).ne']
  refine Real.log_le_log (max_one_house_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (max_one_mul_le (house_nonneg _))

private theorem abs_norm_le_house_pow (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem logNorm_le_logHouse (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2 integerLogHeight logHouse
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_norm_le_house_pow x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem log_house_product_and_norm_bounds : LogHouseProductAndNormBounds := fun _ _ _ x y => ⟨logHouse_mul_le x y, logNorm_le_logHouse x⟩

end ArithmeticCore.NumberFields.CoordDual

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace FrobeniusPowerNonvanishing

theorem ev_frobeniusLift_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : CoordinateFamily p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [wittFrobeniusSubstitution, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_zero_ne_zero_of_isUnit2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end FrobeniusPowerNonvanishing

theorem frobenius_power_eval_ne_zero : FrobeniusPowerNonvanishing := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, FrobeniusPowerNonvanishing.ev_frobeniusLift_X]
  exact pow_ne_zero _ (pow_ne_zero _ (FrobeniusPowerNonvanishing.coeff_zero_ne_zero_of_isUnit2 ha))

end ArithmeticCore.NumberFields.CoordDual

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.SquarefreeHomogeneousForm

theorem exists_bounded_shear_bezout : BoundedShearBezout := by
  intro F _ _ q j G B hq hG hsq hDegree hB hNonsing
  have hShearEq : shearPolynomial j G = shearMatrix (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hMapEq12, -⟩ := shear_identities (𝓞 F) (j : 𝓞 F) G
  have hSquarefree : Squarefree (map (algebraMap (𝓞 F) F) (shearPolynomial j G)) := by
    rw [hShearEq, hMapEq12, map_natCast]
    exact squarefree_shear_of_identities shear_identities F _ _ hsq
  exact binary_bezout_from_univariate_bounds dehomogenize_coeff_and_map dehomogenize_degree_and_separable separable_bezout_height_bound F q (shearPolynomial j G) B hq
      (hhom q hG) hSquarefree hDegree hB hNonsing

end ArithmeticCore.NumberFields.CoordDual

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open MvPolynomial ArithmeticCore.SquarefreeHomogeneousForm

namespace WittFactorizationOfBezout

theorem eval_zero_one_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end WittFactorizationOfBezout

open WittFactorizationOfBezout in
theorem exists_witt_factorization : WittFactorizationOfBezout := by
  intro F _ _ p _ σ q G hGProp u w hq hG hrel hg hΔ
  have hEvalMap : evalBinaryForm (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_zero_one_map σ G
  have hMapEq12 : u.map σ * dehomogenizeAtFirstOne (map σ G) + w.map σ * Polynomial.derivative
      (dehomogenizeAtFirstOne (map σ G)) =
      Polynomial.C (σ hGProp) := by
    rw [DehomogenizationIdentities.dehomogenize_first_map, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := witt_form_splitting p q (map σ G) hq (hG.map σ) (hEvalMap ▸ hg) (σ hGProp) (u.map σ)
      (w.map σ) hΔ hMapEq12
  exact ⟨θ, hinj, by rw [hfac, hEvalMap]; rfl⟩

end ArithmeticCore.NumberFields.CoordDual

end
