/- Reading edition
Identifies embedded homogenized Witt coefficients with relation coordinates, transfers
vanishing at solutions, and bounds the weights of embedded homogeneous polynomials.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.W.WittSystemEmbeddingCompatibility

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open D (hInitialBound3 twoCoordinateWittTriple depthTwo wittConstCoeff boundedPolyCount_bound embedWittCoordinates
    firstThreeWittCoeffs firstThreeIndices)

namespace WittRelationCoordinateBounds

section PrimeField
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem embed_homogenized_witt_coeff (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) (i : ℕ) :
    embedWittCoordinates K (homogenizedWittCoeff p K a N G i) = (wittRelationValues p K a N G m0 0).coeff i := by
  have h : embedWittCoordinates K (homogenizedWittCoeff p K a N G i) = (WittVector.map (embedWittCoordinates K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (weightedHomogenize a N G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (embedWittCoordinates K).toRingHom ∘ twoCoordinateWittTriple p K =
      wittVariables p depthTwo K ∘ firstThreeIndices :=
    funext fun j => D.map_wittEmbed_genericWitt j
  rw [h, MvPolynomial.eval₂_comp_left, D.map_wittEmbed_comp_map_C, hu, wittRelationValues, ← MvPolynomial.eval₂_rename]
  rfl

theorem system_one_coeff_zero (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    (wittRelationValues p K a N G m0 1).coeff 0 = MvPolynomial.C (wittConstCoeff m0) -
      (MvPolynomial.X (boundedPolyCount_bound 3 0) * MvPolynomial.X (boundedPolyCount_bound 0 0) +
          MvPolynomial.X (boundedPolyCount_bound 4 0) * MvPolynomial.X (boundedPolyCount_bound 2 0)) := by
  have hc : ∀ x : WittVector p (CoordPolynomial K depthTwo), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : rho2 a N G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittRelationValues, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

theorem eval_homogenized_witt_coeff_zero (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (rho2 a N G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (firstThreeWittCoeffs ζ) (homogenizedWittCoeff p K a N G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (firstThreeWittCoeffs ζ))).comp (WittVector.map (MvPolynomial.C :
      K →+* hInitialBound3 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (firstThreeWittCoeffs ζ) (homogenizedWittCoeff p K a N G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (firstThreeWittCoeffs ζ)) (twoCoordinateWittTriple p K j))
          (weightedHomogenize a N G)).coeff i := by
    rw [homogenizedWittCoeff, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ firstThreeIndices) (weightedHomogenize a N G) = 0 := by
    rw [← MvPolynomial.eval_rename]
    exact hζ
  have e3 := D.eval_truncate_eq 2 (weightedHomogenize a N G)
    (fun j => WittVector.map (MvPolynomial.eval (firstThreeWittCoeffs ζ)) (twoCoordinateWittTriple p K j))
        (ζ ∘ firstThreeIndices) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [D.twoCoordinateWittTriple, firstThreeWittCoeffs]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, e3, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end PrimeField

theorem wittEmbed_mem_weightAtMost {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ) (w : Fin 3 × Fin 2 → ℕ) (c : ℝ)
    (hω : ∀ v : Fin 3 × Fin 2, ω (firstThreeIndices v.1) * coordWeight p (boundedPolyCount_bound
        (firstThreeIndices v.1) v.2) ≤ (w v : ℝ) / c)
    {e : ℕ} {P : hInitialBound3 K} (hP : P.IsWeightedHomogeneous w e) :
    embedWittCoordinates K P ∈ weightAtMost p depthTwo K ω ((e : ℝ) / c) := by
  rw [weightAtMost, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => boundedPolyCount_bound (firstThreeIndices v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, indexWeight, D.weight_map_domain4, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem weighted_coordWeight_eq_div_prime (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (hN : (N : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a N (firstThreeIndices v.1) * coordWeight p (boundedPolyCount_bound (firstThreeIndices v.1) v.2) =
        (level2 (homogenizationWeights a N) p v : ℝ) / (p * (2 * N)) := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, homogenizationWeights, level2, firstThreeIndices, boundedPolyCount_bound,
      coordWeight] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem unit_coordWeight_le_div_prime (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (hN : 1 ≤ N) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (firstThreeIndices v.1) * coordWeight p (boundedPolyCount_bound (firstThreeIndices v.1) v.2) ≤
        (level2 (homogenizationWeights a N) p v : ℝ) / p := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < p := lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)
  have h0 : ∀ l, coordWeight p (boundedPolyCount_bound l 0) = 1 / p := fun l => by
    simp only [coordWeight, boundedPolyCount_bound, D.depthTwo, Fin.val_zero, zero_add, pow_one]; field_simp
  have h1 : ∀ l, coordWeight p (boundedPolyCount_bound l 1) = 1 := fun l => by
    simp only [coordWeight, boundedPolyCount_bound, D.depthTwo, Fin.val_one]; field_simp
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [homogenizationWeights, level2, firstThreeIndices, h0, h1] <;>
    first | done | (rw [div_le_div_iff_of_pos_right hpos]; nlinarith) | nlinarith |
      (rw [le_div_iff₀ hpos]; nlinarith) | (rw [div_le_iff_of_pos hpos]; nlinarith) |
      (field_simp; nlinarith)

end WittRelationCoordinateBounds

open WittRelationCoordinateBounds in
theorem witt_relation_embedding_properties : WittRelationCoordinateBounds := by
  intro p _ K _ a N G m0 ζ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun i _ => embed_homogenized_witt_coeff a N G m0 i, system_one_coeff_zero a N G m0, D.ev_wittEmbed_eq_eval_proj ζ,
    fun h i hi => eval_homogenized_witt_coeff_zero a N G m0 ζ h i hi, fun ha hN e P hP => ⟨?_, ?_⟩, D.frobenius_X_zero⟩
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact wittEmbed_mem_weightAtMost _ _ _ (fun      v => (weighted_coordWeight_eq_div_prime a N p hp hN' v).le) hP
  · exact wittEmbed_mem_weightAtMost _ _ _ (unit_coordWeight_le_div_prime a N p hp ha hN) hP

end ArithmeticCore.EffectiveDiophantineBounds
