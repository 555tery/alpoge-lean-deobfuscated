/- Reading edition
Combines coefficient height estimates, a bivariate support bound, and enlargement of the
model size parameter to obtain a plane model with explicit height bounds.
-/

import P.NumberFields.C.CommonDenominatorWithHeightBounds
import P.Arithmetic.B.BoundedModelFromIntegralScaling

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination

private theorem ht_nonneg4 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem one_le_field_constant3 (K : Type) [Field K] [NumberField K] : 1 ≤ fieldConstant2 K := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_nonneg hd
  have h2 : 0 ≤ logRootDiscriminant K := div_nonneg (Real.log_nonneg hD) (by linarith)
  unfold fieldConstant2
  nlinarith

private theorem card_support_le_sq_of_total_degree_le {K : Type} [CommRing K] (G : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ toExponent2 ∈ G.support, ∀ k, toExponent2 k ≤ δ := fun toExponent2 hmo k =>
    ((Finsupp.le_degree k toExponent2).trans (MvPolynomial.le_totalDegree hmo)).trans hδ
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun toExponent2 => (toExponent2 0, toExponent2 1)) (fun toExponent2 hmo =>
            ?_) (fun a _ b _ hab => ?_)
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle toExponent2 hmo 0), Nat.lt_succ_of_le (hle toExponent2 hmo 1)⟩
        · simp only [Prod.mk.injEq] at hab
          ext k
          fin_cases k
          · exact hab.1
          · exact hab.2
    _ = (δ + 1) ^ 2 := by simp [sq]

private def weakenImportedModelBound {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ')
    (M : PlaneModel2.ImportedModel K δ Λ) : PlaneModel2.ImportedModel K δ Λ' :=
  { M with
    sized := by
      have w : ∀ P n, PlaneModel2.Sized2 (K := K) P n Λ → PlaneModel2.Sized2 P n Λ' := fun P n hP =>
        ⟨hP.1, fun i => ⟨(hP.2 i).1, fun j => ((hP.2 i).2 j).trans h⟩⟩
      exact ⟨w _ _ M.sized.1, w _ _ M.sized.2.1, w _ _ M.sized.2.2.1, w _ _ M.sized.2.2.2⟩ }

theorem exists_plane_model_with_height_bounds : planeModelHeightTransfer := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, y, hm0, -, hy⟩ := exists_bounded_common_denominator5 K _ G.support fun toExponent2 => G.coeff toExponent2
  set L := ∑ toExponent2 ∈ G.support, StatementData.ht (G.coeff toExponent2) + 2 * fieldConstant2 K with hLDef
  have hHNonneg : 0 ≤ H := (ht_nonneg4 _).trans (hH 0)
  have hfE := one_le_field_constant3 K
  have hS : ∑ toExponent2 ∈ G.support, StatementData.ht (G.coeff toExponent2) ≤ (δ + 1) ^ 2 * H := by
    calc ∑ toExponent2 ∈ G.support, StatementData.ht (G.coeff toExponent2) ≤ ∑ monomialIdx ∈ G.support, H :=
        Finset.sum_le_sum fun toExponent2 _ => hH toExponent2
      _ = G.support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ + 1) ^ 2 * H := by
        gcongr
        exact_mod_cast card_support_le_sq_of_total_degree_le G hδ
  have hS0 : 0 ≤ ∑ toExponent2 ∈ G.support, StatementData.ht (G.coeff toExponent2) := Finset.sum_nonneg fun toExponent2 _ => ht_nonneg4 _
  have hL : 0 ≤ L := by rw [hLDef]; linarith
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ toExponent2 ∈ G.support, MvPolynomial.monomial toExponent2 (y toExponent2)
  have hcoeff : ∀ toExponent2, G₀.coeff toExponent2 = if toExponent2 ∈ G.support then y toExponent2 else 0 := fun toExponent2 => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hMapEq12 : G₀.map (algebraMap (𝓞 K) K) = (m : K) • G := by
    ext toExponent2
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs with hmo
    · exact (hy toExponent2 hmo).1
    · rw [MvPolynomial.notMem_support_iff.mp hmo, map_zero, mul_zero]
  have hCoeffLog : ∀ toExponent2, Real.log (max 1 (house ((G₀.coeff toExponent2 : 𝓞 K) : K))) ≤ L := fun toExponent2 => by
    rw [hcoeff]
    split_ifs with hmo
    · exact (hy toExponent2 hmo).2
    · simpa [NumberField.house] using hL
  have hm : (m : K) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨M, Ω, _, _, C, y', g, hgen, hPrincipalSpec, hg, hGenusAux, hPeriod⟩ :=
    PlaneModel2.exists_model_with_coordinate_height_bound δ K i G H hδ hG hH G₀ m hm hMapEq12 L hL hCoeffLog
  have hsize : 5 * ((δ + 2 : ℕ) : ℝ) ^ 9 * (L + 1) ≤ ((δ + 2 : ℕ) : ℝ) ^ 16 * (H + fieldConstant2 K) := by
    have hDeltaNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hq : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := by nlinarith
    have hX : 0 ≤ H + fieldConstant2 K := by linarith
    have hLBound2 : L + 1 ≤ 3 * ((δ : ℝ) + 1) ^ 2 * (H + fieldConstant2 K) := by
      have h1 : ((δ : ℝ) + 1) ^ 2 * H ≤ 3 * ((δ : ℝ) + 1) ^ 2 * H := by nlinarith
      have h2 : 3 * fieldConstant2 K ≤ 3 * ((δ : ℝ) + 1) ^ 2 * fieldConstant2 K := by nlinarith
      rw [hLDef]
      linarith
    have h2 : (2 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hSixteenLe : (16 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ((δ : ℝ) + 2) ^ 4 := by gcongr
    have h1 : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hc : 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 7 := by
      have hs : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
      have hp : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
      calc 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 4 * ((δ : ℝ) + 2) ^ 2 := by
            gcongr
            linarith
        _ = ((δ : ℝ) + 2) ^ 6 := by ring
        _ ≤ ((δ : ℝ) + 2) ^ 7 := hp
    have hp : (0 : ℝ) ≤ ((δ : ℝ) + 2) ^ 9 := by positivity
    push_cast
    calc 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * ((δ : ℝ) + 1) ^ 2 * (H + fieldConstant2 K)) := by
          gcongr
      _ = ((δ : ℝ) + 2) ^ 9 * (15 * ((δ : ℝ) + 1) ^ 2) * (H + fieldConstant2 K) := by ring
      _ ≤ ((δ : ℝ) + 2) ^ 9 * ((δ : ℝ) + 2) ^ 7 * (H + fieldConstant2 K) := by gcongr
      _ = ((δ : ℝ) + 2) ^ 16 * (H + fieldConstant2 K) := by ring
  push_cast at hsize
  have hGenAux2 : (weakenImportedModelBound hsize M).ForGenericSequence i C y' := hgen
  exact ⟨weakenImportedModelBound hsize M, Ω, ‹_›, ‹_›, C, y', g, hGenAux2, hPrincipalSpec, hg, hGenusAux, hPeriod⟩

end ArithmeticCore.NumberFields
