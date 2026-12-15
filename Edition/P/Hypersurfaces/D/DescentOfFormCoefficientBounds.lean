/- Reading edition
Combines extension field coefficient bounds, Galois matrix descent, and substitution
estimates to bound transformed coefficients over the original number field.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.AdditionalResults.F.FactorialDegreeGaloisExtension
import P.Hypersurfaces.I.IntegralCoefficientDescent

set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module

namespace SmoothHypersurfaces2.Vojta

namespace FormCoefficientDescent
open IntegralCoefficientDescent

theorem descent_product_le_pow {X a h u ρ e M : ℝ} {d s : ℕ} (x : 2 ≤ X) (l : d ≤ s) (h0 : 0 ≤ h) (a0 : 0 ≤ a) (u0 : 0 ≤ u) (hRhoNonneg17 : 0 ≤ ρ) (e0 : 0 ≤ e) (M0 : 0 ≤ M) (ha : a ≤ X) (hh : h ≤ X)
    (hu : u ≤ X) (hρ : ρ ≤ X) (he : e ≤ X) (hM : M ≤ X) : a * h * ((1 : ℕ) + u * ρ ^ 4 * h * (e * h) * M * (a * h ^ 2)) ^ d ≤ X ^ (2 + 13 * s) := by
  have x1 : 1 ≤ X := one_le_two.trans x
  have x0 : 0 ≤ X := zero_le_one.trans x1
  have p : u * ρ ^ 4 * h * (e * h) * M * (a * h ^ 2) ≤ X * X ^ 4 * X * (X * X) * X * (X * X ^ 2) := by gcongr
  have q : (1 : ℕ) + u * ρ ^ 4 * h * (e * h) * M * (a * h ^ 2) ≤ X ^ 13 := by
    have := mul_le_mul_of_nonneg_right x (pow_nonneg x0 12)
    rw [Nat.cast_one]
    linarith [one_le_pow₀ (n := 12) x1, show X * X ^ 4 * X * (X * X) * X * (X * X ^ 2) = X ^ 12 by ring, show X * X ^ 12 = X ^ 13 by ring]
  rw [pow_add, pow_mul, sq X]
  exact mul_le_mul (mul_le_mul ha hh h0 x0) ((pow_le_pow_left₀ (by positivity) q d).trans (pow_le_pow_right₀ (one_le_pow₀ x1) l)) (by positivity) (by positivity)

theorem normalize_with_positions (hSubst5 : SubstitutionLaws) (hValInt : ValuationIntegralityCriteria) (sh : SizeHeightComparison) (hValCov : ValuationChangeOfVariablesBounds) {n d c₃ : ℕ} (hd : 3 ≤ d)
    (h3 : ∀ (F : ComplexPolynomial n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
      (∀ g : GL (Fin n) ℂ, 3 ≤ d → HasCoeffAndGradientBounds d H F → HasCoeffAndGradientBounds d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c₃ * H ^ 2) ∧
        ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) → ∀ α, ‖(subst g F).coeff α‖ ≤ c₃ * H * B ^ d)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {c₄ : ℝ} (c0 : 0 ≤ c₄)
    (h4 : ∀ (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
      (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧ ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
      (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
        ∃ γ : GL (Fin n) K, ∀ i j, IntegralSize (c₄ * b * N * |(discr K : ℝ)| * B) (((g⁻¹).val * γ.val.map (algebraMap K L)) i j))
    (N D : ℕ) (H : ℝ) (F : MvPolynomial (Fin n) K) (h : GL (Fin n) L) (hN : 0 < N) (hD : 0 < D) (hDLeH : (D : ℝ) ≤ H) (hF : F.IsHomogeneous d) (hG : GoodReductionAwayFrom N F)
    (hT : ShiftChainCondition d D H (subst h.val (map (algebraMap K L) F))) : ∃ g : GL (Fin n) K, ∀ α,
      IntegralSize (c₃ * H * ((1 : ℕ) + c₄ * H * (d * H) * ((N : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ 2)) ^ d) ((subst g.val F).coeff α) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hH : (1 : ℝ) ≤ H := hD1.trans hDLeH
  have hF' : (map (algebraMap K L) F).IsHomogeneous d := hF.map _
  have hF0 : (subst h.val (map (algebraMap K L) F)).IsHomogeneous d := (hSubst5 n L _).2.2.1 _ _ hF'
  obtain ⟨γ, hγ⟩ := h4 h D (N * (d * D)) (c₃ * H ^ 2) hD (by positivity) (by
    intro σ i j
    let f : L →+* L := (σ : L →+* L)
    have hf : Function.Surjective f := σ.surjective
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin n) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have hUVal : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : subst u.val (subst h.val (map (algebraMap K L) F)) = map f (subst h.val (map (algebraMap K L) F)) := by
      rw [hUVal, subst_inv_mul_subst hSubst5, ((hSubst5 n L _).2.2.2.2.2.1 L f).1, e0]
    have hT' := shift_chain_condition_map_of_surjective f hf _ hT
    rw [← e1] at hT'
    constructor
    · refine (mem_all_valuation_iff_integral hValInt _).1 fun O => ?_
      exact ((hValCov n d L O _ hF0).2.2 u D hd (natCast_mem O D)
        (fun α => ⟨(mem_all_valuation_iff_integral hValInt _).2 (hT.1 α) O, (mem_all_valuation_iff_integral hValInt _).2 (hT'.1 α) O⟩) (hT.2.1 O) (hT'.2.1 O) i j).1
    · intro ι
      have h5 := hT'.2.2 ι
      rw [((hSubst5 n L _).2.2.2.2.2.1 ℂ ι).1] at h5
      exact (h3 _ H (hF0.map ι) hH).1 (Matrix.GeneralLinearGroup.map ι u) hd (hT.2.2 ι) h5 i j) (by
    intro O hO i j
    push_cast at hO
    obtain ⟨hN1, ha⟩ := valuation_eq_one_of_mul_eq_one O _ _ (natCast_mem O N) (mul_mem (natCast_mem O d) (natCast_mem O D)) hO
    have hg : GoodReduction3 O (map (algebraMap K L) F) :=
      good_reduction_map hSubst5 O _ F (hG _ (comap_valuation_eq_one O _ _ (by rw [map_natCast]; exact hN1)))
    have l1 := (hValCov n d L O _ hF').2.1 _ _ (natCast_mem O D) ((hValCov n d L O _ hF').1 hg)
    have hBoundO := (hValCov n d L O _ hF0).2.1 _ _ (natCast_mem O d) (hT.2.1 O)
    rw [mul_comm] at hBoundO
    have hMulProp := (hValCov n d L O _ hF').2.2 h _ hd (mul_mem (natCast_mem O d) (natCast_mem O D))
      (fun α => ⟨coeff_mem_of_good_reduction O _ hg α, (mem_all_valuation_iff_integral hValInt _).2 (hT.1 α) O⟩) l1 hBoundO i j
    exact ⟨mem_of_unit_mul_mem2 O _ _ ha hMulProp.1, mem_of_unit_mul_mem2 O _ _ ha hMulProp.2⟩)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((hSubst5 n K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← subst_inv_mul_subst hSubst5 h]
  constructor
  · exact (hSubst5 n L _).2.2.2.2.2.2.2.2.1 (integralClosure ℤ L).toSubring _ hT.1 (fun i j => (hγ i j).1) α
  · intro ι
    rw [← coeff_map, ((hSubst5 n L _).2.2.2.2.2.1 ℂ ι).1]
    have hHNonneg : (0 : ℝ) ≤ H := by linarith
    refine (h3 _ H (hF0.map ι) hH).2 _ _ (hT.2.2 ι).1 ?_ (fun i j => ?_) α
    · rw [Nat.cast_one]
      exact le_add_of_nonneg_right (by positivity)
    · refine ((hγ i j).2 ι).trans ?_
      have h7 : (D : ℝ) * D ≤ H * H := mul_le_mul hDLeH hDLeH (by positivity) hHNonneg
      have hMulLe := mul_le_mul_of_nonneg_left h7
        (show (0 : ℝ) ≤ c₄ * d * ((N : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ 2) by positivity)
      push_cast
      linarith

end FormCoefficientDescent

open IntegralCoefficientDescent in
theorem base_form_size_bound_of_descent : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → ValuationIntegralityCriteria → SizeHeightComparison → ScaledFormChainBound → ValuationChangeOfVariablesBounds → ComplexSubstitutionBounds2 → GaloisMatrixDescentBound → FormSizeBoundOverExtension → FormSizeBoundOverBase := by
  intro hPremise hMainLemma hSubst5 hValInt sh ⟨c₂, k₂, h2⟩ hValCov ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₀, k₀, h0⟩
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((hPremise f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((hPremise f g).2 a b).2.1
  refine ⟨fun σ => (c₂ σ + 3) * (c₀ σ + 1) + (c₃ σ + (c₄ σ + σ)) + (2 + 13 * σ), A (A (P (A k₂ (.const 3)) (A k₀ (.const 1))) (A k₃ (A k₄ .id)))
    (A (.const 2) (P (.const 13) .id)), fun σ n hn d hσ hd K _ _ N F hN hF hG => ?_⟩
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 σ n hn d hσ hd K N F hN hF hG
  obtain ⟨L', _, _, _, hLPrimeProp, hL'⟩ := IsGaloisClosure.embed2 _ L le_rfl
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hM : (1 : ℝ) ≤ (N : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have hH := hM.trans (hMainLemma (c₀ σ) 0 _ 0 0 _ 0 r1 hM).1
  have hFs : IsSmoothForm2 F := by
    obtain ⟨F₀, e, hs⟩ := hG ⊤ ((valuation_eq_one_iff_mem_and_inv2 _ _).2 ⟨Nat.cast_ne_zero.2 hN.ne', ValuationSubring.mem_top _,
      ValuationSubring.mem_top _⟩)
    rw [← e]
    exact ((hSubst5 n _ F₀).2.2.2.2.2.1 K _).2.2.2.2 hs
  have hF' : (map (algebraMap K L') F).IsHomogeneous d := hF.map _
  let g' : GL (Fin n) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : subst g'.val (map (algebraMap K L') F) = map (algebraMap L L') (subst g.val (map (algebraMap K L) F)) := by
    rw [((hSubst5 n L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨b, D, hb, hD, hDLeH, hT⟩ := h2 σ n hn d hσ (by omega) L (subst g.val (map (algebraMap K L) F)) _ hH
    ((hSubst5 n L _).2.2.1 _ _ (hF.map _)) ((hSubst5 n L _).2.2.2.2.1 g (((hSubst5 n K F).2.2.2.2.2.1 L _).2.2.2.2 hFs)) hS
  replace hT := hT L'
  have hb' : (b : L') ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  let h : GL (Fin n) L' := ⟨(b : L') • g'.val, (b : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [map_mul, map_C, map_pow, map_natCast, ← e1, ← (hSubst5 n L' _).2.2.2.1 _ _ _ hF'] at hT
  have u0 := zero_le_one.trans (hMainLemma (c₄ σ) 0 _ 0 0 1 0 r1 le_rfl).1
  obtain ⟨γ, hγ⟩ := FormCoefficientDescent.normalize_with_positions hSubst5 hValInt sh hValCov hd (h3 σ n hn d hσ) (mul_nonneg u0 (by positivity)) (h4 σ n hn K L') N D _ F h hN hD hDLeH hF hG hT
  refine ⟨γ, fun α => ⟨(hγ α).1, fun ι => ((hγ α).2 ι).trans (le_trans ?_ (hMainLemma _ 0 _ 0 _ _ 0 r1 hM).2.2.2.2.1)⟩⟩
  obtain ⟨hLeft, hRight⟩ := (hMainLemma (c₂ σ) (c₀ σ) _ _ _ _ 0 r1 hM).2.2.2.2.2.2.1 hL
  have hBoundOfLeDiscr := fun {c : ℕ} (l : c ≤ (c₂ σ + 3) * (c₀ σ + 1) + (c₃ σ + (c₄ σ + σ))) {x : ℝ} (a : 1 ≤ x) (b : x ≤ N * |(discr K : ℝ)|) =>
    (hMainLemma c _ _ _ 0 x _ r1 a).2.2.1 l le_rfl b
  have hLeOfCLe := fun {c : ℕ} (l : c ≤ (c₂ σ + 3) * (c₀ σ + 1) + (c₃ σ + (c₄ σ + σ))) => (hMainLemma 0 0 _ 0 c _ 0 r1 hM).2.1.trans (hBoundOfLeDiscr l hM le_rfl)
  have e : (c₂ σ + 3) * (c₀ σ + 1) = c₂ σ * (c₀ σ + 1) + 3 * (c₀ σ + 1) := add_mul _ _ _
  exact FormCoefficientDescent.descent_product_le_pow (Nat.cast_ofNat.symm.trans_le (hLeOfCLe (c := 2) (by omega))) hσ ((Nat.cast_nonneg D).trans hDLeH) (Nat.cast_nonneg _) u0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (zero_le_one.trans hM) (hLeOfCLe (by omega)) (hLeft.trans (hBoundOfLeDiscr (by omega) hM le_rfl)) (hBoundOfLeDiscr (by omega) le_rfl hM) ((Nat.cast_le.2 hL').trans (hRight.trans (hBoundOfLeDiscr (by omega) hM le_rfl)))
    (hLeOfCLe (by omega)) (hMainLemma _ 0 _ 0 0 _ 0 r1 hM).1

end SmoothHypersurfaces2.Vojta
