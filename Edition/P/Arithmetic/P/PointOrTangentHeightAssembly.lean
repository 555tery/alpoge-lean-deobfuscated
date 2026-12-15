/- Reading edition
Combines the dual derivation, state bound, weighted reduction, size bounds and maximal
state results with an elementary linear inequality to derive the point-or-tangent height
bound from a weighted minor bound.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open NumberField Height MvPolynomial Module HeightFunctions

namespace PointOrTangentAssembly

theorem log_abs_discr_nonneg32 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem coeff_height_nonneg {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ coeffHeight2 ρ :=
  logHeight_nonneg _

theorem single_complement_iff_ne {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
    P t ↔ t ≠ (s 0).1 := by
  constructor
  · intro h he
    exact (s 0).2 (he ▸ h)
  · intro h
    by_contra hP
    apply h
    have he := s.apply_symm_apply ⟨t, hP⟩
    rw [Subsingleton.elim (s.symm ⟨t, hP⟩) 0] at he
    exact (congrArg Subtype.val he).symm

theorem height_budget_combine_le {k U q a b hc hz P L bN bL cN c1_2 : ℝ} (hc0 : 0 ≤ hc) (hZero : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (hA7 : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ c1_2) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + c1_2 := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 hA7
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab hZero
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end PointOrTangentAssembly

open PointOrTangentAssembly in
theorem point_or_tangent_assembly : PointOrTangentAssembly := by
  intro hDE hDVAux hGAux3 hStep12 hSat2 hUS hKSpec3 hBAux8 hFAux hSAux5 hMLe4 hMLe unitEdge 𝒟 e B C hGEstimate3 n ι τ F _ _ _ _ Λ ρ z hdeg hPrincipalSpec hι hτ hhom hΛ hZeroTerm
  classical
  obtain ⟨hCard17, hUpper⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, hTermLeSup, hmax⟩ := hMLe4 _ F Sum.isLeft (Sum.elim (supportCoeffs ρ) z) e (expandedSystemSize n)
  obtain ⟨v, hWitness⟩ := hDE _ F _ _ _ S
  have hValBound4 : j ≤ expandedSystemSize n := hTermLeSup ▸ S.D.card_le_univ.trans hCard17
  have hLogLe28 : expandedSystemSize n ≤ iteratedTagCoordMap e (expandedSystemSize n) j := hSAux5.1 _ _ _
  have hEvalZero31 : ∀ i, aeval (Sum.elim (supportCoeffs ρ) z) (universalRelation3 ρ i) = 0 := fun i =>
    (hKSpec3 ι τ F ρ z 0 i).1.trans (hZeroTerm i)
  obtain ⟨htan, hNormSpec3⟩ := hMLe _ F Sum.isLeft _ e (expandedSystemSize n) j S v ι (universalRelation3 ρ) hWitness hTermLeSup hmax hUpper hEvalZero31
  have hTransport := (hGAux3 unitEdge 𝒟 e B C hGEstimate3 _ F Sum.isLeft (Sum.elim (supportCoeffs ρ) z) _ S v (Sum.inr '' Λ) hWitness
    (hPrincipalSpec.imp_right fun h => by rw [h, Set.image_empty]) (hCard17.trans hLogLe28) hdeg
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left hNormSpec3
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (coeff_height_nonneg ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, hSpan⟩ := hStep12 hDVAux _ τ F (supportCoeffs ρ) z _ S v Λ hWitness hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := hSat2 _ τ F (supportCoeffs ρ) z _ S (s 0) (hCard17.trans hLogLe28) hs0 (fun t => single_complement_iff_ne s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (coeff_height_nonneg ρ) (Nat.cast_nonneg _)))
    exact_mod_cast hSAux5.2.2.1 _ _ (hSAux5.2.1 e _ j _ hValBound4)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have hVanish : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have hRestrict2 := (hDVAux _ F Sum.isLeft _ _ S v hWitness).1 _ hVanish rfl
      have h := (hKSpec3 ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => hRestrict2 _ rfl)
      rw [htan _ hVanish rfl i] at h
      exact h.symm
    · have hFrameEstimate := hFAux _ τ F (supportCoeffs ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := hBAux8 _ τ F (supportCoeffs ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at hTransport
      refine hSpan.trans (hTransport.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ expandedSystemSize n := by
        rw [Fintype.card_sum] at hCard17
        exact_mod_cast (Nat.le_add_right _ _).trans hCard17
      have hnN : (n : ℝ) ≤ iteratedTagCoordMap e (expandedSystemSize n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((hSAux5.2.2.2.2 n).trans hLogLe28)
      have hab : (1 / (iteratedTagCoordMap e (expandedSystemSize n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hA7 : (1 / (iteratedTagCoordMap e (expandedSystemSize n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (iteratedTagCoordMap e (expandedSystemSize n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (iteratedTagCoordMap e (expandedSystemSize n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast hSAux5.2.2.2.1 e B n _ j hValBound4
      have hC : (C (iteratedTagCoordMap e (expandedSystemSize n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast hSAux5.2.2.2.1 e C n _ j hValBound4
      have key := height_budget_combine_le (q := q) (P := blockRadical (fun _ => ()) Λ z) (logHeight_nonneg (supportCoeffs ρ))
        (logHeight_nonneg z) (log_abs_discr_nonneg32 F) hκ hA7 hab hB hC
      have hc : logHeight (supportCoeffs ρ) = coeffHeight2 ρ := rfl
      rw [hc] at key hFrameEstimate ⊢
      linarith

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
