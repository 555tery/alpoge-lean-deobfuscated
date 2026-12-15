/- Reading edition
Combines a denominator estimate, a tame conductor comparison and a height hypothesis to
bound exceptional j-invariants and prove finiteness for fixed allowed primes.
-/

module

public import P.Consequences.E.EllipticGaloisImageBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma one_le_one_add_log_abs_discr2 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma conductor_two_sum_le_set_log_norm (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp2 v W ≤ 1) :
    logConductorTwoSupport W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logConductorTwoSupport
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v hWitness ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra hMem
    have h2 : condExp2 v W ≠ 2 := by have := hS v hMem; omega
    simp [Function.mem_support, h2] at hWitness

private lemma exceptional_j_height_of_three_bounds (hR : ExceptionalDenominatorBound) (hT : TameConductorComparison)
    (hIndexJ : UniformFieldJHeightBound) :
    ExceptionalJHeightBound := by
  intro d
  obtain ⟨C, hC⟩ := hR
  obtain ⟨A, hA⟩ := hIndexJ (1 / 200) (by norm_num) d
  refine ⟨8 * (7 * |C| + |A|), fun F _ _ hd W p hΔ hp hComboSwap13 hPowLe ↦ ?_⟩
  have hl := one_le_one_add_log_abs_discr2 (F := F)
  have hJProperty := hA F hd W hΔ
  set l := 1 + log |(discr F : ℝ)|
  have hh := ht_nonneg (jInv2 W)
  have hSplitData := hC F W p hΔ hp (by omega) hPowLe
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ hComboSwap13
  have hRatioBound : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hRatioMul3 := mul_le_mul_of_nonneg_right hRatioBound hh
  have hKeyIneq : |C| ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl
  have hlBound : A * l ≤ |A| * l := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hAbsMulNonneg : 0 ≤ |A| * l := mul_nonneg (abs_nonneg A) (by linarith)
  linarith [le_abs_self C, abs_nonneg C]

theorem exceptional_j_height_and_finiteness : EstimatesImplyExceptionalJBounds := by
  intro hR hT hIndexJ
  have hModular := exceptional_j_height_of_three_bounds hR hT hIndexJ
  refine ⟨hModular, fun F _ _ S ↦ ?_⟩
  obtain ⟨A, hA⟩ := hModular (finrank ℚ F)
  set B := 85 * ((∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
    A * (1 + log |(discr F : ℝ)|) with hBDef
  refine (finite_setOfPred_logHeight₁_le F (finrank ℚ F * B)).subset ?_
  rintro _ ⟨W, p, hΔ, rfl, hS, hp, hComboSwap13, hPowLe⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := hA F rfl W p hΔ hp hComboSwap13 hPowLe
  have hS' := conductor_two_sum_le_set_log_norm W S hS
  have hHeight : ht (jInv2 W) ≤ B := by rw [hBDef]; linarith
  exact (div_le_iff₀' hd).mp hHeight

end ArithmeticResults
