/- Reading edition
Proves monotonicity of Witt lifting conditions and bounds heights of evaluated polynomial
quotients in number fields using explicit coefficient and input height estimates.
-/

import P.Vojta.D.DegreeOneHeightAlgebraicityInputs
import P.Vojta.G.GrowthIterateAndLiftBounds
import P.Vojta.S.SpecializationOfClearedSubstitutions
import P.Vojta.F.FrobeniusRelationsAndHouseBounds

section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.WittPolynomialInputs
  ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

namespace LiftingBoundStep

theorem weightAtMost_mono12 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    weightAtMost p (fun _ : ν => n) K 1 (k : ℝ) ≤ weightAtMost p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem relationSpace_mono9 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weightAtMost_mono12 h))

theorem hasWeightedAuxiliarySubspace_mono2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : IsLiftData p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    IsLiftData p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hHNonneg, hHStep, hH⟩ := h
  refine ⟨𝒳, h1.trans (weightAtMost_mono12 hk), h2, fun Q hQ => ?_, H, hHNonneg, hHStep,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (relationSpace_mono9 _ hk) _) (weightAtMost_mono12 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weightAtMost_mono12 hk hB, SetLike.le_def.1
      (mul_le_mul' (relationSpace_mono9 _ hk) (weightAtMost_mono12 hk)) hB'⟩

theorem polynomial_bound_mono {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end LiftingBoundStep

end ArithmeticCore.V.Vojta.TransferCertificate

end

end

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.WittPolynomialInputs
  ArithmeticCore.V.QuotientAndDeterminantSizeBounds Height
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

namespace QuotientHeightStep

def univariateHeightBound (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem polynomial_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem periodRepresentationBound_mono3 {γ ι ζ φ : Type} {𝒜 : PeriodRepresentation γ ι ζ φ} {g g' : ℕ} (h : periodRepresentationBound g 𝒜)
    (hg : g ≤ g') :
    periodRepresentationBound g' 𝒜 :=
  ⟨polynomial_bound_mono h.1 hg, ⟨h.2.1.1.trans hg, fun k => polynomial_bound_mono (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => polynomial_bound_mono ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => polynomial_bound_mono ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem height_pow_le (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, HeightEstimates2.ht_one, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := HeightEstimates2.ht_mul_le (x ^ i) x
    push_cast
    linarith

theorem ht_sum_range_le (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, HeightEstimates2.ht_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := HeightEstimates2.ht_add_le (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem height_evalParamsVars_le {G : ℕ → ℕ} (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (evalParamsVars c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize2 g (Sum.elim c t) (evalParamsVars c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (evalParamsVars c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hGNonneg

theorem height_evalCoeffPoly_le {G : ℕ → ℕ} (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : UnivariateCoefficientBound g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hTheta13 : ht ϑ ≤ L) :
    ht (evalCoeffPoly c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalCoeffPoly
  rw [Polynomial.eval₂_eq_sum_range]
  have hCoeffLe : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (evalParamsVars c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := HeightEstimates2.ht_mul_le (evalParamsVars c t (P.coeff i)) (ϑ ^ i)
    have h2 := height_pow_le ϑ i
    have h3 := height_evalParamsVars_le hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold StatementData.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hDegLe : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), evalParamsVars c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (evalParamsVars c t (P.coeff i) * ϑ ^ i)) :=
        ht_sum_range_le _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum hCoeffLe
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hDegLe hB0

theorem ht_eval_quotient_le {G : ℕ → ℕ} (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : UnivariateCoefficientBound g P)
    (hD : Bounded2 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hIndexJ : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (hTheta13 : ht ϑ ≤ (g + 1) * J) :
    ht (evalCoeffPoly c t ϑ P / evalParamsVars c t D) ≤ univariateHeightBound G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := height_evalCoeffPoly_le hQ hP c t ϑ hL hc ht' hTheta13
  have h2 := height_evalParamsVars_le hQ hD c t hc ht'
  have h3 := HeightEstimates2.ht_div_le (evalCoeffPoly c t ϑ P) (evalParamsVars c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hGNonneg
    linarith
  have hSumLe : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left hSumLe (by positivity : (0 : ℝ) ≤ g + 1)
  unfold univariateHeightBound
  push_cast
  nlinarith

end Height

end QuotientHeightStep

end ArithmeticCore.V.Vojta.TransferCertificate

end
