/- Reading edition
Proves the global small tangent-frame reduction by combining the specialized tangent-frame
bound and the low-height exceptional equivalence with frame monotonicity and the
empty-frame case for exceptional coordinates.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Arithmetic.S.SpanningSpecializationReductionProof
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

noncomputable section

namespace ArithmeticCore.TangentBounds

open StatementData NumberField MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7
open Fintype (card)

namespace DerivationExtension2

theorem has_small_tangent_frame_mono {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g g₁ e e₁ : ℕ} {Λ Λ₁ : ℝ}
    (hg : g ≤ g₁) (he : e₁ ≤ e) (hΛ : Λ₁ ≤ Λ) (h : HasSmallTangentFrame g₁ e₁ Λ₁ x) : HasSmallTangentFrame g e Λ x := by
  obtain ⟨s, hs, u, htan, hSpan, heq, hinf, hfin⟩ := h
  refine ⟨s, hs.trans he, u, fun a p hp => htan a p (SpecializedDerivationEstimates.bounded_mono151 hg hp), fun n hn T => ?_, heq,
    fun v a l => (hinf v a l).trans (Real.exp_le_exp.2 hΛ), hfin⟩
  rcases hSpan n (hn.trans hg) T with h | h
  · exact Or.inl (SpecializedDerivationEstimates.exceptional_mono he h)
  · exact Or.inr h

theorem small_tangent_frame_of_exceptional {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g e : ℕ} (Λ : ℝ)
    (hx : ∀ l, Exceptional2 e fun _ : Fin 1 => x l) : HasSmallTangentFrame g e Λ x := by
  refine ⟨0, Nat.zero_le _, fun a => a.elim0, fun a => a.elim0, fun n _ T => ?_, fun _ _ _ _ a => a.elim0,
    fun _ a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun _ _ _ => ⟨0, by simp, fun _ => by simp, fun a => a.elim0⟩⟩⟩
  rcases n with _ | n
  · exact Or.inr (linearIndependent_empty_type)
  · left
    obtain ⟨H, h0, hb, he⟩ := hx (T 0)
    have hf : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ => Subsingleton.elim a b
    refine ⟨rename (fun _ : Fin 1 => (0 : Fin (n + 1))) H,
      fun h => h0 (rename_injective _ hf (h.trans (map_zero _).symm)),
      (polynomial_bound_properties2 (Fin 1) (Fin (n + 1)) e 0 H 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    exact he

end DerivationExtension2

open DerivationExtension2 in
theorem small_tangent_frame_reduction : ArithmeticTransferStatement := by
  intro base hMin2 G H G' _ hGH hL adjoin deep low g ι F _ _ _ x hι hF hx0
  have hH := hL.1
  obtain ⟨J, hIndexJ⟩ : ∃ J, J = ∑ l, ht (x l) := ⟨_, rfl⟩
  rw [← hIndexJ]
  have hJNonneg : 0 ≤ J := hIndexJ ▸ Finset.sum_nonneg fun l _ => ArithmeticResults.ht_nonneg (x l)
  have hxJ : ∀ l, ht (x l) ≤ J := fun l =>
    hIndexJ ▸ Finset.single_le_sum (fun l _ => ArithmeticResults.ht_nonneg (x l)) (Finset.mem_univ l)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 2 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hRootEquiv : g ≤ g₀ := by rw [hg₀]; nlinarith
  have h1 : g + 1 ≤ H^[1] g := Nat.succ_le_of_lt (hH.lowerTail g)
  have h2 : 2 ≤ H^[1] g := (Nat.le_add_left 2 g).trans (hH.add_two_le_growth g)
  have hIterLe11 : g₀ ≤ H^[3] g := by
    rw [hg₀]
    exact hH.val_prod_le_add (i := 2) (hH.up h2 (by norm_num)) (hH.twice_pow_le (i := 1) h1 h2)
  have hb : H (H g₀) ≤ G' g := hL.le (hH.growth_le_step (hH.growth_le_step hIterLe11)) (by norm_num)
  by_cases hUpper : J < H g₀
  · refine has_small_tangent_frame_mono le_rfl hb le_rfl (small_tangent_frame_of_exceptional _ fun l => ?_)
    exact (low (H g₀) F (x l)).1 (hF.trans (hRootEquiv.trans (hH.lowerTail _).le)) ((hxJ l).trans hUpper.le)
  · have hPowLe : (H g₀ : ℝ) ≤ J := not_lt.1 hUpper
    have hOneJ : (1 : ℝ) ≤ J := (Nat.one_le_cast.2 (Nat.one_le_of_lt (hH.lowerTail g₀))).trans hPowLe
    have hFApplied : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hF
    have hTwoGLe2 : (2 * g : ℝ) ≤ g₀ := by rw [hg₀]; push_cast; nlinarith
    obtain ⟨X₀, hXZero2⟩ := base
    have hcard : card (ι × Fin (finrank ℚ F + 1)) ≤ g₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul hι (Nat.add_le_add_right hF 1)).trans (by rw [hg₀]; nlinarith)
    have hHeight : ∀ t : ι × Fin (finrank ℚ F + 1), ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ g₀ * J := fun t =>
      calc ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ finrank ℚ F * (ht (x t.1) + 1) := hMin2 F (x t.1) t.2
        _ ≤ g * (J + J) := mul_le_mul hFApplied (add_le_add (hxJ _) hOneJ)
          (by linarith [ArithmeticResults.ht_nonneg (x t.1)]) (by positivity)
        _ = (2 * g) * J := by ring
        _ ≤ g₀ * J := mul_le_mul_of_nonneg_right hTwoGLe2 hJNonneg
    obtain ⟨X', ε, g₁, ⟨a, ha, -⟩, hg₁, hGOneLe, hEvent⟩ :=
      adjoin X₀ g₀ J (ι × Fin (finrank ℚ F + 1)) (fun t => (minpoly ℚ (x t.1)).coeff t.2) hcard hHeight
        (hXZero2 H g₀ J hPowLe)
    have hgLeG1 : g ≤ g₁ := hRootEquiv.trans hg₁
    have hD := deep X' g₁ J ι F x (fun l k => a (l, k)) hEvent (hι.trans hgLeG1) (hF.trans hgLeG1) hx0
      fun l k => ha (l, k)
    refine has_small_tangent_frame_mono hgLeG1 ((hGH g₁).trans ((hH.1 hGOneLe).trans hb)) ?_ hD
    exact div_le_div_of_nonneg_left hJNonneg (by positivity) (by exact_mod_cast Nat.add_le_add_right hgLeG1 1)

end ArithmeticCore.TangentBounds
