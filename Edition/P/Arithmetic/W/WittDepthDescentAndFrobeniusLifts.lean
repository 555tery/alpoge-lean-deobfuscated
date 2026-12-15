/- Reading edition
Reduces Witt coordinate depths inductively to produce bounded degree homogeneous Frobenius
lifts in derivative ideals and combines them with size bounds to obtain auxiliary
polynomials.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialCriteria
import P.Arithmetic.C.ComputableQuadraticGrowthBounds

noncomputable section
namespace ArithmeticCore.E.LocalCertificateExistence.Induction2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.E.LocalCertificateExistence

section replicate2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem frobenius_lift_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    wittFrobeniusSubstitution p dep K (X l) = X (PolynomialElimination.map_const_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X, ← PolynomialElimination.witt_variable_coeff_of_lt (p := p) (PolynomialElimination.map_const_bot h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem exists_homogeneous_preimage_of_depth_one (h1 : ∀ l, dep l = 1) {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ wittFrobeniusSubstitution p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := PolynomialElimination.exists_preimage_of_support_in_range (frobenius_lift_X (p := p) h0) (R := Q) fun b _ =>
    PolynomialElimination.exists_up_of_ne_zero (fun l l' hl => congrArg (fun w : CoordIndex dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hHNeZero : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hSupportWeightEq : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← PolynomialElimination.indexWeight_up_base (p := p) h0]
    exact mem_exactWeight_iff.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hHNeZero
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hHNeZero, fun b hb => ?_, hSupportWeightEq a ha, hh⟩
  exact_mod_cast (hSupportWeightEq b (mem_support_iff.2 hb)).trans (hSupportWeightEq a ha).symm

private theorem exists_depth_pred_lift_mem_derivative_ideal [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : CoordPolynomial K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : CoordPolynomial K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ exactWeight p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ frobeniusDepthLift p dep _ K Q' ∈ derivativeIdeal p 2 Q := by
  let y : CoordIndex dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hGammaSpec, hle₁, hElimAux, hs₁⟩ := exists_eliminant_top_coord hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := descend_of_top_coord_absent hy hy0 hQ₁ hGammaSpec hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := PolynomialElimination.weight_nonneg_of_ne_zero hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact derivative_ideal_le_of_mem hElimAux hD'

end replicate2

theorem iterated_quadratic_frobenius_lift_bound : IteratedQuadraticFrobeniusLiftBound := by
  unfold IteratedQuadraticFrobeniusLiftBound
  intro S
  induction S with
  | zero =>
    intro N₁
    show BoundedFrobeniusLiftInDerivativeIdeal 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_preimage_of_depth_one h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hUpper8.trans_le hN), PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [iteratedQuadraticStep_succ_eq_max]
    have hκ := ih (quadraticStep N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_preimage_of_depth_one h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hUpper8.trans_le hN)), PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hTwoLeDepth : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := exists_depth_pred_lift_mem_derivative_ideal hTwoLeDepth hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, hDepthBound, hS'⟩ := PolynomialElimination.decrement_depth_props h0 hTwoLeDepth hS
    obtain ⟨h, δ, hh, hδ, hElimBound, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' hDepthBound hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hElimBound, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_lift_frobenius_lift hle hDepthBound h, h2]
    exact derivative_ideal_le_of_mem hD (depth_lift_mem_derivative_ideal hle hb)

theorem auxiliary_of_size_bound_and_lift : AuxiliaryOfSizeBoundAndLift := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_homogeneous_auxiliary hP hP0
  have hGammaLe : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_weightAtMost_iff.1 (auxiliary_space_le_weight_le h1) a ha
    rw [mem_exactWeight_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hKappaAux, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (constantDepth 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hGammaLe
  refine ⟨h, δ, hKappaAux, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_derivative_products hγ (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := diff_mem_auxiliary_space h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end ArithmeticCore.E.LocalCertificateExistence.Induction2
