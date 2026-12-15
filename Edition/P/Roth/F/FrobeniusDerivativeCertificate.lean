/- Reading edition
Proves by induction on total depth that a nonzero exact-weight Witt coordinate polynomial
in characteristic p has a nonzero homogeneous Frobenius-lifted polynomial of bounded
degree inside its iterated derivative ideal.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

@[expose] public section

namespace ArithmeticCore.Roth2
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem frobenius_lift_X_of_all_depth_pos (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    wittFrobeniusSubstitution p dep K (X l) = X (PolynomialElimination.map_const_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X, ← PolynomialElimination.witt_variable_coeff_of_lt (p :=
      p) (PolynomialElimination.map_const_bot h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem exists_homogeneous_lift_of_depth_one (h1 : ∀ l, dep l = 1) {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ wittFrobeniusSubstitution p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := PolynomialElimination.exists_preimage_of_support_in_range (frobenius_lift_X_of_all_depth_pos (p :=
      p) h0) (R := Q) fun b _ =>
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

private theorem exists_depth_reduction_in_deriv_ideal [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q :
    CoordPolynomial K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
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

private theorem le_certificateDegreeBound (S N : ℕ) : N ≤ certificateDegreeBound S N :=
  (Nat.le_succ N).trans (Nat.le_self_pow (by positivity) _)

private theorem certificateDegreeBound_step_le (S N : ℕ) : certificateDegreeBound S ((N + 1) * N) ≤ certificateDegreeBound (S + 1) N := by
  unfold certificateDegreeBound
  rw [pow_succ', pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [sq, mul_add_one]
  exact Nat.add_le_add_left (Nat.le_add_left 1 N) _

theorem bounded_frobenius_certificate : HomogeneousFrobeniusCertificate := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_lift_of_depth_one h1 hQ hγ
    exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (hUpper8.trans_le hN)).trans (le_certificateDegreeBound _ _),
      PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_lift_of_depth_one h1 hQ hγ
      exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (hUpper8.trans_le hN)).trans (le_certificateDegreeBound _ _),
        PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hDepGeTwo : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      exists_depth_reduction_in_deriv_ideal hDepGeTwo hQ hγ hN ((le_certificateDegreeBound _ _).trans_lt hp)
    obtain ⟨hle, hDepthBound, hS'⟩ := PolynomialElimination.decrement_depth_props h0 hDepGeTwo hS
    obtain ⟨h, δ, hh, hδ, hDeltaLeKappa, hb⟩ :=
      ih ((N₁ + 1) * N₁) p ((certificateDegreeBound_step_le S N₁).trans_lt hp) K ι _ Q' γ' hDepthBound hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, hDeltaLeKappa.trans (certificateDegreeBound_step_le S N₁), ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_lift_frobenius_lift hle hDepthBound h, h2]
    exact derivative_ideal_le_of_mem hD (depth_lift_mem_derivative_ideal hle hb)

end ArithmeticCore.Roth2
