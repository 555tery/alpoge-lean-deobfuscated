/- Reading edition
Combines involutivity of coordinate derivations, the row dichotomy, rank reduction, and
lower-rank volume bounds to obtain bounded coordinate row transforms.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.P.PolynomialNormAndCoefficientBounds
import P.Arithmetic.S.SpecializationBoundMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7
open ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.GaussianRayAgreement

private theorem alg_of_size_ite_one_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) (p : Prop) [Decidable p] :
    AlgOfSize2 g y (if p then 1 else 0) := by
  split_ifs
  · refine ⟨MvPolynomial.X none + MvPolynomial.C (-1), fun h => ?_, ?_, by simp⟩
    · have := congrArg (MvPolynomial.eval 0) h
      simp at this
    · exact PolynomialBoundProperties.polynomial_bound_mono hg (PolynomialBoundProperties.bounded_add2 (PolynomialBoundProperties.bounded_X _)
        (PolynomialBoundProperties.bounded_c_of_nat_abs_le (by norm_num)))
  · exact ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _,
      PolynomialBoundProperties.polynomial_bound_mono (by omega) (PolynomialBoundProperties.bounded_X _), by simp⟩

private theorem linear_independent_derivations (X : GaussianRayAgreement) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ X.K X.K => d (X.T j)) hc
  simpa [X.dual] using h

private theorem coordinate_derivations_involutive2 (expansion : AbcCriteria.Assumptions2.DerivationBasisExpansion) (X : GaussianRayAgreement) {g : ℕ} (hg : 2 ≤ g) :
    X.InvolutiveVerticalDerivations g X.D := by
  refine ⟨⟨X.vertical, linear_independent_derivations X, fun a i => ?_⟩, fun a b => ?_⟩
  · rw [X.dual]
    exact alg_of_size_ite_one_zero _ hg _
  · have h0 : ⁅X.D a, X.D b⁆ = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ ⁅X.D a, X.D b⁆ fun x hx => by
        simp [Derivation.commutator_apply, X.vertical _ x hx]]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Derivation.commutator_apply, X.dual, apply_ite]
    rw [h0]
    exact Submodule.zero_mem _

private theorem mass_nonneg3 (E : Finset Nat.Primes) : 0 ≤ mass2 E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)

private theorem eight_mul_succ_le_third_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : 8 * (g + 1) ≤ G^[3] g :=
  hG.val_prod_le_add (i := 2) (by have := hG.thousand_le_iterate g; omega) (by have := hG.add_le_iterate 2 g; omega)

private theorem mul_growth_le_of_iterate_bounds {G H G' : ℕ → ℕ} (hG : Good G) (hH : Good H) (hGH : ∀ b, G^[99] b ≤ H b)
    (hHLeGrowth : ∀ b, H^[99] b ≤ G' b) (g : ℕ) : 2 * (g + 1) * G (8 * (g + 1)) ≤ G' g := by
  have h3 := eight_mul_succ_le_third_iterate hG g
  have h4 : G (8 * (g + 1)) ≤ G^[4] g := hG.growth_le_step h3
  have hFour2 : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 3) (by omega) (by norm_num)
  have h5 := hG.val_prod_le_add hFour2 h4
  calc 2 * (g + 1) * G (8 * (g + 1)) ≤ G^[99] g := hG.up h5 (by norm_num)
    _ ≤ H g := hGH g
    _ ≤ H^[99] g := hH.up (i := 1) le_rfl (by norm_num)
    _ ≤ G' g := hHLeGrowth g

theorem row_transform_of_volume_induction : CoordinateRowTransformBoundReduction := by
  intro mono expansion n G G₁ H G' hA values dichotomy step below X E Φ g J hs hEvent hΦ
  have hs : X.s ≤ n := hs
  have hG : Good G := hA.1.1
  have hH : Good H := hA.2.2.1
  have hGH : ∀ b, G^[99] b ≤ H b := fun b => (hA.1.2 b).trans (hA.2.1 b)
  have hHLeGrowth : ∀ b, H^[99] b ≤ G' b := hA.2.2.2
  obtain ⟨-, -, g', hg', hPolyBound, -⟩ := id hEvent
  have hg₂ : g ≤ 8 * (g + 1) := by omega
  have hStageBound : X.Admissible4 (8 * (g + 1)) (G (8 * (g + 1))) J :=
    locally_realizable_of_iterate_bound X mono values hG hg₂ (eight_mul_succ_le_third_iterate hG g)
      (fun b _ => (hG.iterate_growth_le_tower (by norm_num) le_rfl).trans
        ((hGH b).trans ((hH.up (i := 1) le_rfl (by norm_num)).trans (hHLeGrowth b)))) hEvent
  have hΦ₂ := represents_with_opposite_mono4 X hΦ hg₂
  have hD := coordinate_derivations_involutive2 expansion X (g := 8 * (g + 1)) (by omega)
  have hTotalBound2 : (2 * (g + 1) * G (8 * (g + 1)) : ℝ) ≤ J := by
    have h1 : 2 * (g + 1) * G (8 * (g + 1)) ≤ 2 * (g' + 1) * G (8 * (g' + 1)) :=
      Nat.mul_le_mul (by omega) (hG.1 (by omega))
    have h2 := (h1.trans (mul_growth_le_of_iterate_bounds hG hH hGH hHLeGrowth g'))
    exact (by exact_mod_cast h2 : ((2 * (g + 1) * G (8 * (g + 1)) : ℕ) : ℝ) ≤ G' g').trans hPolyBound.1 |>.trans_eq'
      (by push_cast; ring)
  have hGSq : (2 : ℝ) ≤ G (8 * (g + 1)) := by exact_mod_cast (hG.add_two_le_growth _).trans' (by omega)
  have hIndexJ : 0 < J := by nlinarith
  have hMass := mass_nonneg3 E
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rcases dichotomy X E Φ X.s (8 * (g + 1)) X.D (mass2 E + J / (2 * (g + 1))) J hStageBound hΦ₂ hD.1 with hScaledEq2 | hbasis
  · exfalso
    have hAdmissibleMono : X.StronglyAdmissible H (8 * (g + 1)) J :=
      mono H G' X g (8 * (g + 1)) 3 J hH hg₂ (eight_mul_succ_le_third_iterate hH g)
        (fun b _ => (hH.iterate_growth_le_tower (by norm_num) le_rfl).trans (hHLeGrowth b)) hEvent
    obtain ⟨X', Φ', r', g₁, v', hr', hg₁, hSquareLt, hPhiAux, hv', hex⟩ :=
      step X E Φ X.s (8 * (g + 1)) X.D (mass2 E + J / (2 * (g + 1))) J hAdmissibleMono hΦ₂ hD
        (by have : 0 ≤ J / (2 * (g + 1)) := by positivity
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (g + 1)) hIndexJ.le]) hScaledEq2
    have h1 := below X' E Φ' r' g₁ v' J (by omega) hSquareLt hPhiAux hv'
    have h0 : X.symmetricTowerExcess E Φ X.D = 0 := sub_self _
    have hs1 : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hΛ : 0 ≤ mass2 E + J / (2 * (g + 1)) := by positivity
    rw [h0, min_eq_left (by nlinarith)] at hex
    have hgOneBound : (8 * (g + 1) : ℝ) ≤ g₁ := by exact_mod_cast hg₁
    have ha : J / (g₁ + 1) ≤ J / (8 * (g + 1)) := div_le_div_of_nonneg_left hIndexJ.le (by positivity) (by linarith)
    have hb : J / ((8 * (g + 1) : ℕ) + 1) ≤ J / (8 * (g + 1)) :=
      div_le_div_of_nonneg_left hIndexJ.le (by positivity) (by push_cast; linarith)
    have hc : J / (2 * (g + 1)) = 4 * (J / (8 * (g + 1))) := by field_simp; ring
    have hd : 0 < J / (8 * (g + 1)) := by positivity
    linarith
  · refine bounded_row_transform_mono X hbasis ?_
    have hc : J / (g + 1) = 2 * (J / (2 * (g + 1))) := by field_simp
    have hl : (G (8 * (g + 1)) : ℝ) ≤ J / (2 * (g + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end ArithmeticCore.V.Main7
