/- Reading edition
Establishes monotonicity properties for arithmetic and specialization bounds and
constructs an algebraically independent family from a system satisfying its size
condition.
-/

module
public import P.Arithmetic.L.LocalPointEvaluationArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
open StatementData NumberField MvPolynomial Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem polynomial_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, polynomial_bound_mono hb he, hz⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x :=
  exceptional_mono h hg

theorem has_small_aux_polynomial_mono6 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : HasBoundedRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasBoundedRelation e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem few_optimal_mono2 {τ K : Type} [Field K] {g g' : ℕ} {y : τ → K} {S : Finset K} (h : IsAdmissible8 g y S) (hg : g ≤ g') :
    IsAdmissible8 g' y S :=
  ⟨h.1.trans hg, fun x hx => alg_of_size_mono2 (h.2 x hx) hg⟩

theorem contains_bounded_elements_antitone {τ K F : Type} [Field K] [Field F] {e e' : ℕ} {y : τ → K} {z : RationalPoint2 K F}
    (h : ContainsAlgebraicElementsOfSize e y z) (he : e' ≤ e) : ContainsAlgebraicElementsOfSize e' y z :=
  fun f hf => h f (alg_of_size_mono2 hf he)

namespace GaussianRayAgreement
variable (X : GaussianRayAgreement)

theorem size_mono24 {g g' : ℕ} (h : X.Size2 g) (hg : g ≤ g') : X.Size2 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg,
    ⟨fun j => alg_of_size_mono2 (h.size.1 j) hg, fun l => alg_of_size_mono2 (h.size.2.1 l) hg,
      fun i => alg_of_size_mono2 (h.size.2.2 i) hg⟩⟩

theorem nonneg_of_polynomial_bound {N : ℕ} {J : ℝ} (h : X.SmallHeight N J) : 0 ≤ J :=
  (Nat.cast_nonneg N).trans h.1

theorem coordinate_height_bound_mono {g g' : ℕ} {J : ℝ} (h : X.CoordinateHeightBound g J) (hg : g ≤ g') (hIndexJ : 0 ≤ J) : X.CoordinateHeightBound g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hIndexJ
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

theorem polynomial_bound_antitone {N N' : ℕ} {J : ℝ} (h : X.SmallHeight N J) (hN : N' ≤ N) : X.SmallHeight N' J := by
  refine ⟨(Nat.cast_le.mpr hN).trans h.1, fun k => le_trans ?_ (h.2 k)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (ht_nonneg _)

theorem locally_realizable_mono2 {g g' e e' : ℕ} {J : ℝ} (h : X.Admissible4 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.Admissible4 g' e' J :=
  ⟨size_mono24 X h.1 hg, coordinate_height_bound_mono X h.2.1 hg (nonneg_of_polynomial_bound X h.2.2.1), polynomial_bound_antitone X h.2.2.1 he,
    contains_bounded_elements_antitone h.2.2.2 he⟩

theorem represents_with_opposite_mono4 {g g' : ℕ} {Φ : Finset X.K} (h : X.RepresentsWithOpposite g Φ) (hg : g ≤ g') : X.RepresentsWithOpposite g' Φ :=
  ⟨few_optimal_mono2 h.1 hg, h.2⟩

theorem bounded_independent_derivations_mono {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : X.IndependentVerticalDerivations g v) (hg : g ≤ g') :
    X.IndependentVerticalDerivations g' v :=
  ⟨h.1, h.2.1, fun a i => alg_of_size_mono2 (h.2.2 a i) hg⟩

theorem bounded_involutive_derivations_mono {g g' r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (h : X.InvolutiveVerticalDerivations g v)
    (hg : g ≤ g') : X.InvolutiveVerticalDerivations g' v :=
  ⟨bounded_independent_derivations_mono X h.1 hg, h.2⟩

theorem exceptional_or_low_height_relation_mono {e e' : ℕ} {r r' : ℝ} (h : X.ExceptionalOrSmallAuxPolynomial e r) (he : e ≤ e') (hr : r ≤ r') : X.ExceptionalOrSmallAuxPolynomial e' r' :=
  h.imp (fun h => exceptional_mono h he) fun h => has_small_aux_polynomial_mono6 h he hr

theorem bound_mono4 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w with
  | none => exact Real.exp_le_exp.mpr h
  | some q => exact le_rfl

theorem bounded_row_transform_mono {E : Finset Nat.Primes} {Φ : Finset X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    {Λ Λ' : ℝ} (h : X.HasBoundedRowTransform E Φ v Λ) (hΛ : Λ ≤ Λ') : X.HasBoundedRowTransform E Φ v Λ' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun w f hf ha a => (hb w f hf ha a).trans (bound_mono4 hΛ w)⟩

theorem locally_realizable_of_iterate_bound (mono : AdmissibleSpecializationTransfer) {G G' : ℕ → ℕ} (values : PlaceResidueProperties G) (hG : Good G) {g g₁ k : ℕ}
    {J : ℝ} (hg₁ : g ≤ g₁) (hk : g₁ ≤ G^[k] g) (hG' : ∀ b ≥ g, G^[k + 1 + 3] b ≤ G' b) (h : X.StronglyAdmissible G' g J) :
    X.Admissible4 g₁ (G g₁) J := by
  have hle : g₁ ≤ G g₁ := (Good.lowerTail hG g₁).le
  have hk' : G g₁ ≤ G^[k + 1] g := by
    rw [Function.iterate_succ_apply']; exact hG.1 hk
  have hd := mono G G' X g (G g₁) (k + 1) J hG (hg₁.trans hle) hk' hG' h
  have hr := (values X (G g₁) J).1 hd
  exact ⟨size_mono24 X h.1 hg₁, coordinate_height_bound_mono X h.2.1 hg₁ (nonneg_of_polynomial_bound X hr.2.2.1), hr.2.2.1, hr.2.2.2⟩

def toIndependentParameterField3 (hy : AlgebraicIndependent ℚ X.y) : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hy⟩

def independentFamilyOfSize {g : ℕ} (h : X.Size2 g) : IndependentParameterField := toIndependentParameterField3 X h.indep

end GaussianRayAgreement
end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
