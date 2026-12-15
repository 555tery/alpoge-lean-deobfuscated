/- Reading edition
Iterates coordinate elimination and Frobenius descent to obtain a bounded-degree nonzero
homogeneous polynomial whose lift belongs to a bounded derivative ideal in sufficiently
large characteristic.
-/

module
public import P.CoordinateModels.T.TopWittCoordinateElimination
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding
import P.CoordinateModels.W.WittTerminalCoordinateElimination

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep depPrime : ι → ℕ} {K : Type} [Field K]

variable (p K dep depPrime) in
def frobeniusDepthLift : CoordPolynomial K depPrime →ₐ[K] CoordPolynomial K dep :=
    ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) (wittVariables p dep K))

variable (p K dep) in
def wittFrobeniusSubstitution : MvPolynomial ι K →ₐ[K] CoordPolynomial K dep := aeval fun l =>
    (wittVariables p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem diff_mem_derivative_ideal {c : ℝ} {Q R : CoordPolynomial K dep} (h : R ∈ derivativeIdeal p c Q) (I :
    WittMultiIndex dep) : D p K I R ∈ derivativeIdeal p (c + indexWeight p 1 I) Q :=
  PolynomialElimination.D_mem_of_mem_eliminationSpace h I

theorem derivative_ideal_le_of_mem {c c' : ℝ} {Q R : CoordPolynomial K dep} (h : R ∈ derivativeIdeal p c Q) :
    derivativeIdeal p c' R ≤ derivativeIdeal p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact PolynomialElimination.eliminationSpace_mono (by linarith) Q (diff_mem_derivative_ideal h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_depth_lift_X [CharP K p] (h : ∀ l, depPrime l ≤ dep l) (v : CoordIndex depPrime) :
    frobeniusDepthLift p dep depPrime K (X v) = X (PolynomialElimination.genericFiberProjection h v) ^ p ^
        (dep v.1.1 - depPrime v.1.1) := by
  rw [frobeniusDepthLift, ev_X, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff,
      ← PolynomialElimination.witt_variable_coeff_of_lt (p := p) (PolynomialElimination.genericFiberProjection h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem frobenius_lift_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    wittFrobeniusSubstitution p dep K (X l) = X (PolynomialElimination.map_const_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X, ← PolynomialElimination.witt_variable_coeff_of_lt (p :=
      p) (PolynomialElimination.map_const_bot h0 l)]
  rfl

theorem depth_lift_mem_derivative_ideal [CharP K p] (h : ∀ l, depPrime l ≤ dep l) {c : ℝ} {Q R :
    CoordPolynomial K depPrime} (hR : R ∈ derivativeIdeal p c Q) :
    frobeniusDepthLift p dep depPrime K R ∈ derivativeIdeal p c (frobeniusDepthLift p dep depPrime K Q) :=
  PolynomialElimination.map_mem_eliminationSpace (frobenius_depth_lift_X h) hR

theorem depth_lift_frobenius_lift [CharP K p] (h : ∀ l, depPrime l ≤ dep l) (h0 : ∀ l, 1 ≤ depPrime l) (f : MvPolynomial ι K) :
    frobeniusDepthLift p dep depPrime K (wittFrobeniusSubstitution p depPrime K f) = wittFrobeniusSubstitution p dep K f := by
  have : (frobeniusDepthLift p dep depPrime K).comp (wittFrobeniusSubstitution p depPrime K) = wittFrobeniusSubstitution p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - depPrime l + (depPrime l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, frobenius_lift_X h0, map_pow, frobenius_depth_lift_X h, frobenius_lift_X fun l =>
        (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem homogeneous_lift_exactWeight (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    wittFrobeniusSubstitution p dep K f ∈ exactWeight p dep K 1 δ := by
  refine mem_exactWeight_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support (frobenius_lift_X h0) hb
  rw [PolynomialElimination.indexWeight_up_base h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem descend_of_top_coord_absent [CharP K p] [Infinite K] {y : CoordIndex dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hs : Q ∈ supported K {u :
        CoordIndex dep | u ≠ y}) :
    ∃ (Q' : CoordPolynomial K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ exactWeight p _ K 1 γ' ∧ γ' ≤ γ ∧
      frobeniusDepthLift p dep _ K Q' ∈ derivativeIdeal p 1 Q := by
  obtain ⟨R, γ', hR, hRAux, hγ', hGammaBound, hRs, hElimResult⟩ := PolynomialElimination.exists_block_pderiv_zero_elimination hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := PolynomialElimination.exists_preimage_exactWeight (frobenius_depth_lift_X hle) hRAux
    (fun b hb w hw => by
      have hwProperty := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hwProperty
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact PolynomialElimination.mem_supported_ne_iff.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact PolynomialElimination.dvd_exponent_of_pderiv_eq_zero (hElimResult w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ hGammaBound⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

omit [DecidableEq ι] in
private theorem exists_homogeneous_lift_depth_one (h1 : ∀ l, dep l = 1) {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0)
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

private theorem descend_one_depth_step [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : CoordPolynomial K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : CoordPolynomial K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ exactWeight p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ frobeniusDepthLift p dep _ K Q' ∈ derivativeIdeal p 2 Q := by
  let y : CoordIndex dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hEliminantWeight, hle₁, hEliminantInDerivativeIdeal, hs₁⟩ :=
      exists_eliminant_top_coord hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := descend_of_top_coord_absent hy hy0 hQ₁ hEliminantWeight hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := PolynomialElimination.weight_nonneg_of_ne_zero hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact derivative_ideal_le_of_mem hEliminantInDerivativeIdeal hD'

theorem exists_bounded_homogeneous_lift (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoordPolynomial K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ exactWeight p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ wittFrobeniusSubstitution p dep K h ∈
          derivativeIdeal p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hDegreeEqWeight, rfl⟩ := exists_homogeneous_lift_depth_one h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hDegreeEqWeight.trans_le hN), PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hDegreeEqWeight, rfl⟩ := exists_homogeneous_lift_depth_one h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hDegreeEqWeight.trans_le hN)),
          PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hTwoLeDepth : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := descend_one_depth_step hTwoLeDepth hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, hDepthBound, hS'⟩ := PolynomialElimination.decrement_depth_props h0 hTwoLeDepth hS
    obtain ⟨h, δ, hh, hδ, hElimBound, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' hDepthBound hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hElimBound, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_lift_frobenius_lift hle hDepthBound h, h2]
    exact derivative_ideal_le_of_mem hD (depth_lift_mem_derivative_ideal hle hb)

theorem mem_span_derivative_products {c γ δ : ℝ} {Q R : CoordPolynomial K dep} (hQ : Q ∈ exactWeight p dep K 1 γ)
    (hR : R ∈ exactWeight p dep K 1 δ)
    (h : R ∈ derivativeIdeal p c Q) :
    R ∈ Submodule.span K {x | ∃ I : WittMultiIndex dep, indexWeight p 1 I ≤ c ∧ ∃ A ∈ weightAtMost p dep K 1 δ, x = D p K I Q * A} := by
  have hc := PolynomialElimination.comp_mul_mem_span_of_elimination (δ := δ) hQ h 1
  rwa [mul_one, PolynomialElimination.comp_same_of_exactWeight hR] at hc

end AuxiliaryTheory.CoordinateModels.WittPolynomials
