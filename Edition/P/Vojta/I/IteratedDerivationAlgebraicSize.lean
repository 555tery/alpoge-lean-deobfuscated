/- Reading edition
Inducts on the number of derivations to bound the algebraic size of their composition
using successive growth function iterates.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app)
open Fintype (card)

private theorem bounded_mono59 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hgh : g ≤ h) : Bounded2 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : AlgOfSize2 g y x) (hgh : g ≤ h) : AlgOfSize2 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono59 hb hgh, he⟩

private theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) {h : ℕ} (hh : 1 ≤ h) :
    AlgOfSize2 h y 0 := by
  refine ⟨X none, X_ne_zero _, bounded_mono59 ⟨?_, ?_⟩ hh, by simp⟩
  · simp [totalDegree_X]
  · rw [support_X]
    simp

private abbrev independentParameterField2 (X : GaussianRayAgreement) (hX : AlgebraicIndependent ℚ X.y) : IndependentParameterField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX

private theorem alg_of_size_derivation2 {G : ℕ → ℕ} (hD : Size2.DerivationSizeBound G) (X : GaussianRayAgreement) {g h : ℕ}
    (hX : X.Size2 g) (hgh : g ≤ h) (D : Derivation ℚ X.K X.K) (hκ : ∀ y ∈ X.κ, D y = 0)
    (hT : ∀ i, AlgOfSize2 g X.y (D (X.T i))) {x : X.K} (hx : AlgOfSize2 h X.y x) :
    AlgOfSize2 (G h) X.y (D x) := by
  have hS : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hS.card_le
    omega
  refine hD (independentParameterField2 X hS.indep) h D x ⟨hcard.trans hgh, hcard.trans hgh, fun i => ?_⟩ hx
  cases i with
  | inl k =>
    have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    have hpos : 1 ≤ card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    show AlgOfSize2 h X.y (D (X.y (.inl k)))
    simp only [GaussianRayAgreement.y, Sum.elim_inl, Function.comp_apply, hκ _ hmem]
    exact alg_of_size_zero _ (hpos.trans (hcard.trans hgh))
  | inr i => exact alg_of_size_mono2 (hT i) hgh

private theorem iterated_derivation_succ2 {K : Type} [Field K] [CharZero K] {m : ℕ}
    (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    generated_app u x = u 0 (generated_app (fun j => u j.succ) x) := by
  simp only [generated_app, List.ofFn_succ, List.prod_cons]
  rfl

private theorem iterated_derivation_zero {K : Type} [Field K] [CharZero K] (u : Fin 0 → Derivation ℚ K K)
    (x : K) : generated_app u x = x := by
  simp [generated_app]

private theorem alg_of_size_iterated_derivation {G : ℕ → ℕ} (hG : Good G) (hD : Size2.DerivationSizeBound G) (X : GaussianRayAgreement) {g : ℕ}
    (hX : X.Size2 g) : ∀ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K) (x : X.K),
      (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, AlgOfSize2 g X.y (u a (X.T i))) →
        AlgOfSize2 g X.y x → AlgOfSize2 (G^[n] g) X.y (generated_app u x)
  | 0, u, x, _, hx => by
    rw [iterated_derivation_zero]
    exact hx
  | n + 1, u, x, hu, hx => by
    rw [iterated_derivation_succ2, Function.iterate_succ_apply']
    exact alg_of_size_derivation2 hD X hX (hG.le_growth_iterate n g) (u 0) (hu 0).1 (hu 0).2
      (alg_of_size_iterated_derivation hG hD X hX n (fun j => u j.succ) x (fun a => hu a.succ) hx)

theorem iterated_derivation_size_of_box : IteratedSizeStep := by
  intro G G' hIndexJ hL X g m u x hX hm hu hx
  have hD : Size2.DerivationSizeBound G := hL.2.2.2.2.2.2.2.1
  refine alg_of_size_mono2 (alg_of_size_iterated_derivation hIndexJ.1 hD X hX m u x hu hx) ?_
  calc G^[m] g ≤ jump2 G g := hIndexJ.1.iterate_le_jump (hm.trans (hIndexJ.1.le_growth_iterate 99 g))
    _ ≤ G' g := hIndexJ.2 g

end ArithmeticCore.V.Main7.Main9
