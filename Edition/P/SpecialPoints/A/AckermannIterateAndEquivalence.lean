/- Reading edition
Proves composition of Ackermann-style iterates adds their counts, that renaming preserves
bounded polynomials, and that bounded equivalence of tuples passes to components and fixes
coordinates equal to bounded algebraic constants.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.AlgebraicHeight
open MvPolynomial

theorem le_ack_iterate2 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem monotone_A {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R :=
  Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem A_comp_eq_add (k l R : ℕ) : A k (A l R) = A (k + l) R := (Function.iterate_add_apply _ k l R).symm
theorem boundedPoly_rename {K σ τ : Type} [CommRing K] {R : ℕ} {P : MvPolynomial σ K} {f : σ → τ} (i : Function.Injective f) (h : productCoeff R P) :
    productCoeff R (rename f P) := ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
  by_cases c : ∃ u : σ →₀ ℕ, u.mapDomain f = m
  · obtain ⟨u, rfl⟩ := c
    rw [coeff_rename_mapDomain f i]; exact h.2 u
  · rw [coeff_rename_eq_zero f P m fun u e => (c ⟨u, e⟩).elim]; exact bounded_zero3 (one_le_of_bounded (h.2 0))⟩
theorem eqv_snd {K α β : Type} [Field K] [FiniteCoords K α] [FiniteCoords K β] {T : thetaChar K} {R : ℕ} {w w' : T.W} {a a' : α × β}
    (h : Eqv T R w a w' a') : Eqv T R w a.2 w' a'.2 := fun P Q p q => by
  have e : ∀ (a : α × β) (P : MvPolynomial (FiniteCoords.ι K β) K), ev a.2 P = ev (K := K) a (rename Sum.inr P) := fun a P =>
    (eval_rename (Sum.inr : FiniteCoords.ι K β → FiniteCoords.ι K α ⊕ FiniteCoords.ι K β) (FiniteCoords.e (K := K) a) P).symm
  rw [e, e, e a', e a']
  exact h _ _ (boundedPoly_rename Sum.inr_injective p) (boundedPoly_rename Sum.inr_injective q)
theorem eqv_coord_eq_of_bounded_const {σ : Type} [Fintype σ] {R : ℕ} {w w' : complexEquality.W} {a a' : σ → ℂ} (h : Eqv complexEquality R w a w' a') {c : ℂ} (k : flagWeightsSatisfy R c) {i : σ}
    (e : a i = c) : a' i = c :=
  ((eval_X (f := FiniteCoords.e (K := ℂ) a') (i, ())).symm.trans ((h (X (i, ())) (C c) (poly_bound_X (one_le_of_bounded k) _) (boundedPoly_C k)).1
    (((eval_X (f := FiniteCoords.e (K := ℂ) a) (i, ())).trans e).trans (eval_C c).symm))).trans (eval_C c)

theorem exists_normalized_annihilator_matrix (hComplexFibers : K.complexFiberWitnesses) (mem_roots_map_of_eval_eq_zero : K.coordinateHeightTransfer) : K.boundedSubspaceSpanning := fun σ _ R U b n d => by
  classical
  have r1 : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have n0 : ∀ R, lexKey ℂ Unit ≤ R := fun R => (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  have n1 : lexKey ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun x m => m.1)
  generalize e : (Finset.univ.filter fun j => x j ≠ 0) = s
  induction s using Finset.strongInduction generalizing x with | _ s ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨hYMemU, y2, hZeroSupport⟩, hYWitnessBound⟩ := (hComplexFibers Unit (σ → ℂ) R b (n0 R) n1 (fun _ p => p.2 ∈ U ∧ p.2 i = 1 ∧ ∀ j, x j = 0 → p.2 j = 0)
    (fun w a w' a' q h => ⟨d w _ w' _ (eqv_snd q) h.1,
      eqv_coord_eq_of_bounded_const (eqv_snd q) (by simpa using of_int_cast_abs_le (K := ℂ) (c := 1) (by simpa using r1) r1) h.2.1,
      fun j k => eqv_coord_eq_of_bounded_const (eqv_snd q) (bounded_zero3 r1) (h.2.2 j k)⟩) () () ((x i)⁻¹ • x)
    ⟨U.smul_mem _ m, inv_mul_cancel₀ hi, fun j k => mul_eq_zero_of_right _ k⟩).1
  have y2 : y i = 1 := y2
  have hZeroSupport : ∀ j, x j = 0 → y j = 0 := hZeroSupport
  have hYCoordBound : hasBoundedCoords ℂ (A 5 R) y := fun j => alg_bound_mono (mem_roots_map_of_eval_eq_zero.1 Unit (σ → ℂ) (A 2 R) (le_trans b (le_ack_iterate2 2 R)) (n0 _) (n1.trans (le_ack_iterate2 2 R)) () y
    (fun j => Empty.elim j) hYWitnessBound j) ((A_comp_eq_add 1 2 R).trans_le (monotone_A (by omega) R))
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ ?_ _ (sub_mem m (U.smul_mem _ hYMemU)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hYMemU, hYCoordBound⟩))
  subst e
  refine (Finset.ssubset_iff_of_subset fun j k => ?_).2 ⟨i, by simpa using hi, by simp [y2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k ⊢
  exact fun c => k (by simp [c, hZeroSupport j c])

end PureShimuraBounds2.AlgebraicHeight
