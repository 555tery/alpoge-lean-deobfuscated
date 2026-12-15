/- Reading edition
Proves a coefficient minor is unchanged when a column is altered by an element of the span
of regular evaluations, using Laplace expansion and vanishing of all larger minors.
-/

module

public import P.AbelianHeights.D.DeterminantMinorAndFrameStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open Matrix

variable {g n n' r : ℕ} {ι B S R K J L A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : DifferentialReductionData g n n' ι B S R K}
  (μ : 𝒟.FormData J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)

private theorem coefficientMinor_update_eq_det (u : Fin g → L → A) (a : Fin g) (v : L → A) :
    μ.formDeterminant y β γ (Function.update u a v) =
      (updateCol (Matrix.of fun i j : Fin g ⊕ Fin r =>
        Sum.elim u (fun b => μ.evalForm2 y (𝒟.derivVector (μ.func (β b)))) j (γ i))
        (Sum.inl a) fun i => v (γ i)).det := by
  rw [DifferentialReductionData.FormData.formDeterminant]
  congr 1
  ext i (b | b)
  · by_cases h : b = a
    · subst h
      rw [updateCol_self, of_apply, Sum.elim_inl, Function.update_self]
    · rw [updateCol_ne (Sum.inl_injective.ne h), of_apply, of_apply, Sum.elim_inl, Sum.elim_inl,
        Function.update_of_ne h]
  · rw [updateCol_ne Sum.inr_ne_inl, of_apply, of_apply, Sum.elim_inr, Sum.elim_inr]

private theorem coefficientMinor_update_eval_eq_zero (hLaplace2 : laplaceMinorVanishing) (hr : μ.FormRankAtMost r)
    (u : Fin g → L → A) (a : Fin g) (z : 𝒟.poleBoundedSubmodule2 n) :
    μ.formDeterminant y β γ (Function.update u a (μ.evalForm2 y (𝒟.derivVector z))) = 0 := by
  let e : Fin (r + 1) ↪ Fin g ⊕ Fin r :=
    ⟨Fin.cons (Sum.inl a) Sum.inr, Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective⟩⟩
  rw [DifferentialReductionData.FormData.formDeterminant]
  refine hLaplace2 A _ _ e _ fun ρ => ?_
  have h : ((Matrix.of fun i j : Fin g ⊕ Fin r =>
      Sum.elim (Function.update u a (μ.evalForm2 y (𝒟.derivVector z)))
        (fun b => μ.evalForm2 y (𝒟.derivVector (μ.func (β b)))) j (γ i)).submatrix ρ e) =
      y.mapMatrix (Matrix.of fun i k => μ.form (γ (ρ i))
        (𝒟.derivVector ((Fin.cons z fun b => μ.func (β b) : Fin (r + 1) → 𝒟.poleBoundedSubmodule2 n) k))) := by
    ext i k
    cases k using Fin.cases <;>
      simp only [e, submatrix_apply, of_apply, RingHom.mapMatrix_apply, map_apply,
        Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ, Sum.elim_inl, Sum.elim_inr,
        Function.update_self, DifferentialReductionData.FormData.evalForm2]
  rw [h, ← RingHom.map_det, hr, map_zero]

private theorem coefficientMinor_update_span_eq_zero (hLaplace2 : laplaceMinorVanishing) (hr : μ.FormRankAtMost r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (hWitness : v ∈ Submodule.span A (Set.range fun z => μ.evalForm2 y (𝒟.derivVector z))) :
    μ.formDeterminant y β γ (Function.update u a v) = 0 := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact coefficientMinor_update_eval_eq_zero μ y β γ hLaplace2 hr u a z
  | zero =>
    rw [coefficientMinor_update_eq_det]
    exact det_eq_zero_of_column_eq_zero (Sum.inl a) fun i => by simp
  | add x x' _ _ hx hx' =>
    rw [coefficientMinor_update_eq_det] at hx hx' ⊢
    rw [show (fun i => (x + x') (γ i)) = (fun i => x (γ i)) + fun i => x' (γ i) from rfl,
      det_updateCol_add, hx, hx', add_zero]
  | smul c x _ hx =>
    rw [coefficientMinor_update_eq_det] at hx ⊢
    rw [show (fun i => (c • x) (γ i)) = c • fun i => x (γ i) from rfl, det_updateCol_smul, hx,
      mul_zero]

private theorem coefficientMinor_update_congr (hLaplace2 : laplaceMinorVanishing) (hr : μ.FormRankAtMost r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (hWitness : v - u a ∈ Submodule.span A (Set.range fun z => μ.evalForm2 y (𝒟.derivVector z))) :
    μ.formDeterminant y β γ (Function.update u a v) = μ.formDeterminant y β γ u := by
  have h := coefficientMinor_update_span_eq_zero μ y β γ hLaplace2 hr u a hWitness
  conv_rhs => rw [← Function.update_eq_self a u]
  simp only [coefficientMinor_update_eq_det] at h ⊢
  rw [show (fun i => v (γ i)) = (fun i => u a (γ i)) + fun i => (v - u a) (γ i) by ext; simp,
    det_updateCol_add, h, add_zero]

theorem laplace_implies_minor_invariance : laplaceImpliesMinorInvariance := by
  intro hLaplace2 g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u u' hr hu
  have key : ∀ s : Finset (Fin g),
      μ.formDeterminant y β γ (fun a => if a ∈ s then u' a else u a) = μ.formDeterminant y β γ u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h : (fun a => if a ∈ insert i s then u' a else u a) =
          Function.update (fun a => if a ∈ s then u' a else u a) i (u' i) := by
        ext b : 1
        by_cases hb : b = i
        · subst hb; simp
        · simp [hb]
      rw [h, coefficientMinor_update_congr μ y β γ hLaplace2 hr _ i, ih]
      simpa [hi] using Submodule.neg_mem _ (hu i)
  simpa using (key Finset.univ).symm

end ArithmeticCore.AbelianHeights2.SlotRelation
