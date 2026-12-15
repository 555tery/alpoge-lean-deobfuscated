/- Reading edition
Combines derivation basis expansion with a lifted algebraic size bound for determinants of
matrices with bounded entries and dimension.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.L.LogJacobianDeterminantSplitting

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.Split2

private theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hg : g ≤ g') (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

private theorem alg_of_size_det_of_lift {G G' : ℕ → ℕ} (hG : Lift G G') (hL : Size2.BoxEstimates G) (X : GaussianRayAgreement) (g : ℕ)
    (hX : X.Size2 g) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K)
    (hcard : Fintype.card ι ≤ g)
    (hM : ∀ i j, AlgOfSize2 g X.y (M i j)) : AlgOfSize2 (G' g) X.y M.det := by
  have hS : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
  let E : IndependentParameterField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have h : AlgOfSize2 (G g) E.y M.det := (hL.2.1 E g ι).2 M hcard hM
  have hle : G g ≤ G' g := (hG.1.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl).trans (hG.2 g)
  exact alg_of_size_mono2 hle h

theorem determinant_bound_of_basis_expansion : JacobianComparisonStep := by
  intro hExp G G' hG hL X b r g t D v hX hSumBound hD hDf hWitness hvt
  classical
  have hXD : LogJacobianBounds.IsDualDerivationFamily X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hNotDvd3 : ∀ d : Derivation ℚ X.K X.K, (∀ x ∈ X.κ, d x = 0) →
      ∀ y, d y = ∑ j, d (X.T j) * X.D j y := by
    intro d hd y
    have h := DFunLike.congr_fun (hExp X.K X.κ X.s X.T X.D X.basis hXD d hd) y
    rw [sum_derivations_apply3] at h
    simpa using h
  let w : Fin b ⊕ Fin r → Derivation ℚ X.K X.K := Sum.elim D v
  have hKappaVal2 : ∀ c, ∀ x ∈ X.κ, w c x = 0 := by
    rintro (a | m) x hx
    exacts [hD.1 a x hx, hWitness.1 m x hx]
  have hw : ∀ c y, w c y = ∑ j, w c (X.T j) * X.D j y := fun c y => hNotDvd3 (w c) (hKappaVal2 c) y
  let e : Fin b ⊕ Fin r ≃ Fin X.s := finSumFinEquiv.trans (finCongr hSumBound)
  let N : Matrix (Fin b ⊕ Fin r) (Fin b ⊕ Fin r) X.K := of fun c c' => w c (X.T (e c'))
  refine ⟨N.det, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨y, hy0, hy⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr h0
    have hsum : ∀ x, ∑ c, y c * w c x = 0 := by
      intro x
      have h1 : ∀ c, w c x = ∑ c', N c c' * X.D (e c') x := by
        intro c
        rw [hw c x, ← e.sum_comp]
        rfl
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c' _ => ?_
      have h2 : (y ᵥ* N) c' = 0 := by rw [hy]; rfl
      simp only [vecMul, dotProduct] at h2
      calc ∑ c, y c * (N c c' * X.D (e c') x) = (∑ c, y c * N c c') * X.D (e c') x := by
            rw [Finset.sum_mul]; simp only [mul_assoc]
        _ = 0 := by rw [h2, zero_mul]
    have hl : ∀ a, y (Sum.inl a) = 0 := by
      intro a
      have h := hsum (t a)
      simpa [Fintype.sum_sum_type, w, hD.2, hvt] using h
    have hr : ∀ m, y (Sum.inr m) = 0 := by
      refine Fintype.linearIndependent_iff.mp hWitness.2.1 (fun m => y (Sum.inr m)) ?_
      ext x
      have h := hsum x
      rw [sum_derivations_apply3]
      simpa [Fintype.sum_sum_type, w, hl] using h
    exact hy0 (funext fun c => by cases c with | inl a => exact hl a | inr m => exact hr m)
  · have hS : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
    have hs : X.s ≤ g := by have := hS.card_le; omega
    refine alg_of_size_det_of_lift hG hL X g hX N (by simp; omega) ?_
    rintro (a | m) c'
    · exact hDf.2.2 a _
    · exact hWitness.2.2 m _
  · intro ξ E hE B hB
    have hcard : Nat.card ↥(Set.range B)ᶜ = r := by
      have h1 := Nat.card_congr (Equiv.Set.sumCompl (Set.range B))
      rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofInjective B hB)] at h1
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 ⊢
      omega
    let hEvalAux7 : ↥(Set.range B)ᶜ ≃ Fin r :=
      (Fintype.equivFin _).trans (finCongr (by rw [← Nat.card_eq_fintype_card]; exact hcard))
    let σ : Fin b ⊕ Fin r ≃ Fin X.s :=
      (Equiv.sumCongr (Equiv.ofInjective B hB) hEvalAux7.symm).trans (Equiv.Set.sumCompl (Set.range B))
    have hσ : ∀ a, σ (Sum.inl a) = B a := fun a => by simp [σ]
    let B' : Fin r → Fin X.s := fun m => σ (Sum.inr m)
    refine ⟨B', fun τ hτ => ?_⟩
    let u : Fin b ⊕ Fin r → X.K := Sum.elim τ (ξ ∘ B')
    have hvTauAux : ∀ m a, v m (τ a) = 0 := fun m a =>
      derivation_zero_on_adjoin_parameters X.κ t (v m) (hWitness.1 m) (hvt m) (hτ a)
    have h1 : logJacobianDet D τ * logJacobianDet v (ξ ∘ B') = (of fun c i => w c (u i) / u i).det := by
      have h : (of fun c i => w c (u i) / u i) = fromBlocks (of fun a a' => D a (τ a') / τ a')
          (of fun a m => D a (ξ (B' m)) / ξ (B' m)) 0
          (of fun m m' => v m (ξ (B' m')) / ξ (B' m')) := by
        ext (a | m) (a' | m') <;> simp [w, u, hvTauAux]
      rw [h, det_fromBlocks_zero₂₁]
      rfl
    have h2 : (of fun c i => w c (u i) / u i) = N * of fun c i => X.D (e c) (u i) / u i := by
      ext c i
      rw [mul_apply]
      simp only [of_apply, N]
      rw [hw c (u i), Finset.sum_div, ← e.sum_comp]
      exact Finset.sum_congr rfl fun c' _ => by ring
    let Q : Matrix (Fin X.s) (Fin X.s) X.K := of fun j k => X.D j (ξ k) / ξ k
    let P : Matrix (Fin X.s) (Fin X.s) X.K := of fun i k => E i (X.T k)
    have hPQ : P * Q = 1 := by
      ext i l
      rw [mul_apply]
      simp only [P, Q, of_apply]
      have h := hE.2 i l
      rw [hNotDvd3 (E i) (hE.1 i) (ξ l), Finset.sum_div] at h
      rw [one_apply, ← h]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hQP : Q * P = 1 := _root_.mul_eq_one_comm.mp hPQ
    have hDE : ∀ j y, X.D j y = ∑ k, Q j k * E k y := by
      intro j y
      calc X.D j y = ∑ k, (1 : Matrix (Fin X.s) (Fin X.s) X.K) j k * X.D k y := by simp [one_apply]
        _ = ∑ k, (Q * P) j k * X.D k y := by rw [hQP]
        _ = ∑ k, Q j k * E k y := by
          simp only [mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hNotDvd3 (E k) (hE.1 k) y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [P, of_apply]
          ring
    let invariantSubring : Matrix (Fin b ⊕ Fin r) (Fin b ⊕ Fin r) X.K := of fun c i => E (σ c) (u i) / u i
    have h3 : (of fun c i => X.D (e c) (u i) / u i) = Q.submatrix e σ * invariantSubring := by
      ext c i
      rw [mul_apply]
      simp only [of_apply, submatrix_apply, invariantSubring]
      rw [hDE (e c) (u i), Finset.sum_div, ← σ.sum_comp]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Q, of_apply]
      ring
    have h4 : invariantSubring.det = logJacobianDet (E ∘ B) τ := by
      have h : invariantSubring = fromBlocks (of fun a a' => E (B a) (τ a') / τ a') 0
          (of fun m a' => E (B' m) (τ a') / τ a') 1 := by
        ext (a | m) (a' | m')
        · simp [invariantSubring, u, hσ]
        · simp only [invariantSubring, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₁₂,
            Matrix.zero_apply]
          rw [hE.2]
          simp [σ.injective.eq_iff]
        · simp [invariantSubring, u, B']
        · simp only [invariantSubring, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₂₂]
          rw [hE.2]
          simp [σ.injective.eq_iff, Matrix.one_apply]
      rw [h, det_fromBlocks_zero₁₂, det_one, mul_one]
      rfl
    have hQ : (Q.submatrix e σ).det ^ 2 = logJacobianDet X.D ξ ^ 2 := det_submatrix_equiv_sq Q e σ
    rw [h1, h2, det_mul, h3, det_mul, h4]
    linear_combination (N.det ^ 2 * logJacobianDet (E ∘ B) τ ^ 2) * hQ

end ArithmeticCore.V.Main7.Main9
