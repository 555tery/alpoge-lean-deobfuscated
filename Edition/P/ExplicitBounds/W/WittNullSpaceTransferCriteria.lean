/- Reading edition
Gives sufficient conditions for polynomial substitutions to map Witt null spaces into one
another and proves supporting weight shift and relation space estimates.
-/

import P.ExplicitBounds.W.WittMatrixSubstitution

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem index_weight_add_const (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => τ l + δ) a = indexWeight p τ a + δ * indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem ev_eq_of_coeff_eq {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    {z z' : CoordinateFamily p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [ev] using h v.1.1 v.1.2 v.2

private theorem alg_hom_comp_witt_eval {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ) (ψ : S →ₐ[K] S') (z : CoordinateFamily p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) =
      ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [ev]

private theorem witt_subst_mem_weight_interval (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (κ : Type)
    (d n k : ℕ) (e : Fin d → Fin d → WittVector p K) {P : CoordPolynomial K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weightAtLeast p (fun _ : κ × Fin d => n) K 1 1 ⊓ weightAtMost p (fun _ : κ × Fin d => n) K 1 k) :
    wittMatrixSubst p K κ d n e P ∈
      weightAtLeast p (fun _ : κ × Fin d => n) K 1 1 ⊓ weightAtMost p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := witt_matrix_subst_monomial_weight p K κ d n e (fun _ => 1) a
  rw [exactWeight, mem_restrictSupport_iff] at hd
  have hSupportBound : ∀ b ∈ (wittMatrixSubst p K κ d n e (monomial a 1)).support,
      indexWeight p (1 : κ × Fin d → ℝ) b = indexWeight p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ indexWeight p 1 b
    exact (hSupportBound b hb).ge.trans' (h1 ha)
  · change indexWeight p 1 b ≤ k
    exact (hSupportBound b hb).le.trans (h2 ha)

theorem map_null_le_of_compatible (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ} {ψ : CoordPolynomial K (fun _ : ν => n) →ₐ[K] CoordPolynomial K (fun _ : ν => n)}
    {r : CoordinateFamily p κ (CoordPolynomial K fun _ : ν => n)} {r' : CoordinateFamily p κ' (CoordPolynomial K fun _ :
        ν => n)} {τ τ' : ν → ℝ}
    {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → CoordPolynomial K fun _ : ν => n}
    (hD : (weightAtMost p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weightAtMost p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (weightAtMost p (fun _ : ν => n) K 1 k ⊓ weightAtMost p (fun _ : ν => n) K τ (γ j)).map
      ψ.toLinearMap ≤ weightAtMost p (fun _ : ν => n) K 1 k' ⊓ weightAtMost p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (ArithmeticCore.relationSpace p K n k r).map ψ.toLinearMap ≤ ArithmeticCore.relationSpace p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (ArithmeticCore.null p K n k r τ γ U s).map ψ.toLinearMap ≤ ArithmeticCore.null p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (ArithmeticCore.null p K n k r τ γ U j).map ψ.toLinearMap ≤ ArithmeticCore.null p K n k' r' τ' γ' U' j
      from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [ArithmeticCore.null]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [ArithmeticCore.null, ArithmeticCore.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have hMapSpanLe : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup hMapSpanLe h0) ih) hD

theorem weight_bound_add_const (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ)
    (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    weightAtMost p (fun _ : ν => n) K 1 k ⊓ weightAtMost p (fun _ : ν => n) K τ γ ≤
      weightAtMost p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [mem_weightAtMost_iff] at h1 h2 ⊢
  intro a ha
  rw [index_weight_add_const]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

theorem map_relation_space_le_of_coeff_eq (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ) (ψ : CoordPolynomial K (fun _ : ν => n) →ₐ[K] CoordPolynomial K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K) (r r' : CoordinateFamily p (κ × Fin d) (CoordPolynomial K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) :
    (ArithmeticCore.relationSpace p K n k r).map ψ.toLinearMap ≤ ArithmeticCore.relationSpace p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittMatrixSubst p K κ d n e P, witt_subst_mem_weight_interval p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, eval_comp_witt_matrix_subst, ← AlgHom.comp_apply, alg_hom_comp_witt_eval]
  refine DFunLike.congr_fun (ev_eq_of_coeff_eq n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end ArithBounds.IntegralCoordinateTransfer
