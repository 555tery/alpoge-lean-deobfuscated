/- Reading edition
Combines preservation of weight intervals with compatibility of Witt evaluation and matrix
substitution to establish a relation space inclusion.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestriction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
namespace WittRelationSpaceSubstitution

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_eq_of_truncate_eq {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : CoordinateFamily p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem alg_hom_comp_ev {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : CoordinateFamily p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem witt_matrix_subst_mem_weight_interval (hSubstWeight : SubstPreservesWeight) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : CoordPolynomial K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weightAtLeast p (fun _ : κ × Fin d => n) K 1 1 ⊓ weightAtMost p (fun _ : κ × Fin d => n) K 1 k) :
    wittLinearSubstitution p K κ d n e P ∈ weightAtLeast p (fun _ : κ × Fin d => n) K 1 1 ⊓ weightAtMost p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [weightAtLeast, mem_restrictSupport_iff] at h1
  rw [weightAtMost, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : wittLinearSubstitution p K κ d n e (monomial a 1) ∈
      exactWeight p (fun _ : κ × Fin d => n) K 1 (indexWeight p (1 : κ × Fin d → ℝ) a) :=
    hSubstWeight p K κ d n e (fun _ => 1) a
  rw [exactWeight, mem_restrictSupport_iff] at hd
  have hOneLe : 1 ≤ indexWeight p (1 : κ × Fin d → ℝ) a := h1 ha
  have hLeK : indexWeight p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, weightAtLeast, weightAtMost, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : indexWeight p (1 : κ × Fin d → ℝ) b = indexWeight p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ indexWeight p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact hOneLe
  · have hb' : indexWeight p (1 : κ × Fin d → ℝ) b = indexWeight p (1 : κ × Fin d → ℝ) a := hd hb
    show indexWeight p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact hLeK

end WittRelationSpaceSubstitution

open WittRelationSpaceSubstitution in
theorem relation_space_map_le_of_witt_subst (hSubstWeight : SubstPreservesWeight) (hEvalSubst2 : EvalCompSubst) : RelationSpaceMonotone := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittLinearSubstitution p K κ d n e P, WittRelationSpaceSubstitution.witt_matrix_subst_mem_weight_interval hSubstWeight κ d n k e hP, ?_⟩
  have h1 := hEvalSubst2 p K κ d n e (CoordPolynomial K (fun _ : ν => n)) r'
  have h2 := WittRelationSpaceSubstitution.alg_hom_comp_ev (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (wittLinearSubstitution p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (wittLinearSubstitution p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply WittRelationSpaceSubstitution.ev_eq_of_truncate_eq
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end ArithmeticCore
