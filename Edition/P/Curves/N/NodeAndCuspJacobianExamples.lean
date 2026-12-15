/- Reading edition
Computes plane Jacobian derivations for xy − a and x² − y³, using dual numbers to show
that the cusp admits a dualising derivation that fails nodality.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace node_and_cusp_derivations
open MvPolynomial

section
variable {A : Type} [CommRing A]

def planeCurvePresentation (f : MvPolynomial (Fin 2) A) : Algebra.Presentation A (PlaneCurveRing f) (Fin 2) (Fin 1) where
  __ := Algebra.Generators.naive (I := Ideal.span {f})
  relation := ![f]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_naive]
    simp

theorem plane_aeval_eq_quotient_mk (f p : MvPolynomial (Fin 2) A) :
    aeval (planeCurvePresentation f).val p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_unique (Ideal.Quotient.mkₐ A (Ideal.span {f}))]
  rfl

theorem plane_jacobian_det_eq (f p : MvPolynomial (Fin 2) A) :
    jacobianDet2 (planeCurvePresentation f).relation p = pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f := by
  simp [jacobianDet2, Matrix.det_fin_two, planeCurvePresentation]

end

section
variable {A : Type} [CommRing A]

abbrev nodePolynomial (a : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a

def evalOriginModPrincipal (a : A) : PlaneCurveRing (nodePolynomial a) →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp

theorem node_origin_quotient_mk (a : A) (p : MvPolynomial (Fin 2) A) :
    evalOriginModPrincipal a (Ideal.Quotient.mk _ p) = aeval (fun _ => 0) p := rfl

theorem exists_nodal_dualising_derivation (hIndexJ : JacobianDerivationExists) (a : A) :
    ∃ δ : Derivation A (PlaneCurveRing (nodePolynomial a)) (PlaneCurveRing (nodePolynomial a)), IsDualising2 δ ∧ IsNodal2 δ ∧
      (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a) := by
  obtain ⟨δ, hδ⟩ := hIndexJ A (PlaneCurveRing (nodePolynomial a)) 1 (planeCurvePresentation (nodePolynomial a))
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * MvPolynomial.X 0 - pderiv 1 p * MvPolynomial.X 1) := by
    intro p
    have := hδ p
    rw [plane_aeval_eq_quotient_mk, plane_aeval_eq_quotient_mk, plane_jacobian_det_eq] at this
    rw [this]
    simp
  have hx : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.X i) ∈ Ideal.span (Set.range δ) := by
    have h0 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), rfl⟩
    have h1 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), rfl⟩
    rw [key] at h0 h1
    have hFirst := (Ideal.span (Set.range δ)).neg_mem h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using hFirst
  refine ⟨δ, ⟨1, planeCurvePresentation (nodePolynomial a), hδ⟩, ?_, ?_⟩
  · have hcomp : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))).comp
        (Ideal.Quotient.mkₐ A (Ideal.span {nodePolynomial a})) =
        (Algebra.ofId A _).comp (aeval fun _ => (0 : A)) := by
      ext i
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hx i
    refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) ?_
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨aeval (fun _ => (0 : A)) p, (AlgHom.congr_fun hcomp p).symm⟩
  · constructor
    · intro h
      have hle : Ideal.span (Set.range δ) ≤ RingHom.ker (evalOriginModPrincipal a).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [SetLike.mem_coe, RingHom.mem_ker, key]
        change evalOriginModPrincipal a _ = 0
        rw [node_origin_quotient_mk]
        simp
      have h1 := hle (h ▸ Submodule.mem_top : (1 : PlaneCurveRing (nodePolynomial a)) ∈ Ideal.span (Set.range δ))
      rw [RingHom.mem_ker, map_one] at h1
      rw [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.zero_eq_one_iff, h1]
    · intro hu
      apply Ideal.eq_top_of_isUnit_mem _ (hx 0)
      have hm : Ideal.Quotient.mk (Ideal.span {nodePolynomial a}) (MvPolynomial.X 0) *
          Ideal.Quotient.mk _ (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      have hu' := hu.map ((Ideal.Quotient.mk (Ideal.span {nodePolynomial a})).comp MvPolynomial.C)
      rw [RingHom.comp_apply, ← hm] at hu'
      exact isUnit_of_mul_isUnit_left hu'
end

section

abbrev cuspPolynomial : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

def evalDualNumber (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![0, c • DualNumber.eps]

theorem smul_eps_sq_eq_zero (c : ℚ) : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
  rw [sq, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

theorem dual_eval_second_variable (c : ℚ) : evalDualNumber c (MvPolynomial.X 1) = c • DualNumber.eps := by
  simp [evalDualNumber]

theorem eval_dual_number_relation_eq_zero (c : ℚ) : evalDualNumber c cuspPolynomial = 0 := by
  simp [evalDualNumber, cuspPolynomial, pow_succ]

theorem dual_eval_cusp_pderiv_zero (c : ℚ) : evalDualNumber c (pderiv 0 cuspPolynomial) = 0 := by
  simp [evalDualNumber, cuspPolynomial]

theorem dual_eval_cusp_pderiv_one (c : ℚ) : evalDualNumber c (pderiv 1 cuspPolynomial) = 0 := by
  simp [evalDualNumber, cuspPolynomial, smul_eps_sq_eq_zero]

def cuspDualMap (c : ℚ) : PlaneCurveRing cuspPolynomial →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ _ (evalDualNumber c) fun x hx => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, eval_dual_number_relation_eq_zero, mul_zero]

theorem cusp_dual_map_quotient_mk (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    cuspDualMap c (Ideal.Quotient.mk _ p) = evalDualNumber c p := rfl

theorem exists_dualising_not_nodal (hIndexJ : JacobianDerivationExists) :
    ∃ δ : Derivation ℚ (PlaneCurveRing cuspPolynomial) (PlaneCurveRing cuspPolynomial), IsDualising2 δ ∧ ¬ IsNodal2 δ := by
  obtain ⟨δ, hδ⟩ := hIndexJ ℚ (PlaneCurveRing cuspPolynomial) 1 (planeCurvePresentation cuspPolynomial)
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * pderiv 1 cuspPolynomial - pderiv 1 p * pderiv 0 cuspPolynomial) := by
    intro p
    have := hδ p
    rw [plane_aeval_eq_quotient_mk, plane_aeval_eq_quotient_mk, plane_jacobian_det_eq] at this
    exact this
  refine ⟨δ, ⟨1, planeCurvePresentation cuspPolynomial, hδ⟩, fun hN => ?_⟩
  have hle : ∀ c, Ideal.span (Set.range δ) ≤ RingHom.ker (cuspDualMap c).toRingHom := by
    intro c
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, RingHom.mem_ker, key]
    change cuspDualMap c _ = 0
    rw [cusp_dual_map_quotient_mk, map_sub, map_mul, map_mul, dual_eval_cusp_pderiv_zero, dual_eval_cusp_pderiv_one, mul_zero, mul_zero, sub_zero]
  let g : ℚ → (PlaneCurveRing cuspPolynomial ⧸ Ideal.span (Set.range δ)) →ₐ[ℚ] DualNumber ℚ := fun c =>
    Ideal.Quotient.liftₐ _ (cuspDualMap c) fun x hx => hle c hx
  let I : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]⟩
  have hmem : ∀ c : ℚ, c • DualNumber.eps ∈ I := fun c => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp (evalDualNumber 1) = (Ideal.Quotient.mkₐ ℚ I).comp (evalDualNumber 2) := by
    ext i
    fin_cases i
    · simp [evalDualNumber]
    · change Ideal.Quotient.mk I (evalDualNumber 1 (MvPolynomial.X 1)) =
        Ideal.Quotient.mk I (evalDualNumber 2 (MvPolynomial.X 1))
      rw [dual_eval_second_variable, dual_eval_second_variable, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 1),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 2)]
  have : Algebra.FormallyUnramified ℚ (PlaneCurveRing cuspPolynomial ⧸ Ideal.span (Set.range δ)) := hN
  have heq : g 1 = g 2 := by
    refine Algebra.FormallyUnramified.ext (I := I) hI fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hcomp p
  have h12 := congrArg TrivSqZeroExt.snd
    (AlgHom.congr_fun heq (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))))
  change TrivSqZeroExt.snd (evalDualNumber 1 (MvPolynomial.X 1)) =
    TrivSqZeroExt.snd (evalDualNumber 2 (MvPolynomial.X 1))
    at h12
  rw [dual_eval_second_variable, dual_eval_second_variable] at h12
  norm_num at h12

end
end node_and_cusp_derivations

theorem node_and_cusp_derivations : NodeIdentitiesStep := by
  intro _ hIndexJ
  refine ⟨fun A _ a f hf => ?_, fun f hf => ?_⟩
  · subst hf
    exact node_and_cusp_derivations.exists_nodal_dualising_derivation hIndexJ a
  · subst hf
    exact node_and_cusp_derivations.exists_dualising_not_nodal hIndexJ

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
