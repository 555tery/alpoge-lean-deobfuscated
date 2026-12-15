/- Reading edition
Uses invertible derivatives of polynomial coordinate maps to establish local inclusion of
projective images satisfying common homogeneous equations near a shared point.
-/

import P.Periods.T.ThetaDerivativesAndDivisionHeights

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def periodLattice3 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp
    ((Int.castAddHom ℂ).compLeft _)).range

def ComplexLinearlyEquivalent (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure IsProjectiveLatticeEmbedding (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  hDerivNondeg : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

end Reduction24

end

section

open ArithBounds.HolomorphicDivision
namespace Reduction24

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem hasStrictFDerivAt_eval [DecidableEq ι] (x : ι → ℂ) (P : MvPolynomial ι ℂ) :
    HasStrictFDerivAt (fun y : ι → ℂ => eval y P)
      (∑ j, eval x (pderiv j P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasStrictFDerivAt_const c x
  | add p q hp hq => simpa [add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hasStrictFDerivAt_apply (𝕜 := ℂ) v x) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_smul,
      Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp)]
    simp

private theorem exists_strict_fderiv_equiv [DecidableEq ι] {κ : Type} [Fintype κ] (e : κ → ι) {Q : ι →
    MvPolynomial ι ℂ} {x : ι → ℂ}
    (hQ : ∀ b ∉ Set.range e, (∀ i ∈ (Q b).vars, i = b ∨ i ∈ Set.range e) ∧
      eval x (pderiv b (Q b)) ≠ 0) :
    ∃ D : (ι → ℂ) ≃L[ℂ] (ι → ℂ), (∀ v k, D v (e k) = v (e k)) ∧
      HasStrictFDerivAt (fun (y : ι → ℂ) i => if i ∈ Set.range e then y i else eval y (Q i))
        (D : (ι → ℂ) →L[ℂ] (ι → ℂ)) x := by
  let D : (ι → ℂ) →L[ℂ] (ι → ℂ) := ContinuousLinearMap.pi fun i =>
    if i ∈ Set.range e then ContinuousLinearMap.proj i else ∑ j,
      eval x (pderiv j (Q i)) • ContinuousLinearMap.proj j
  have h1 : ∀ v, ∀ i ∈ Set.range e, D v i = v i := fun v i hi => by
    simp only [D, ContinuousLinearMap.pi_apply, ite_eq_left hi, ContinuousLinearMap.proj_apply]
  have h2 : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hWitness => by
    have h3 : ∀ i ∈ Set.range e, v i = 0 := fun i hi => by rw [← h1 v i hi, hWitness]; rfl
    funext b
    by_cases hb : b ∈ Set.range e
    · exact h3 b hb
    have h4 := congrFun hWitness b
    simp only [D, ContinuousLinearMap.pi_apply, ite_eq_right hb, _root_.sum_apply,
      _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at h4
    rw [Finset.sum_eq_single b (fun j _ hj => ?_) (by simp)] at h4
    · exact (mul_eq_zero.1 h4).resolve_left (hQ b hb).2
    · by_cases hWitness : j ∈ (Q b).vars
      · rw [h3 j (((hQ b hb).1 j hWitness).resolve_left hj), mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hWitness, map_zero, zero_mul]
  refine ⟨(LinearEquiv.ofInjectiveEndo (D : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) h2).toContinuousLinearEquiv,
    fun v k => h1 v _ ⟨k, rfl⟩, ?_⟩
  change HasStrictFDerivAt _ D x
  refine hasStrictFDerivAt_pi.2 fun i => ?_
  split_ifs
  exacts [hasStrictFDerivAt_apply i x, hasStrictFDerivAt_eval x _]

theorem IsProjectiveLatticeEmbedding.eventually_proportional_of_common_eqns [DecidableEq ι] (h : IsProjectiveLatticeEmbedding f Λ) (h' : IsProjectiveLatticeEmbedding f' Λ')
    {e : Option (Fin g) → ι}
    (hInj24 : Function.Injective e) {d : ℕ} {Q : ι → MvPolynomial ι ℂ} {w w' : Fin g →
      ℂ} {c : ℂ} (hw : f w = c • f' w')
    (hQ : ∀ b ∉ Set.range e, (Q b).IsHomogeneous d ∧ (∀ i ∈ (Q b).vars, i = b ∨ i ∈ Set.range e) ∧
      (∀ z, eval (f z) (Q b) = 0) ∧ (∀ z, eval (f' z) (Q b) = 0) ∧
        eval (f w) (pderiv b (Q b)) ≠ 0) :
    ∀ᶠ z in 𝓝 w, ∃ z', ∃ a : ℂ, f z = a • f' z' := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact h.ne_zero w (by simpa using hw)
  obtain ⟨D, hD, hΦ⟩ :=
    exists_strict_fderiv_equiv e (Q := Q) (x := f w) fun b hb => ⟨(hQ b hb).2.1, (hQ b hb).2.2.2.2⟩
  set Φ : (ι → ℂ) → ι → ℂ := fun y i => if i ∈ Set.range e then y i else eval y (Q i) with hDeriv
  let G : ℂ × (Fin g → ℂ) → ι → ℂ := fun p => p.1 • f' p.2
  have hf' : HasStrictFDerivAt f' (fderiv ℂ f' w') w' :=
    (analytic_on_nhd_of_differentiable_on isOpen_univ h'.differentiable.differentiableOn w'
      trivial).hasStrictFDerivAt
  let G' : ℂ × (Fin g → ℂ) →L[ℂ] (ι → ℂ) :=
    c • (fderiv ℂ f' w').comp (.snd ℂ _ _) + (ContinuousLinearMap.fst ℂ ℂ (Fin g → ℂ)).smulRight
      (f' w')
  have hG : HasStrictFDerivAt G G' (c, w') :=
    (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (c, w'))).fun_smul
      (hf'.comp (c, w') (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (c, w'))))
  have hGNonneg : G (c, w') = f w := hw.symm
  have hPhiSpec6 : ∀ p, ∀ b ∉ Set.range e, Φ (G p) b = 0 := fun p b hb => by
    simp only [hDeriv, ite_eq_right hb, G]
    rw [eval_smul_of_isHomogeneous (hQ b hb).1, (hQ b hb).2.2.2.1, mul_zero]
  have hGEq3 : ∀ v, ∀ b ∉ Set.range e, D (G' v) b = 0 := fun v b hb => by
    have h1 := (hasStrictFDerivAt_pi'.1 ((hGNonneg ▸ hΦ).comp (c, w') hG) b).hasFDerivAt
    simp only [hPhiSpec6 _ b hb] at h1
    exact congrArg (· v) (h1.unique (hasFDerivAt_const _ _))
  let π : (ι → ℂ) →L[ℂ] (Option (Fin g) → ℂ) := .pi fun k => .proj (e k)
  have hinj : Function.Injective (π.comp G') := (injective_iff_map_eq_zero _).2 fun v hWitness => by
    have h1 : G' v = 0 := D.map_eq_zero_iff.1 <| funext fun b => by
      by_cases hb : b ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hb
        exact (hD _ k).trans (congrFun hWitness k)
      · exact hGEq3 v b hb
    replace h1 : c • fderiv ℂ f' w' v.2 + v.1 • f' w' = 0 := h1
    have h2 : v.2 = 0 := h'.hDerivNondeg w' v.2 (-(c⁻¹ * v.1)) <| by
      rw [← inv_smul_smul₀ hc (fderiv ℂ f' w' v.2), eq_neg_of_add_eq_zero_left h1, smul_neg,
        smul_smul, neg_smul]
    rw [h2, map_zero, smul_zero, zero_add] at h1
    exact Prod.ext ((smul_eq_zero.1 h1).resolve_right (h'.ne_zero w')) h2
  have hMapEq12 := (π.hasStrictFDerivAt.comp (c, w') hG).map_nhds_eq_of_surj <| LinearMap.range_eq_top.2
    <|
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [add_comm])).1 hinj
  have hL := hΦ.eventually_left_inverse
  have hcont : Tendsto f (𝓝 w) (𝓝 (f w)) := h.differentiable.continuous.continuousAt
  have hGAux4 : Tendsto G (𝓝 (c, w')) (𝓝 (f w)) := hGNonneg ▸ hG.continuousAt.tendsto
  have h1 := image_mem_map (m := fun p => π (G p)) (hGAux4.eventually hL)
  rw [hMapEq12, hGNonneg] at h1
  filter_upwards [hcont.eventually hL, (π.continuous.continuousAt.tendsto.comp hcont) h1] with z hz
    ⟨p, hp, hpz⟩
  refine ⟨p.2, p.1, ?_⟩
  rw [← hz]
  refine (congrArg _ (funext fun b => ?_)).trans hp
  by_cases hb : b ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hb
    simp only [hDeriv, ite_eq_left (Set.mem_range_self k)]
    exact (congrFun hpz k).symm
  · rw [hPhiSpec6 p b hb]
    simp only [hDeriv, ite_eq_right hb, (hQ b hb).2.2.1]

end Reduction24

end
