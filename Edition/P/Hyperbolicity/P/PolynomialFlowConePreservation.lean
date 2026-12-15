/- Reading edition
Uses iterated polynomial derivations and stability of boundary ideal restrictions to show
that flows preserve the cone and its boundary complement up to possible vanishing.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.P.PolynomialGradientAndEulerIdentity

noncomputable section

open Metric Set Filter Topology MvPolynomial

namespace ArithmeticCore.Hyperbolic2.Log2.PolynomialFlowConePreservation

def fieldDerivation {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : ComplexVec R) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) • pderiv l

theorem field_derivation_apply {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : ComplexVec R)
    (P : MvPolynomial (Fin N) ℂ) :
    fieldDerivation σ c P = ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) * pderiv l P := by
  simp [fieldDerivation]

theorem eval_field_derivation_eq_dot {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : ComplexVec R)
    (P : MvPolynomial (Fin N) ℂ) (z : ComplexVec N) :
    eval z (fieldDerivation σ c P) = evalGradient P z ⬝ᵥ evalFieldCombination σ z c := by
  simp only [field_derivation_apply, map_sum, map_mul, eval_C, evalGradient, evalFieldCombination, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem eval_field_derivation_eq_sum {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : ComplexVec R) (P : MvPolynomial (Fin N) ℂ) (z : ComplexVec N) :
    eval z (fieldDerivation σ c P) = ∑ i, c i * eval z (∑ j, σ i j * pderiv j P) := by
  simp only [field_derivation_apply, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem hasDerivAt_polynomial_along_curve {N : ℕ} {g : ℂ → ComplexVec N} {V : ComplexVec N} {t : ℂ} (hg : HasDerivAt g V t)
    (P : MvPolynomial (Fin N) ℂ) : HasDerivAt (fun s => eval (g s) P) (evalGradient P (g t) ⬝ᵥ V) t := by
  obtain ⟨L, hL, hDerivEq21⟩ := PolynomialGradientEuler.hasStrictFDerivAt_eval P (g t)
  have h := hL.hasFDerivAt.comp_hasDerivAt t hg
  rw [hDerivEq21] at h
  exact h

private theorem iteratedDeriv_eval_along_flow {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : ComplexVec R)
    {g : ℂ → ComplexVec N} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ t ∈ U, HasDerivAt g (evalFieldCombination σ (g t) c) t)
    (k : ℕ) : ∀ (P : MvPolynomial (Fin N) ℂ), ∀ t ∈ U,
      iteratedDeriv k (fun s => eval (g s) P) t = eval (g t) ((fieldDerivation σ c)^[k] P) := by
  induction k with
  | zero => intro P t _; simp
  | succ k ih =>
    intro P t ht
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (fieldDerivation σ c P) t ht]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hU.mem_nhds ht] with s hs
    rw [(hasDerivAt_polynomial_along_curve (hg s hs) P).deriv, eval_field_derivation_eq_dot]

private theorem eval_eq_zero_of_flow_jets_zero {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : ComplexVec R)
    {g : ℂ → ComplexVec N} (hg : ∀ t ∈ ball (0 : ℂ) 3, HasDerivAt g (evalFieldCombination σ (g t) c) t)
    (P : MvPolynomial (Fin N) ℂ) {a b : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball 0 3) (hb : b ∈ ball a r)
    (h : ∀ k, eval (g a) ((fieldDerivation σ c)^[k] P) = 0) : eval (g b) P = 0 := by
  have ha : a ∈ ball (0 : ℂ) 3 := hsub (mem_ball_self (pos_of_mem_ball hb))
  have hd : DifferentiableOn ℂ (fun s => eval (g s) P) (ball a r) := fun s hs =>
    (hasDerivAt_polynomial_along_curve (hg s (hsub hs)) P).differentiableAt.differentiableWithinAt
  rw [← Complex.taylorSeries_eq_on_ball' hb hd]
  simp [iteratedDeriv_eval_along_flow σ c isOpen_ball hg _ P a ha, h]

private theorem gradient_dot_tangent_eq_zero (hC : ConeGeometry3) {N n : ℕ} (C : Cone N n) {P : MvPolynomial (Fin N) ℂ}
    (hP : ∀ z ∈ C.periodPoints2, eval z P = 0) {z : ComplexVec N} (hz : z ∈ C.periodPoints2) {V : ComplexVec N} (hV : C.IsTangent2 z V) :
    evalGradient P z ⬝ᵥ V = 0 := by
  obtain ⟨hScale9, ⟨V₀, hframe⟩, hSpan, growthLabelVertex, -⟩ := (hC N n C).2.2 z hz
  obtain ⟨L, hL, hDerivEq21⟩ := PolynomialGradientEuler.hasStrictFDerivAt_eval P z
  obtain ⟨χ, hχ, hInitial, hRealization⟩ := growthLabelVertex V₀ hframe
  have hChiNeZero : χ 0 = z := by simpa [chartFrame2] using congrFun hInitial 0
  have hKer : ∀ a, L ((Fin.cons z V₀ : Fin (n + 1) → ComplexVec N) a) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · have h1 : HasDerivAt (fun s : ℂ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
      have hd : HasDerivAt (fun s : ℂ => eval (s • z) P) (L z) 1 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℂ) h1 (by simp)
      have hEvalZero62 : (fun s : ℂ => eval (s • z) P) =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
        exact hP _ (hScale9 s hs).1
      simpa using hd.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hEvalZero62)
    · have hj : fderiv ℂ χ 0 (restrictToVar j) = V₀ j := by simpa [chartFrame2] using congrFun hInitial j.succ
      have h1 : HasDerivAt (fun s : ℂ => s • (restrictToVar j : ComplexVec n)) (restrictToVar j) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (restrictToVar j : ComplexVec n)
      have h2 : HasDerivAt (fun s : ℂ => χ (s • restrictToVar j)) (fderiv ℂ χ 0 (restrictToVar j)) 0 :=
        hχ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
      have hd : HasDerivAt (fun s : ℂ => eval (χ (s    • restrictToVar j)) P) (L (fderiv ℂ χ 0 (restrictToVar j))) 0 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)   h2 (by simp [hChiNeZero])
      have ht : Tendsto (fun s : ℂ => s • (restrictToVar j : ComplexVec n)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℂ => s • (restrictToVar j : ComplexVec n) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0
      have hEvalZero62 : (fun s : ℂ => eval (χ (s • restrictToVar j)) P) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ht.eventually hRealization] with s hs
        exact hP _ hs.1
      have := hd.unique ((hasDerivAt_const (0 : ℂ) (0  : ℂ)).congr_of_eventuallyEq hEvalZero62)
      simpa [hj] using this
  have hle : Submodule.span ℂ (Set.range (Fin.cons z V₀ : Fin (n + 1) → ComplexVec N)) ≤
      LinearMap.ker (L : ComplexVec N →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hKer a
  rw [← hDerivEq21]
  exact hle (hSpan _ hframe V hV)

private theorem field_derivation_vanishes_on_cone (hC : ConeGeometry3) {N n : ℕ} (C : Pair N n) (c : ComplexVec C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : ∀ z ∈ C.periodPoints2, eval z P = 0) :
    ∀ z ∈ C.periodPoints2, eval z (fieldDerivation C.field c P) = 0 := fun z hz => by
  rw [eval_field_derivation_eq_dot]
  exact gradient_dot_tangent_eq_zero hC C.toCone hP hz ((C.fibre z hz).1 c)

private theorem iterate_derivation_vanishes_on_cone (hC : ConeGeometry3) {N n : ℕ} (C : Pair N n) (c : ComplexVec C.R) (k : ℕ) :
    ∀ {P : MvPolynomial (Fin N) ℂ}, (∀ z ∈ C.periodPoints2, eval z P = 0) →
      ∀ z ∈ C.periodPoints2, eval z ((fieldDerivation C.field c)^[k] P) = 0 := by
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    exact ih (field_derivation_vanishes_on_cone hC C c hP)

theorem flow_one_mem_cone_or_zero (hC : ConeGeometry3) {N n : ℕ} (C : Pair N n) (c : ComplexVec C.R) (g : ℂ → ComplexVec N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (evalFieldCombination C.field (g t) c) t) (h0 : g 0 ∈ C.periodPoints2) :
    g 1 ∈ insert 0 C.periodPoints2 := by
  by_cases h1 : g 1 = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, fun j => ?_⟩)
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  exact eval_eq_zero_of_flow_jets_zero C.field c hg _ subset_rfl hmem fun k =>
    iterate_derivation_vanishes_on_cone hC C c k (fun z hz => hz.2 j) _ h0

private def restrictedBoundaryIdeal {N n : ℕ} (C : Pair N n) : Set (MvPolynomial (Fin N) ℂ) :=
  {P | ∃ Q ∈ Ideal.span (Set.range C.basePolys), ∀ z ∈ C.periodPoints2, eval z P = eval z Q}

private theorem boundary_ideal_mem_restricted {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.basePolys)) : Q ∈ restrictedBoundaryIdeal C :=
  ⟨Q, hQ, fun _ _ => rfl⟩

private theorem restricted_boundary_mem_congr {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ restrictedBoundaryIdeal C) (h : ∀ z ∈ C.periodPoints2, eval z P' = eval z P) : P' ∈ restrictedBoundaryIdeal C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨Q, hQ, fun z hz => (h z hz).trans (hPQ z hz)⟩

private theorem restricted_boundary_add {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ restrictedBoundaryIdeal C) (hP' : P' ∈ restrictedBoundaryIdeal C) : P + P' ∈ restrictedBoundaryIdeal C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨Q', hQ', hPQ'⟩ := hP'
  exact ⟨Q + Q', add_mem hQ hQ', fun z hz => by simp [hPQ z hz, hPQ' z hz]⟩

private theorem restricted_boundary_mul_left {N n : ℕ} {C : Pair N n} (A : MvPolynomial (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ restrictedBoundaryIdeal C) : A * P ∈ restrictedBoundaryIdeal C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨A * Q, Ideal.mul_mem_left _ A hQ, fun z hz => by simp [hPQ z hz]⟩

private theorem boundary_generator_deriv_mem {N n : ℕ} (C : Pair N n) (c : ComplexVec C.R) (l : Fin C.s) :
    fieldDerivation C.field c (C.basePolys l) ∈ restrictedBoundaryIdeal C := by
  choose A hA using fun i => C.eval_pairing_cancels i l
  refine restricted_boundary_mem_congr (P := ∑ i, MvPolynomial.C (c i) * ∑ l', A i l' * C.basePolys l')
    (boundary_ideal_mem_restricted (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l' _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l', rfl⟩)))) fun z hz => ?_
  rw [eval_field_derivation_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i z hz, map_mul, eval_C]

private theorem boundary_ideal_deriv_mem_restricted {N n : ℕ} (C : Pair N n) (c : ComplexVec C.R)
    {Q : MvPolynomial (Fin N) ℂ} (hQ : Q ∈ Ideal.span (Set.range C.basePolys)) :
    fieldDerivation C.field c Q ∈ restrictedBoundaryIdeal C := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact boundary_generator_deriv_mem C c l
  | zero => simpa using boundary_ideal_mem_restricted (Ideal.zero_mem _)
  | add x y _ _ hx hy => simpa using restricted_boundary_add hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact restricted_boundary_add (restricted_boundary_mul_left a ih)
      (boundary_ideal_mem_restricted (Ideal.mul_mem_right _ _ hx))

private theorem restricted_boundary_deriv_mem {N n : ℕ} (hC : ConeGeometry3) (C : Pair N n) (c : ComplexVec C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ restrictedBoundaryIdeal C) : fieldDerivation C.field c P ∈ restrictedBoundaryIdeal C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  have hsplit : fieldDerivation C.field c P = fieldDerivation C.field c (P - Q) + fieldDerivation C.field c Q := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine restricted_boundary_add (restricted_boundary_mem_congr (boundary_ideal_mem_restricted (Ideal.zero_mem _))
    fun z hz => ?_) (boundary_ideal_deriv_mem_restricted C c hQ)
  rw [field_derivation_vanishes_on_cone hC C c (fun w hw => by simp [hPQ w hw]) z hz, map_zero]

private theorem eval_boundary_ideal_eq_zero {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.basePolys)) {z : ComplexVec N} (hz : ∀ l, eval z (C.basePolys l) = 0) : eval z Q = 0 := by
  have hle : Ideal.span (Set.range C.basePolys) ≤ RingHom.ker (eval z) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hz l
  exact hle hQ

theorem flow_one_mem_boundary_compl_or_zero (hC : ConeGeometry3) {N n : ℕ} (C : Pair N n) (c : ComplexVec C.R) (g : ℂ → ComplexVec N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (evalFieldCombination C.field (g t) c) t) (h0 : g 0 ∈ C.openLocus) :
    g 1 ∈ insert 0 C.openLocus := by
  rcases Set.mem_insert_iff.mp (flow_one_mem_cone_or_zero hC C c g hg h0.1) with h1 | h1
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, ?_⟩)
  by_contra hb
  simp only [not_exists, ne_eq, not_not] at hb
  obtain ⟨l, hl⟩ := h0.2
  apply hl
  have hsub : ball (1 : ℂ) 2 ⊆ ball 0 3 := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le t 1
    rw [norm_one] at this
    linarith
  have hmem : (0 : ℂ) ∈ ball (1 : ℂ) 2 := by rw [mem_ball, dist_comm, dist_zero_right, norm_one]; norm_num
  have hIterate : ∀ k, (fieldDerivation C.field c)^[k] (C.basePolys l) ∈ restrictedBoundaryIdeal C := by
    intro k
    induction k with
    | zero => exact boundary_ideal_mem_restricted (Ideal.subset_span ⟨l, rfl⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact restricted_boundary_deriv_mem hC C c ih
  refine eval_eq_zero_of_flow_jets_zero C.field c hg (C.basePolys l) hsub hmem fun k => ?_
  obtain ⟨Q, hQ, hPQ⟩ := hIterate k
  rw [hPQ _ h1, eval_boundary_ideal_eq_zero hQ hb]

end ArithmeticCore.Hyperbolic2.Log2.PolynomialFlowConePreservation
