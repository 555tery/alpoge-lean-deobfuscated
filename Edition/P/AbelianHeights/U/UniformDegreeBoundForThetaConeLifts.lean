/- Reading edition
Uses monic equations from cone integrality and weighted scaling to obtain a uniform degree
bound for extensions realizing compatible theta data.
-/

module

public import P.AbelianHeights.C.ConeHeightAndThetaLiftingConditions

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Module

private theorem aeval_weighted_scale_complex {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

private theorem aeval_weighted_scale_eq_zero {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_weighted_scale_complex (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem finrank_adjoin_le_prod_degrees {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

theorem exists_uniform_theta_lift_degree_bound : BoundedDegreeThetaConeLift := by
  intro 𝒞 g M hT
  obtain ⟨-, hTProp, hTBound, value, c, hc, H⟩ := hT
  choose q hqm hQNotMem using 𝒞.integral
  refine ⟨∏ j, (q j).natDegree, ?_⟩
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨scale14, hKappaTower⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : thetaConstant M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have hKappaPos : scale14 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [hKappaTower, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [hKappaTower]
    ext
    simp
  obtain ⟨xs2, hzs⟩ : ∃ xs2 : 𝒞.θ ⊕ 𝒞.η → ℂ, xs2 = fun u =>
      scale14⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.thetaConePoint hTProp (fun j => value j τ) τ u := ⟨_, rfl⟩
  have hCompInl : xs2 ∘ Sum.inl = i ∘ (y ∘ hTProp) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.thetaConePoint, hKappaTower, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ hKappaPos _
  have hRelation2 : ∀ G ∈ 𝒞.I, aeval xs2 G = 0 := fun G hG => by
    rw [hzs]
    exact aeval_weighted_scale_eq_zero _ 𝒞.I 𝒞.blockOfSubmodules _ hrel _ hG
  have hDeltaEvalNeZero : aeval xs2 (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.homogeneous2 α
    rw [hzs, aeval_weighted_scale_complex hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hKappaPos)) hα
  have hScale : ∀ f, aeval xs2 (𝒞.W f) = scale14⁻¹ ^ 𝒞.k₁ * (c * thetaFrameDeterminant M τ (hTBound f)) := fun f => by
    rw [hzs, aeval_weighted_scale_complex (𝒞.weightedHomogeneous f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have hCoeffBound : (aeval (R := ℤ) xs2).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ hTProp)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval xs2 (rename Sum.inl P) = i (aeval (y ∘ hTProp) P)
    rw [aeval_rename, map_aeval_int, hCompInl]
  have hRoot5 : ∀ j, Polynomial.aeval (xs2 (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ hTProp)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) xs2).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hRelation2 _ (hQNotMem j)
    rw [Polynomial.hom_eval₂, hCoeffBound] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => xs2 (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact hRoot5 j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨xs2 (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have hPoint4 : i' ∘ 𝒞.combineConeCoordinates (y ∘ hTProp) y' = xs2 := by
    funext u
    rcases u with a | j
    · exact (congrFun hCompInl a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', hTProp, hTBound, y', c * scale14⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero hKappaPos)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have := finrank_adjoin_le_prod_degrees (K := L) (fun j => xs2 (Sum.inr j)) (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, hRoot5 j⟩) Finset.univ
    rwa [Finset.coe_univ, Set.image_univ] at this
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [map_aeval_int, hPoint4]
    exact hRelation2 G hG
  · intro h
    apply hDeltaEvalNeZero
    rw [← hPoint4, ← map_aeval_int, h, map_zero]
  · intro f
    rw [map_aeval_int, hPoint4, hScale f]
    ring

end ArithmeticCore.AbelianHeights2
