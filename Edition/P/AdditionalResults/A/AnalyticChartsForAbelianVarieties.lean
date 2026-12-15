/- Reading edition
Obtains a standard étale chart at the identity and an analytic group chart with surjective
positive power maps and differentiability properties for endomorphisms and conjugation.
-/

import P.AdditionalResults.C.ComplexPointTopologyAndCompactness
import P.AdditionalResults.S.StandardEtaleComplexCoordinates
import P.AdditionalResults.P.PowerMapNeighborhoodsAndPointLifts

namespace AbelianVarietyArithmetic.ComplexPoints

open CategoryTheory AlgebraicGeometry MonObj TorsionInertia Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem exists_standard_etale_identity_chart (A : AbelianVariety3 F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : affineSpecOver F S ⟶ A.X)
    (_ : IsOpenImmersion (hasCompatibleGaloisLift θ)) (o : S →ₐ[F] ℂ), 1 = translateWitt o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := exists_affine_chart_at_point (1 : affineSpecOver F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : hasCompatibleGaloisLift θ ≫ A.X.hom = specMapOfRingHom (algebraMap F R) := Over.w θ
  have h1 : Smooth (specMapOfRingHom (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, translateWitt (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (specMapOfRingHom (algebraMap R (Localization.Away f)) ≫ hasCompatibleGaloisLift θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← specOverMap_comp]
  congr 2
  ext a
  simp

theorem reduction_main (A : AbelianVariety3 F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (affineSpecOver F ℂ ⟶ A.X) (Fin g → ℂ)),
    IsChart2 e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : affineSpecOver F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (affineSpecOver F ℂ ⟶ A.X) → (affineSpecOver F ℂ ⟶ A.X), (∀ P, specMapOfRingHom (starRingEnd ℂ) ≫ hasCompatibleGaloisLift P = hasCompatibleGaloisLift (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := exists_standard_etale_identity_chart A
  obtain ⟨t, e₀, a1, a2, a3, hMulLeftLe⟩ := exists_standard_etale_coordinates (n := n) o
  have prodB : e₀ o = 0 := funext fun l => by simp [a2]
  have b1 : e₀.symm 0 = o := by rw [← prodB, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : OpenPartialHomeomorph (affineSpecOver F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (translateWitt w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = translateWitt (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (openEmbedding_affine_chart θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (openEmbedding_affine_chart θ), fun _ => rfl⟩
  have hAnalytic2 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : affineSpecOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      translateWitt (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (translateWitt (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hDataZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ := exists_local_chart_transition θ h (congrArg hasCompatibleGaloisLift (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hDataZ (g (t l))).div ((hDataZ f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
    filter_upwards [(hDataZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart2 e := ⟨e1, by rw [ho, e2, prodB], by
    simp only [e3, mul_affine_points]
    refine hAnalytic2 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mul_affine_points, Prod.fst_zero, Prod.snd_zero, b1, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : affineSpecOver F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨specMapOfRingHom o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (hasCompatibleGaloisLift θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (hasCompatibleGaloisLift θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := exists_basicOpen_subset (h2.preimage (hasCompatibleGaloisLift θ).continuous) h3
      refine h4 (hMulLeftLe hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(continuous_affine_point_map θ).continuousAt.preimage_mem_nhds (ho ▸ range_pow_mem_nhds_one hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra hAnalytic48
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit hAnalytic48))
        ⟨hasCompatibleGaloisLift Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => hasCompatibleGaloisLift P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := exists_complex_point_lift φ.left (hasCompatibleGaloisLift P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [e3, Category.assoc]
    exact (hAnalytic2 _ _ a3 (by rw [b1, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : affineSpecOver F ℂ ⟶ A.X, hasCompatibleGaloisLift P ≫ A.X.hom = specMapOfRingHom (algebraMap F ℂ) := fun P => Over.w P
    have h1 : specMapOfRingHom ((starRingEnd ℂ).comp (algebraMap F ℂ)) = specMapOfRingHom (algebraMap F ℂ) := by
      rw [specMap_comp3, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (specMap_injective2 h1)⟩
    have h2 : ∀ P, c P = translateWitt s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (openEmbedding_affine_chart θ).injective (by
      simp only [specOverMap_comp, Category.assoc, ← ho, comp_one])
    constructor
    · refine continuous_of_affine_tests fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← specOverMap_comp]
      exact (continuous_affine_point_map h).comp (copyIndex.continuous_iff.2 (continuous_pi fun a => (continuous_eval2 a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [prodB ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [e3, h2, ← Category.assoc, ← specOverMap_comp, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end AbelianVarietyArithmetic.ComplexPoints
