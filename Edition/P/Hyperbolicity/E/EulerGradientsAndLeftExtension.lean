/- Reading edition
Combines Euler relations for homogeneous gradients, dehomogenized gradient scaling, a
transverse rank increment lemma, and spanning subfamily extraction to prove the left
extension condition for smooth charts.
-/

import P.Hyperbolicity.J.JacobianKaehlerRankSum
import P.Hyperbolicity.L.LocalGeneratorsFromJacobianSpan
import P.Hyperbolicity.K.KaehlerRankOfSmoothCharts
import P.Hyperbolicity.H.HomogeneousRelationIdealGenerators

namespace ArithmeticCore.Hyperbolic2.JacobianRankCriterion

open MvPolynomial TensorProduct ArithmeticCore.V.SchemeSetting2

variable {k : Type} [Field k] {N : ℕ}

theorem gradient_X_sub_one_eq_single {F : Type} [CommRing F] [Algebra k F]
    (φ : MvPolynomial (Fin N) k →ₐ[k] F) (b : Fin N) :
    evaluatedGradient φ (X b - 1) = Pi.single b 1 := by
  funext i
  by_cases h : i = b
  · subst h; simp [evaluatedGradient, pderiv_X]
  · simp [evaluatedGradient, pderiv_X, h, Ne.symm h]

theorem euler_gradient_relation_eq_zero {F : Type} [CommRing F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {z : Fin N → F} (hz : aeval z G = 0) :
    ∑ i, z i * evaluatedGradient (aeval z) G i = 0 := by
  have := congrArg (aeval z) hG.sum_X_mul_pderiv
  simpa [evaluatedGradient, map_sum, hz] using this

theorem gradient_eq_pow_smul_dehomogenized {F : Type} [Field F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0) :
    (fun i => aeval y (pderiv i G)) = (y b) ^ (e - 1) • evaluatedGradient (aeval ((y b)⁻¹ • y)) G := by
  funext i
  simp only [evaluatedGradient, Pi.smul_apply, smul_eq_mul]
  rw [aeval_smul_of_is_homogeneous10 (hG.pderiv (i := i)), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb,
    one_pow, one_mul]

theorem finrank_span_insert_transverse {F : Type} [Field F] {ι : Type} (z v : Fin N → F)
    (w : ι → Fin N → F) (hWitness : ∑ i, z i * v i ≠ 0) (hw : ∀ j, ∑ i, z i * w j i = 0) :
    Module.finrank F (Submodule.span F (insert v (Set.range w))) =
      Module.finrank F (Submodule.span F (Set.range w)) + 1 := by
  classical
  let f : (Fin N → F) →ₗ[F] F := ∑ i, z i • LinearMap.proj i
  have hf : ∀ u, f u = ∑ i, z i * u i := fun u => by simp [f]
  have hNz2 : v ≠ 0 := by rintro rfl; simp at hWitness
  have hW2 : v ∉ Submodule.span F (Set.range w) := by
    intro hmem
    have hle : Submodule.span F (Set.range w) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hf, hw j]
    exact hWitness (by simpa [hf] using hle hmem)
  have hdis : Submodule.span F {v} ⊓ Submodule.span F (Set.range w) = ⊥ := by
    rw [← disjoint_iff]
    exact ((Submodule.disjoint_span_singleton' hNz2).mpr hW2).symm
  rw [Submodule.span_insert]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v})
    (Submodule.span F (Set.range w))
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton hNz2] at this
  omega

theorem exists_linearIndependent_spanning_subfamily {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (v : ι → V) {c : ℕ}
    (hc : Module.finrank F (Submodule.span F (Set.range v)) = c) :
    ∃ μ : Fin c → ι, LinearIndependent F (v ∘ μ) ∧
      Submodule.span F (Set.range (v ∘ μ)) = Submodule.span F (Set.range v) := by
  classical
  obtain ⟨s, hs, hKernel14, hli⟩ := exists_linearIndependent F (Set.range v)
  have : Fintype s := hli.setFinite.fintype
  have hcard : Fintype.card s = c := by
    rw [← hc, ← hKernel14, finrank_span_set_eq_card hli, Set.toFinset_card]
  let e : Fin c ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ a : Fin c, ∃ j, v j = (e a : V) := fun a => hs (e a).2
  choose μ hμ using hpre
  have hPlaceAux : v ∘ μ = Subtype.val ∘ e := funext hμ
  refine ⟨μ, ?_, ?_⟩
  · rw [hPlaceAux]
    exact hli.comp e e.injective
  · have hr : Set.range (v ∘ μ) = s := by
      rw [hPlaceAux, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, hKernel14]

end ArithmeticCore.Hyperbolic2.JacobianRankCriterion

namespace ArithmeticCore.Hyperbolic2

open MvPolynomial TensorProduct ArithmeticCore.V.SchemeSetting2 JacobianRankCriterion

theorem leftExtensionCondition_holds : ConeOfSmoothModel := by
  intro k K _ _ _ _ n Y hK hsmooth
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, hGMem2, hGSpec5⟩ := exists_finite_homogeneous_generators3 (k := k) Y.x
  choose e he using fun j => (hGMem2 j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.chart2 b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hPiAeval : ∀ b p, ((π b p : Y.chart2 b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.chart2 b).val (π b p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : ∀ b, Function.Surjective (π b) := by
    rintro b ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((hPiAeval b p).trans hp)⟩
  let g : ∀ b, Option (Fin r) → MvPolynomial (Fin (Y.M + 1)) k := fun b o => o.elim (X b - 1) G
  have hKer : ∀ b, Ideal.span (Set.range (g b)) = RingHom.ker (π b) := by
    intro b
    have h1 : RingHom.ker (π b) = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← hPiAeval]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, ker_aeval_dehomogenized _ _ (Y.x_ne b), Option.range_eq, Ideal.span_insert, Ideal.span_insert,
      ← hGSpec5]
    rfl
  have hN : n + 1 ≤ Y.M + 1 := by
    have hKernel14 := finrank_jacobian_add_kaehler_eq (F := K) (π 0) (hπ 0) (g 0) (hKer 0)
    rw [finrank_kaehler_chart_eq_trdeg Y hK 0] at hKernel14
    have hNonzero : Submodule.span K (Set.range fun j =>
        evaluatedGradient ((IsScalarTower.toAlgHom k (Y.chart2 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
      intro h0
      have := (Submodule.span_eq_bot.mp h0) _ ⟨none, rfl⟩
      simp [g, gradient_X_sub_one_eq_single] at this
    have hpos := Nat.pos_of_ne_zero fun h0 => hNonzero (Submodule.finrank_eq_zero.mp h0)
    omega
  refine ⟨{ count := r
            codim := Y.M + 1 - (n + 1)
            eqn := fun j => map (algebraMap k ℂ) (G j)
            dim := by omega
            homogeneous := fun j => ⟨e j, (he j).map _⟩
            smooth := ?_ }, ?_⟩
  · intro y hy0 hy
    have hVanish49 : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have hContainsBounded2 : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, aeval_smul_of_is_homogeneous10 (he j), hVanish49 j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← hKer b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact hContainsBounded2 j
    let χ : Y.chart2 b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm.toAlgHom
    have hχ : ∀ p, χ (π b p) = aeval z p := by
      intro p
      have : (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p) =
          Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      change Ideal.Quotient.liftₐ _ (aeval z) hle
        ((Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p)) = _
      rw [this]
      rfl
    let : Algebra (Y.chart2 b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.chart2 b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.chart2 b) ℂ).comp (π b) = aeval z := by
      ext i
      exact hχ (X i)
    have hKernel14 := finrank_jacobian_add_kaehler_eq (F := ℂ) (π b) (hπ b) (g b) (hKer b)
    rw [finrank_kaehler_baseChange_const (L := K) (finrank_kaehler_chart_eq_trdeg Y hK b), hφ] at hKernel14
    set w : Fin r → Fin (Y.M + 1) → ℂ := fun j => evaluatedGradient (aeval z) (G j) with hw
    have hLogEq : (Set.range fun o => evaluatedGradient (aeval z) (g b o)) =
        insert (Pi.single b 1) (Set.range w) := by
      rw [Option.range_eq]
      simp only [g, Option.elim, gradient_X_sub_one_eq_single]
      rfl
    have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Y.M + 1 - (n + 1) := by
      have := finrank_span_insert_transverse z (Pi.single b 1) w
        (by simp [Pi.single_apply, hzb])
        (fun j => euler_gradient_relation_eq_zero (he j) (hContainsBounded2 j))
      rw [← hLogEq] at this
      omega
    obtain ⟨μ, hMuMem4, hMuSpec5⟩ := exists_linearIndependent_spanning_subfamily w hW
    obtain ⟨h, hhNonneg2, hh⟩ := exists_multiplier_of_jacobian_span (F := ℂ) (π b) (hπ b) (g b) (hKer b)
      (Option.map μ) (by
        rw [hφ]
        intro o
        cases o with
        | none => exact Submodule.subset_span ⟨none, rfl⟩
        | some j =>
          have hj : w j ∈ Submodule.span ℂ (Set.range (w ∘ μ)) :=
            hMuSpec5 ▸ Submodule.subset_span ⟨j, rfl⟩
          refine Submodule.span_mono ?_ hj
          rintro _ ⟨a, rfl⟩
          exact ⟨some a, rfl⟩)
    have hhNeZero : aeval z h ≠ 0 := by
      rw [← hφ, AlgHom.comp_apply]
      exact hhNonneg2
    have hmem : ∀ j, h * G j ∈ Ideal.span (insert (X b - 1) (Set.range (G ∘ μ))) := by
      intro j
      have hj := hh (some j)
      rw [Option.range_eq] at hj
      exact hj
    have hH : ∀ j, ∃ H, aeval y H ≠ 0 ∧ H * G j ∈ Ideal.span (Set.range (G ∘ μ)) := fun j =>
      exists_multiplier_clearing_dehomogenization (f := G ∘ μ) (fun a => ⟨e (μ a), he (μ a)⟩) ⟨e j, he j⟩ hb hhNeZero
        (hmem j)
    choose H hNe47 hHMem using hH
    refine ⟨μ, ?_, map (algebraMap k ℂ) (∏ j, H j), ?_, ?_⟩
    · have hgr : ∀ j, evalGradient (map (algebraMap k ℂ) (G j)) y = (y b) ^ (e j - 1) • w j := by
        intro j
        rw [hw, ← gradient_eq_pow_smul_dehomogenized (he j) hb]
        funext i
        simp [evalGradient, pderiv_map, MvPolynomial.eval_map, aeval_def]
      convert hMuMem4.units_smul fun a => Units.mk0 ((y b) ^ (e (μ a) - 1)) (pow_ne_zero _ hb) using 1
      funext a
      simp [hgr, Units.smul_def]
    · rw [MvPolynomial.eval_map, ← aeval_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hNe47 j
    · intro j
      have h1 : (∏ i, H i) * G j ∈ Ideal.span (Set.range (G ∘ μ)) := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem H (Finset.mem_univ j)
        rw [hc, mul_comm (H j) c, mul_assoc]
        exact Ideal.mul_mem_left _ _ (hHMem j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have hVanish49 : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := hGSpec5 ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hVanish49 j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (hGMem2 j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end ArithmeticCore.Hyperbolic2
