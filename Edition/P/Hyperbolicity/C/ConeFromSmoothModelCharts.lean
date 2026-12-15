/- Reading edition
Constructs a cone from smooth model charts and a transcendence degree hypothesis using
homogeneous equations over the base field that vanish at the model coordinates.
-/

import P.Hyperbolicity.T.TwistedDerivationsOnCharts
import P.Hyperbolicity.E.EulerGradientsAndLeftExtension

noncomputable section

open MvPolynomial TensorProduct ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2.JacobianRankCriterion

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

theorem exists_cone_of_smooth_charts {n : ℕ} (Y : ImportedModel k K) (hK : HasTrdeg2 k K n)
    (hsmooth : ∀ b, Algebra.Smooth k (Y.chart2 b)) :
    ∃ (C : Cone (Y.M + 1) n) (G : Fin C.count → MvPolynomial (Fin (Y.M + 1)) k),
      (∀ j, C.eqn j = map (algebraMap k ℂ) (G j)) ∧
      (∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0) ∧ IsHomogeneousRelationLocus (k := k) Y.x C.periodPoints2 := by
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
            smooth := ?_ }, G, fun _ => rfl, fun j => ⟨e j, he j, (hGMem2 j).2⟩, ?_⟩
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

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
