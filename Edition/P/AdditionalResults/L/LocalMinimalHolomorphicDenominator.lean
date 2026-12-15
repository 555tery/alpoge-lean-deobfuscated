/- Reading edition
Constructs a local holomorphic denominator for a quotient that divides every other
holomorphic denominator on each smaller open subset.
-/

import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.C.ContourMomentsAndMinimalDenominators
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X} {σ : RingAut ℂ}

open Metric Polynomial in
theorem exists_local_minimal_denominator {W : Set (Fin g → ℂ)} (hW : IsOpen W) {x} (hx : x ∈ W) {p b : (Fin g → ℂ) → ℂ}
    (hp : DifferentiableOn ℂ p W) (hb : DifferentiableOn ℂ b W) (h₀ : ∃ᶠ z in 𝓝 x, b z ≠ 0) :
    ∃ (W₁ : Set _) (q p' : (Fin g → ℂ) → ℂ), IsOpen W₁ ∧ x ∈ W₁ ∧ W₁ ⊆ W ∧ DifferentiableOn ℂ q W₁ ∧
      DifferentiableOn ℂ p' W₁ ∧ (∀ z ∈ W₁, p z * q z = p' z * b z) ∧ ∀ W₂ ⊆ W₁, IsOpen W₂ →
        ∀ a a' : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ a W₂ → DifferentiableOn ℂ a' W₂ →
          (∀ z ∈ W₂, p z * a z = a' z * b z) →
            ∃ c, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z * q z := by
  obtain ⟨v, hvSpec⟩ := exists_line_frequently_ne_zero hW hx hb h₀
  have hContinuous : Continuous fun q : (Fin g → ℂ) × ℂ => q.1 + q.2 • v := by fun_prop
  have hOpenPre := hW.preimage hContinuous
  have dp : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => p (q.1 + q.2 • v)) _ :=
    hp.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  have hDiffOn : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => b (q.1 + q.2 • v)) _ :=
    hb.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  obtain ⟨r, η, hEtaPos2, -, hrAux, hη⟩ := exists_uniform_nonvanishing_circle hOpenPre hDiffOn (w := x) (by simpa) hvSpec one_pos
  have hBallSub : ball x η ⊆ W := fun z hz => by simpa using (hη z hz).1 0 (mem_closedBall_self hEtaPos2.le)
  have hCauchy : ∀ {f : (Fin g → ℂ) → ℂ}, DifferentiableOn ℂ f W → ∀ z ∈ ball x η,
      AnalyticOnNhd ℂ (fun ζ : ℂ => f (z + ζ • v)) (closedBall 0 r) := fun hf z hz ζ k =>
    (CompactHolomorphicControl.analyticOnNhd_of_differentiableOn hW hf _ ((hη z hz).1 ζ k)).fun_comp_of_eq (by fun_prop) rfl
  let φ := fun z => (fun ζ : ℂ => p (z + ζ • v)) / fun ζ : ℂ => b (z + ζ • v)
  have core := fun z hz => quotient_moment_annihilator_props hEtaPos2 (hCauchy hp z hz) (hCauchy hb z hz) (hη z hz).2
  have hDiffBall : ∀ S, DifferentiableOn ℂ (fun z => contourMoment (φ z) r S) (ball x η) := fun S z hz => by
    simp only [contourMoment, lsum_apply, Polynomial.sum, LinearMap.smulRight_apply]
    refine (DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_const_smul (differentiableAt_circle_integral
      (hDiffOn.continuousOn.isOpen_inter_preimage hOpenPre isOpen_compl_singleton)
      (F := fun q => q.2 ^ k * (p (q.1 + q.2 • v) * (b (q.1 + q.2 • v))⁻¹))
      (DifferentiableOn.mul (by fun_prop) ((dp.mono fun _ k => k.1).mul
        ((hDiffOn.mono fun _ k => k.1).inv fun _ k => k.2))) hEtaPos2.le fun ζ k =>
      ⟨(hη z hz).1 ζ (sphere_subset_closedBall k), (hη z hz).2 ζ k⟩) _).differentiableWithinAt
  have hMatrixDiff : ∀ {d : ℕ} (A : (Fin g → ℂ) → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j, DifferentiableOn ℂ (A · i j) (ball x η)) →
        DifferentiableOn ℂ (fun z => (A z).det) (ball x η) := fun A hA => by
    simp only [det_apply']
    refine .fun_sum fun σ _ => .const_mul ?_ _
    induction (Finset.univ : Finset (Fin _)) using Finset.induction_on with
    | empty => simp
    | insert i s k ih => simpa only [Finset.prod_insert k] using (hA _ _).fun_mul ih
  have ex : ∃ d : ℕ, ∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < d ∧ IsMomentAnnihilator (φ z) r S := by
    by_contra! k
    choose y hRel25 y2 using k
    choose T hT using fun d => exists_moment_matrix_det_ne_zero fun S a b => by_contra fun c => y2 d S c a b
    have := (isOpen_ball (x := x) (ε := η)).baireSpace
    obtain ⟨z, hz⟩ := @Dense.nonempty _ _ _ ⟨⟨x, mem_ball_self hrAux⟩⟩ (dense_iInter_of_isOpen_nat
      (f := fun d => {z : ball x η | (of fun a (i : Fin d) => contourMoment (φ z) r (X ^ i.1 * T d a)).det ≠ 0})
      (fun d => isOpen_ne_fun (hMatrixDiff _ fun _ _ => hDiffBall _).continuousOn.domRestrict continuous_const)
      fun d z => mem_closure_iff_frequently.2 (by
        have := frequently_ne_zero_on_ball (hMatrixDiff _ fun _ _ => hDiffBall _) (hRel25 d) (hT d) z z.2
        rwa [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq, frequently_map] at this))
    obtain ⟨Q, q0, hQVanish⟩ := (core z z.2).1
    exact q0 (annihilator_eq_zero_of_det_ne_zero (Set.mem_iInter.1 hz (Q.natDegree + 1)) Q (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)) hQVanish)
  obtain ⟨d, hd, y, hRel25, y2⟩ : ∃ d : ℕ,
      (∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < (d + 1 : ℕ) ∧ IsMomentAnnihilator (φ z) r S) ∧
      ∃ z ∈ ball x η, ∀ S : ℂ[X], S ≠ 0 → S.degree < d → ¬ IsMomentAnnihilator (φ z) r S := by
    classical
    obtain ⟨d, e⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun e => by
      obtain ⟨S, a, b, -⟩ := Nat.find_spec ex x (mem_ball_self hrAux)
      exact a (eq_sum_coeff_of_degree_lt (e ▸ b))
    exact ⟨d, (show Nat.find ex = d + 1 from e) ▸ Nat.find_spec ex, by simpa using Nat.find_min ex (e ▸ d.lt_succ_self)⟩
  obtain ⟨T, hT⟩ := exists_moment_matrix_det_ne_zero fun S a b => by_contra fun c => y2 S c a b
  let A := fun z => of fun a (i : Fin d) => contourMoment (φ z) r (X ^ i.1 * T a)
  have hLineDeriv := hMatrixDiff A fun _ _ => hDiffBall _
  have hRho := frequently_ne_zero_on_ball hLineDeriv hRel25 hT
  have hMonicRoots : ∀ c : Fin d → ℂ, (X ^ d + ∑ i, C (c i) * X ^ i.1).Monic ∧
      (X ^ d + ∑ i, C (c i) * X ^ i.1).degree = d := fun c => ⟨monic_X_pow_add (degree_sum_fin_lt c),
    by rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c),
      degree_X_pow]⟩
  have key := fun z hz (h : (A z).det ≠ 0) c hc => ((core z hz).2 _ (by
    obtain ⟨S, a, b, e⟩ := hd z hz
    exact annihilator_of_cramer_coefficients h a b e (c := c) hc)).imp_right fun k => k (hMonicRoots c).1 fun S a =>
      annihilator_eq_zero_of_det_ne_zero h S ((hMonicRoots c).2 ▸ a)
  choose c c1 c2 using fun i => holomorphic_dvd_of_norm_bound isOpen_ball (C := max r 1 ^ d * d.choose (d / 2))
    (f := fun z => (A z).cramer (fun a => -contourMoment (φ z) r (X ^ d * T a)) i)
    (hMatrixDiff _ fun a j => by
      simp only [updateCol_apply]
      split_ifs
      exacts [(hDiffBall _).neg, hDiffBall _]) hLineDeriv hRho fun z hz h => by
      have e := fun i => (div_mul_cancel₀ ((A z).cramer (fun a => -contourMoment (φ z) r (X ^ d * T a)) i) h).symm
      have := coeff_bdd_of_roots_le (RingHom.id ℂ) (hMonicRoots _).1 (IsAlgClosed.splits _)
        (natDegree_eq_of_degree_eq_some (hMonicRoots _).2).le
        (fun ζ k => ((key z hz h _ e).2.1 ζ (by simpa using (mem_roots'.1 k).2)).1) i
      rw [e i, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [coeff_X_pow, Fin.val_inj, i.2.ne] using this
  replace key := fun z hz h => key z hz h (c · z) fun i => c2 i z hz
  let G := fun q : (Fin g → ℂ) × ℂ => (X ^ d + ∑ i, C (c i q.1) * X ^ i.1).eval q.2
  have hGDiff : DifferentiableOn ℂ G (Prod.fst ⁻¹' ball x η) := by
    simp only [G, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    exact .add (by fun_prop) (.fun_sum fun i _ =>
      ((c1 i).comp (f := Prod.fst) differentiableOn_fst fun _ k => k).mul (by fun_prop))
  have hOpenPreimage := (isOpen_ball (x := x) (ε := η)).preimage (continuous_fst (Y := ℂ))
  have dq : DifferentiableOn ℂ (fun z => G (z, 0)) (ball x η) := hGDiff.comp (by fun_prop) fun _ k => k
  have hCauchyDiff : DifferentiableOn ℂ (fun z => (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, r),
      (ζ - 0)⁻¹ * (G (z, ζ) * p (z + ζ • v) / b (z + ζ • v))) (ball x η) := fun z hz =>
    ((differentiableAt_cauchy_quotient (hOpenPreimage.inter hOpenPre) ((hGDiff.mono Set.inter_subset_left).mul (dp.mono Set.inter_subset_right))
      (hDiffOn.mono Set.inter_subset_right) hEtaPos2 fun ζ k => ⟨⟨hz, (hη z hz).1 ζ
        (sphere_subset_closedBall k)⟩, (hη z hz).2 ζ k⟩).const_mul _).differentiableWithinAt
  refine ⟨_, _, _, isOpen_ball, mem_ball_self hrAux, hBallSub, dq, hCauchyDiff, fun z hz => ?_,
    fun V sV hVMem a a' ha ha' e => exists_quotient_of_locally_dvd hVMem (fun w hw => ?_) fun w hw => ?_⟩
  · have o := isOpen_ball.mem_nhds hz
    exact eq_of_frequently_eq2 (((hp.mono hBallSub).mul dq).continuousOn.continuousAt o)
      ((hCauchyDiff.mul (hb.mono hBallSub)).continuousOn.continuousAt o)
      (((hRho z hz).and_eventually o).mono fun y k => by
        simpa only [zero_smul, add_zero, Pi.mul_apply, G] using (key y k.2 k.1).1)
  · obtain ⟨y, hRel25, y2⟩ := (h₀.and_eventually (ball_mem_nhds x hrAux)).exists
    refine frequently_frequently_nhds.1 (((hRho w (sV hw)).and_eventually
      (isOpen_ball.mem_nhds (sV hw))).mono fun z k => ?_)
    have o := isOpen_ball.mem_nhds k.2
    exact ((frequently_ne_zero_on_ball (hb.mono hBallSub) y2 hRel25 z k.2).and_eventually
      (((hLineDeriv.continuousOn.continuousAt o).eventually_ne k.1).and o)).mono fun u t t' =>
        t.1 (by simpa using ((key u t.2.2 t.2.1).2.1 0 t').2)
  · simpa using local_division_of_fiberwise_division ((hOpenPreimage.inter (hVMem.preimage hContinuous)).inter (isOpen_lt continuous_snd.norm
        (continuous_const (y := r)))) (F := fun q => a (q.1 + q.2 • v))
      (ha.comp (by fun_prop) fun _ k => k.1.2) (hGDiff.mono fun _ k => k.1.1) (w := w)
      ⟨⟨sV hw, by simpa⟩, by simpa⟩
      ((Filter.Eventually.frequently (mem_of_superset (nhdsNE_le_cofinite 0
        (finite_setOfPred_isRoot (hMonicRoots (c · w)).1.ne_zero).compl_mem_cofinite) fun _ k => k)).filter_mono
          nhdsWithin_le_nhds)
      fun s s0 => mem_of_superset (hVMem.mem_nhds hw) fun y hy => (hRho y (sV hy)).mono fun z hz k =>
        (key z (k 0 (mem_ball_self s0)).1.1 hz).2.2 s (le_of_forall_lt_imp_le_of_dense fun t htLt => by
          rcases le_total t 0 with c | c
          · exact c.trans hEtaPos2.le
          · simpa [abs_of_nonneg c] using
              le_of_lt (show ‖(t : ℂ)‖ < r from (k t (by simpa [abs_of_nonneg c])).2))
          _ (fun ζ => a' (z + ζ • v)) (ha.comp (by fun_prop) fun ζ m => (k ζ m).1.2)
          (ha'.comp (by fun_prop) fun ζ m => (k ζ m).1.2) fun ζ m => e _ (k ζ m).1.2

end ThetaArithmetic.T
