/- Reading edition
Shows that the cone contains a principal open subset of its algebraic zero set and
recovers every nonzero point satisfying all its polynomial equations.
-/

import P.AdditionalResults.N.NormalizationAndComplexSpecialization
import P.AdditionalResults.A.AnalyticConeAndPolynomialRoots
import P.AdditionalResults.C.ConnectednessOfIrreducibleRootLoci
import P.AdditionalResults.V.VanishingOfHomogeneousPolynomialsOnCones

namespace Transcendence.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem exists_principal_open_in_cone (h : Cone U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ coneImage U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : IsNoetherNormalization I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ coneImage U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, hyProp⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.siegelProof (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [eval_aeval_eq_eval2]
    exact hP u hu c
  have hVanish52 : ∀ z ∈ coneImage U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, hMonic65, IsGoodPlace2, hRootOf, hLift52⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := exists_separable_specialization_bound hMonic65 IsGoodPlace2
  obtain ⟨u₀, hu0Mem⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ hu0Mem)
  obtain ⟨D₂, D2, hD2Spec⟩ := hyProp (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, hu0Mem, 1, (one_smul _ _).symm⟩)
  choose D₃ G hDThreeNe hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have hDNeZero7 : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => hDThreeNe i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have hAnalytic16 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => analyticAt_mvPolynomial_eval (y j) z).prod (analyticAt_mvPolynomial_eval g z)
  have linearCombo4 : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (analyticAt_mvPolynomial_eval D _).comp analyticAt_fst
  have analyticAt_chart : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (analyticAt_specialized_eval (G i) p).div (linearCombo4 _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_regular_roots hMonic65 IsGoodPlace2 (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ coneImage U f} := by
    have height_bound_of_offdiag : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (analyticAt_chart p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(isClosed_coneImage h).preimage height_bound_of_offdiag, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, hzMem14, hMulVec8, hLiftEq28⟩ := hLift52 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext hMulVec8 hLiftEq28
    obtain ⟨u, hu, c, rfl⟩ : z ∈ coneImage U f := inv z hzMem14 p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (hD2Spec _ hzMem14 (by simp))
    have := locally_surjective_on_zero_set h hs hu c0 (hAnalytic16 _) (analyticAt_specialized_eval Q _) (by
      rw [fderiv_specialized_eval_vertical]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (analyticAt_chart _ p1).differentiableAt
      (fun z hz => hRootOf z (hVanish52 z hz)) (by
        filter_upwards [((linearCombo4 D _).comp (hAnalytic16 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (hVanish52 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, hzMem14, hMulVec8⟩ := hp p.2.2
    show Φ p.1 ∈ coneImage U f
    rwa [← hMulVec8, inv z (hVanish52 z hzMem14) (hMulVec8 ▸ p.2.1)]
  refine ⟨D, hDNeZero7, fun z hz e => ?_⟩
  have ne : ∃ z ∈ coneImage U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact hDNeZero7 (d1 D ((hI _).2 fun z hz => (eval_aeval_eq_eval2 y z D).trans (c z hz)))
  obtain ⟨z₀, hzMem14, hMulVec8⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, hMulVec8, hRootOf z₀ (hVanish52 z₀ hzMem14)⟩, by
    show Φ (Ψ z₀) ∈ coneImage U f
    rwa [inv z₀ (hVanish52 z₀ hzMem14) hMulVec8]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, hRootOf z hz⟩

open Filter Topology in
theorem Cone.exists_defining_polynomials (h : Cone U f) {v : ι → ℂ} (hWitness : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ coneImage U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ coneImage U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, vanishes_on_cone_mul_iff_factor h⟩
  clear_value I
  have hEvalI : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have hVanish52 : ∀ z ∈ coneImage U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := exists_normalization_of_prime I
  obtain ⟨D, hDNeZero7, hD⟩ := exists_principal_open_in_cone h hI hU hy
  obtain ⟨baseMap, hη⟩ : ∃ baseMap, baseMap = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q hMonic65 _ hRootOf hLift52 using hy.2.1
  have hFixedCone : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (coneImage U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall baseMap 1}) := by
    choose C hC using fun i => uniform_root_bound_on_closedBall (hMonic65 (X i)) baseMap
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((isClosed_coneImage h).inter (Metric.isClosed_closedBall.preimage hFixedCone)) fun z hz i _ => ?_
    have := hRootOf (X i) z (hVanish52 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ coneImage U f, (fun j => eval z (y j)) = baseMap ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (hFixedCone.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (baseMap, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have height_bound_of_offdiag : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) baseMap :=
          ((analyticAt_specialized_eval (Q g) (baseMap, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((frequently_eval_ne_zero hDNeZero7 baseMap).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 baseMap, η ∈ Metric.ball baseMap (min ε 1) from Metric.ball_mem_nhds baseMap δ0) (height_bound_of_offdiag.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, hRootOf g v hEvalI, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := exists_nearby_root_of_small_eval ((hMonic65 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (hMonic65 g).natDegree_map])
        obtain ⟨z, hzMem14, rfl, rfl⟩ := hLift52 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z hzMem14 a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm baseMap, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ coneImage U f | (fun j => eval z (y j)) = baseMap}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval baseMap)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := hRootOf (X i) z (hVanish52 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((hMonic65 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ coneImage U f)
  choose i hi using ne
  obtain ⟨z, hzMem14, hMulVec8, hLiftEq28⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨hzMem14, hMulVec8⟩⟩)
    (by simp)] at hLiftEq28
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) hLiftEq28.symm

end Transcendence.K
