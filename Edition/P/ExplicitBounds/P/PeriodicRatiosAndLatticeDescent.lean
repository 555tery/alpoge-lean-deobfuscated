/- Reading edition
Uses compact representatives and finite vanishing tests to establish polynomial dependence
of periodic coordinates and a holomorphic ratio, then develops rational descent for
lattice maps.
-/

import P.ExplicitBounds.L.LatticeThetaFormsAndAdditionLaws
import P.ExplicitBounds.A.AnalyticConeFamiliesAndVanishing
import P.ExplicitBounds.A.AlgebraicClosureOfRationalsGaloisFacts
import P.ExplicitBounds.T.ThetaCoordinateSeparationAndImmersion
import P.ExplicitBounds.T.ThetaProductReflectionIdentities

section

open ArithBounds.IsDecidableDiophantine ArithBounds.HolomorphicDivision
namespace ArithBounds.ThetaUniformization

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def homogenizedMonomial (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem homogenized_monomial_smul (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : homogenizedMonomial d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * homogenizedMonomial d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [homogenizedMonomial, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem differentiableOn_finset_prod2 {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem differentiableOn_homogenized_monomial {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => homogenizedMonomial d β (τ z) (y z) (b z)) V :=
  ((differentiableOn_finset_prod2 _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure PeriodicMeromorphicData (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  exists_finite_valuation_conditions : IsOpen A
  exists_compact : IsCompact D
  hRegular45 : DifferentiableOn ℂ τ A
  hyBound2 : Differentiable ℂ y
  cast_val_of_dvd : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  hPeriodic18 : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def monomialSum (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * homogenizedMonomial d β (τ z) (y z) 1

theorem PeriodicMeromorphicData.exists_compact_control (h : PeriodicMeromorphicData A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖monomialSum τ y d c z‖ ≤ C ^ d * ‖monomialSum τ y d c w‖ := by
  choose V b p halfSupportIntegral hTransformEq hBase75 p1 hNormSub3 first_index_card_le_two_pow_T using h.loc
  choose K N K1 hNPos4 K2 ProductExpansionNormBounds using fun x => exists_compact_norm_control_ne_zero (halfSupportIntegral x) (hTransformEq x) (hBase75 x)
    (hNormSub3 x x (hTransformEq x))
  obtain ⟨T, -, hT⟩ := h.exists_compact.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (hNPos4 x)) ((halfSupportIntegral x).mem_nhds (hTransformEq x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (first_index_card_le_two_pow_T x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, routing_lower_bound⟩ := h.cast_val_of_dvd z
  obtain ⟨γ, hGammaAux5, invGamma⟩ := h.hPeriodic18 l l1
  obtain ⟨x, x1, hMemT14⟩ := Set.mem_iUnion₂.1 (hT routing_lower_bound)
  obtain ⟨K', N', hEval65, n1, hApplied8, hLower8⟩ :=
    exists_compact_norm_control_ne_zero ((isOpen_interior.inter (halfSupportIntegral x)).inter h.exists_finite_valuation_conditions)
    ⟨hMemT14, (invGamma _).1.1 (by simpa using hz)⟩ ((hBase75 x).mono fun _ h => h.1.2) (hNormSub3 x _ hMemT14.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((hBase75 x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := hEval65.exists_bound_of_continuousOn (((hBase75 x).continuousOn.mono
    fun w hw => (hApplied8 w hw).1.1.2).inv₀ fun w hw => (hApplied8 w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (hGammaAux5.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have hRegular45 := h.hRegular45
  have dp := p1 x
  have hyBound2 := h.hyBound2
  have hDistBound5 := hBase75 x
  obtain ⟨w, hWidthBound, two_mul_dist_le_of_geodesics⟩ := hLower8 (monomialSum τ y d c) (DifferentiableOn.mono (by
    unfold monomialSum
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', hMul7, hScaleLe4⟩ := ProductExpansionNormBounds x (fun z => ∑ β, c β * homogenizedMonomial d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (hApplied8 w hWidthBound).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * homogenizedMonomial d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * monomialSum τ y d c w := fun w a a' => by
    rw [(first_index_card_le_two_pow_T x w a a').2, monomialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := homogenized_monomial_smul d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : monomialSum τ y d c z' = γ (z' - l) ^ d * monomialSum τ y d c (z' - l) := by
    rw [monomialSum, monomialSum, Finset.mul_sum, ← sub_add_cancel z' l, (invGamma _).2.1,
      (invGamma _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := homogenized_monomial_smul d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 hMul7, ?_⟩
  rw [e w (hApplied8 w hWidthBound).1.1.2 (hApplied8 w hWidthBound).2, e w' (K2 x w' hMul7).1 (K2 x w' hMul7).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (hApplied8 w hWidthBound).2) _), ← inv_pow,
    ← norm_inv] at hScaleLe4
  have a1 := hM w' hMul7
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w hWidthBound
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have hMulLeftLe := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (two_mul_dist_le_of_geodesics.trans (hScaleLe4.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem PeriodicMeromorphicData.exists_finite_vanishing_test (h : PeriodicMeromorphicData A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => monomialSum τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, monomialSum τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, hEval65, hApplied8, hLower8⟩ := h.exists_compact_control
  obtain ⟨δ, δ0, hδ⟩ := hEval65.exists_cthickening_subset_open h.exists_finite_valuation_conditions hApplied8
  obtain ⟨S, a1, a2, a3⟩ := hEval65.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖monomialSum τ y d c z‖ ≤ 2 ^ (L * d) * ‖monomialSum τ y d c w‖ := by
    choose! N hNPos4 C hC using hLower8
    obtain ⟨T, t1, t2⟩ := (hEval65.cthickening (r := δ)).elim_nhds_subcover N fun x hx => hNPos4 x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, hMemT14⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z hMemT14).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans hApplied8, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := hLower8 u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have logDetDefect : DifferentiableOn ℂ (monomialSum τ y d c) A := by
    have hRegular45 := h.hRegular45
    have hyBound2 := h.hyBound2
    unfold monomialSum
    fun_prop
  replace hL := hL d c
  clear hC
  generalize monomialSum τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, hOneLeZ2, topGram⟩ := hEval65.exists_isMaxOn ⟨k, hk⟩ (logDetDefect.continuousOn.mono hApplied8).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 hOneLeZ2)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have hStepAux5 : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (logDetDefect.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [hStepAux5, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (topGram hk) (by positivity)))
    (by
      simp only [hStepAux5, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [hStepAux5, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := topGram hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem PeriodicMeromorphicData.exists_polynomial_relation (h : PeriodicMeromorphicData A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.exists_finite_vanishing_test
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => exists_taylor_vanishing_conditions (fun β x =>
    homogenizedMonomial k β (τ x) (y x) 1) (a := a)
    (fun β => analyticOnNhd_of_scalar_diff h.exists_finite_valuation_conditions (by
      have hRegular45 := h.hRegular45
      have hyBound2 := h.hyBound2
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have chartData4 : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu hyPos => ?_⟩
  · simpa [coeff_sum, coeff_monomial, chartData4.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k hyPos) ?_
  rw [mul_zero, ← this, monomialSum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, homogenizedMonomial, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ hyPos (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end ArithBounds.ThetaUniformization

end

section

open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}

theorem mem_lattice_iff_eq_int_pair {x : RealCoordinatePair (Fin g)} :
    x ∈ standardLattice g ↔ ∃ l, x = integerToRealPair l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [integerToRealPair]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [integerToRealPair]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [integerToRealPair]⟩

def ratPairToRealHom (g : ℕ) : RationalCoordinatePair (Fin g) →+ RealCoordinatePair (Fin g) :=
  AddMonoidHom.mk' rationalToRealPair fun a b => by ext <;> simp [rationalToRealPair]

theorem nsmul_rat_pair_mem_lattice_iff {n : ℕ} {a : RationalCoordinatePair (Fin g)} :
    n • rationalToRealPair a ∈ standardLattice g ↔ n • a ∈ integerLattice2 _ := by
  rw [mem_lattice_iff_real_int_pair, ← mem_lattice_iff_eq_int_pair]
  exact iff_of_eq (congrArg _ (map_nsmul (ratPairToRealHom g) n a).symm)

theorem rat_pair_mem_lattice_iff {a : RationalCoordinatePair (Fin g)} :
    rationalToRealPair a ∈ standardLattice g ↔ a ∈ integerLattice2 _ := by
      simpa using nsmul_rat_pair_mem_lattice_iff (n := 1)

theorem exists_rat_pair_of_nsmul_mem {n : ℕ} (hn : n ≠ 0) {x : RealCoordinatePair (Fin g)}
    (h : n • x ∈ standardLattice g) : ∃ a, rationalToRealPair a = x := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_eq_int_pair.1 h
  exact exists_rational_pair_of_torsion ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_rational_lattice_restriction {U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair
    (Fin g)} (h : ∀ l ∈ standardLattice g, U l ∈ standardLattice g) :
    ∃ U' : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g),
      (∀ a, rationalToRealPair (U' a) = U (rationalToRealPair a)) ∧ ∀ l ∈ integerLattice2 _,
      U' l ∈ integerLattice2 _ := by
  choose f hf using fun a : RationalCoordinatePair (Fin g) => show ∃ b, ratPairToRealHom g b = U (ratPairToRealHom g a) by
    obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_lattice a
    exact exists_rat_pair_of_nsmul_mem m0 (map_nsmul U m _ ▸ h _
      (nsmul_rat_pair_mem_lattice_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => rational_to_real_injective2 (show ratPairToRealHom g _ = ratPairToRealHom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => rat_pair_mem_lattice_iff.1 ?_⟩
  exact (congrArg (· ∈ standardLattice g) (hf l)).mpr (h _ (rat_pair_mem_lattice_iff.2 hl))

theorem theta_eq_of_torsion_congruence2 (h : IsPeriodMatrix Ω) {n : ℕ} (hn : n ≠ 0)
    {U : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ integerLattice2 _ → U a - a ∈ integerLattice2 _)
      {a : RationalCoordinatePair (Fin g)} (ha : n • a ∈ integerLattice2 _) :
    theta7 Ω (rationalToRealPair (U a)) = theta7 Ω (rationalToRealPair a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := lattice_pairing_and_dot_integral2 ha hμ
  have := (theta_satisfies_addition_law h one_ne_zero).hPeriodic18 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + rationalSymplecticPairing a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [rationalSymplecticPairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, exp_pi_i_eq_of_add_two_int (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), exp_pi_i_zero, one_mul]

end ArithBounds.ThetaUniformization

end

section

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : RealCoordinatePair (Fin g)} {n : ℕ}

theorem mem_lattice_iff_int_pair_eq : a ∈ standardLattice g ↔ ∃ l, integerToRealPair l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' integerToRealPair fun _ _ =>
    lattice_cast_add _ _).range.closure_eq a :)

noncomputable def standardPairBasis (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem standard_pair_basis_mem_lattice (i) : standardPairBasis g i ∈ standardLattice g := by
  rcases i with i | i
  · exact mem_lattice_iff_int_pair_eq.2 ⟨(Pi.single i 1, 0), by
      rw [lattice_cast_single_left]; ext j <;> simp [standardPairBasis]⟩
  · exact mem_lattice_iff_int_pair_eq.2 ⟨(0, Pi.single i 1), by
      rw [lattice_cast_single_right]; ext j <;> simp [standardPairBasis]⟩

theorem lattice_le_of_basis_mem {G : AddSubgroup (RealCoordinatePair (Fin g))} (h : ∀ i,
    standardPairBasis g i ∈ G) : standardLattice g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_int_pair_eq.1 ha
  rw [← (standardPairBasis g).sum_repr (integerToRealPair l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [standardPairBasis, integerToRealPair, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [standardPairBasis, integerToRealPair, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem conjugate_point_iff_action_eq (hσ : ∀ z ∈ M, σ (e z) = e z) :
    IsConjugatePoint j σ a a' ↔ Points2.mapPoints B _ (complex_aut_comp_fixes_subfield_embedding hσ) (j a) = j a' :=
  ⟨fun k => Points2.ext k, fun k => congrArg Points2.toSchemeHom k⟩

noncomputable def scaledSymplecticForm (g : ℕ) : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * symplecticPairing3 a b) (fun _ _ _ => by
    rw [symplectic_add_left, mul_add])
    (fun _ _ _ => by rw [symplectic_smul_left, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [symplectic_add_right, mul_add])
    fun _ _ _ => by rw [symplectic_smul_right, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g))}

theorem bilinForm_ext_scaled_basis {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • standardPairBasis g i) (m • standardPairBasis g i') = A' (m • standardPairBasis g i)
      (m • standardPairBasis g i')) : A = A' :=
  LinearMap.ext_basis (standardPairBasis g) (standardPairBasis g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end ArithBounds.ThetaUniformization

end

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}

theorem exists_int_pair_eq_of_mem_lattice {a : RealCoordinatePair (Fin g)} (h : a ∈ standardLattice g) :
    ∃ l, integerToRealPair l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, lattice_cast_zero⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, lattice_cast_add l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [integerToRealPair]⟩

theorem isFullLattice_map_equiv (A : RealCoordinatePair (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    IsFullLattice ((standardLattice g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := exists_int_pair_eq_of_mem_lattice ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (integerToRealPair l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (integerToRealPair l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, hfNeZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := linear_eq_zero_of_lattice_zero (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact hfNeZero (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem theta_four_lattice_translation (h : IsPeriodMatrix Ω) {l : RealCoordinatePair (Fin g)}
    (hl : l ∈ standardLattice g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, holomorphicThetaCoordinates 4 Ω (z + periodMap Ω l) = c z • holomorphicThetaCoordinates 4 Ω z := by
  obtain ⟨l, rfl⟩ := exists_int_pair_eq_of_mem_lattice hl
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  refine ⟨fun z =>
    (expPiI (((4 : ℕ) : ℂ) ^ 2 * (complexifyVector (P.symm z + integerToRealPair l).1 ⬝ᵥ P
      (P.symm z + integerToRealPair l))))⁻¹ *
    (expPiI (((4 : ℕ) : ℂ) ^ 2 * symplecticPairing3 (P.symm z) (integerToRealPair l)) *
      expPiI (((4 : ℕ) : ℂ) ^ 2 * (complexifyVector (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := differentiable_exp_pi_i.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => exp_pi_i_ne_zero _) ?_ <;>
      simp only [symplecticPairing3, complexifyVector, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.theta_coords_add_lattice_of_even (m := 4) (by decide) a l
    rw [h.theta_coords_eq_phase_smul,
      h.theta_coords_eq_phase_smul, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (exp_pi_i_ne_zero _)]

theorem addition_law_two_ringAut {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : HasAdditionLaw 2 x) (σ : RingAut ℂ) :
    HasAdditionLaw 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end ArithBounds.ThetaUniformization

end

end
