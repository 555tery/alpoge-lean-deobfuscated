/- Reading edition
Characterizes the cone of nonzero multiples of level-M theta constants. A point lies in it
exactly when it avoids certain coordinate zeros and satisfies all bounded-degree
homogeneous vanishing relations, which are tested through Fourier jet coefficients.
-/

import P.Periods.T.ThetaJetTransformationAndComposition
import P.AdditionalResults.F.FourierSystemCoordinateHeightBounds
import P.AdditionalResults.S.SingleChartFourierVanishingCriterion
import P.Periods.R.ReducedSiegelThetaBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open ArithmeticCore.AbelianHeights2 MvPolynomial BoundedFourierSystems

def thetaNullLocus (g M : ℕ) : Set (ThetaCharacteristic g M → ℂ) :=
  {p | ∃ τ, sourceSiegel τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • thetaConstant M τ}

noncomputable def formalThetaConstant {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K)
    (b : ThetaCharacteristic g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def ThetaConeCharacterization : Prop :=
  ∀ g M : ℕ, reductionConstant g ≤ M → 4 ∣ M → ∀ p : ThetaCharacteristic g M → ℂ, p ∈ thetaNullLocus g M ↔
  (∃ χ, CoversQuarterClasses χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ,
    G.IsHomogeneous (relationDegreeBound2 (dimensionLevelPowerBound g M)) →
    (∀ q ∈ thetaNullLocus g M, eval q G = 0) → eval p G = 0

def ThetaConeVanishingCriterion : Prop :=
  ∀ g M : ℕ, reductionConstant g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ thetaNullLocus g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ,
    d.degree ≤ dimensionLevelPowerBound g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (formalThetaConstant M (expPiI (2 / M ^ 2))) G) = 0)

def _root_.BoundedFourierSystems.System.ProperOnDominantCoords {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) →
    ξ ∈ K

end Reduction24

end

section

namespace BoundedFourierSystems

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ →
    ι}

private def scaledValue (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem exists_reduced_chart_preimage {p : ι → ℂ} (hp : p ∈ X.cone2) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ scaledValue X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', hsMem20, hXi, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', hsMem20), mul_ne_zero hc hc', hXi, by rw [scaledValue, h, smul_smul]⟩

private theorem analytic_at_scaled_value (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) :
    AnalyticAt ℂ (scaledValue X s) x :=
  analyticAt_fst.smul ((X.analytic_on_nhd s _ hx).comp analyticAt_snd)

private theorem eventually_scaled_value_mem_cone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, scaledValue X s z ∈ X.cone2 := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2,
      z.1, h1, rfl⟩

private theorem exists_analytic_cone_parametrization (hX : X.IsProjectiveImmersion id) (hχ : X.ProperOnDominantCoords χ) :
    ∀ p ∈ X.cone2, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.cone2) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := exists_reduced_chart_preimage hp
  have hd := X.hSiegel4 hξ
  refine ⟨scaledValue X s, (c, ξ), analytic_at_scaled_value s hd, rfl, eventually_scaled_value_mem_cone hc hd, ?_⟩
  rintro ⟨a, w⟩ hWitness
  have hg := (X.analytic_on_nhd s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (scaledValue X s) (c, ξ) = _ from hφ.fderiv] at hWitness
    simpa using hWitness
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem mem_cone_of_closure_of_coords_ne_zero [Finite γ] [Nonempty γ] (hχ : X.ProperOnDominantCoords χ) :
    ∀ p ∈ closure X.cone2, (∀ c, p (χ c) ≠ 0) → p ∈ X.cone2 := by
  intro p hp h0
  obtain ⟨δ, hδ, hDeltaLtP⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp
      fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm hmAux2 using fun s =>
    (hK s).exists_forall_le' ((X.analytic_on_nhd s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, scaledValue X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analytic_at_scaled_value s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 hDeltaLtP,
    lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨hqLower, hTwoLe7⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_chart_preimage hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 hqLower c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (hmAux2 s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt hTwoLe7))

private theorem vanishes_on_cone_of_eventually2 (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.cone2, (∀ᶠ q in 𝓝[X.cone2] p, eval q G = 0) → ∀ q ∈ X.cone2, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_chart_preimage hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.hSiegel4 hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (scaledValue X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analytic_at_scaled_value s hx.2)
  rw [h, smul_smul]
  change eval (scaledValue X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analytic_at_scaled_value s hd).continuousAt, eventually_scaled_value_mem_cone hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.mem_cone_of_homogeneous_relations {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (hX : X.IsProjectiveImmersion id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.ProperOnDominantCoords χ) {p : ι →
      ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (relationDegreeBound2 B) →
      (∀ q ∈ X.cone2, eval q G = 0) → eval p G = 0) : p ∈ X.cone2 := by
  have ne (c : γ) : ∃ q ∈ X.cone2, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : relationDegreeBound2 B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ relationDegreeBound2 B) (isHomogeneous_X_pow _ _) fun q hq => by
      simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := exists_projection_with_hypersurfaces (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := relationDegreeBound2 B) (T := X.cone2) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (exists_analytic_cone_parametrization hX hχ) ne (mem_cone_of_closure_of_coords_ne_zero hχ) vanishes_on_cone_of_eventually2
      (homogeneous_linear_image_relation σ ι S B X)
  exact mem_cone_of_closure_of_coords_ne_zero hχ p
    (mem_closure_of_projected_hypersurfaces hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end BoundedFourierSystems

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open ArithmeticCore.AbelianHeights2 MvPolynomial BoundedFourierSystems

variable {g M : ℕ}

private theorem hasSum_sum_fiberwise {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D →
    Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) :
      HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v hWitness => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v hWitness) f]
  refine hasSum_sum_of_ne_finset_zero fun v hWitness => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem expPi_pow_mod_sq_eq (hM : M ≠ 0) (N : ℤ) :
    expPiI (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = expPiI (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [expPiI, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _),
    ← exp_pi_i_two_mul_int (N / (M : ℤ) ^ 2), expPiI, expPiI,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem abs_coord_le_jet_degree (v : Fin g → ℤ) (i : Fin g) :
    |v i| ≤ (sym2SumSquares v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (sym2SumSquares v).degree := Finsupp.le_degree s(i, i) (sym2SumSquares v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem thetaConstant_hasFourierExpansion (hM : M ≠ 0) (b : ThetaCharacteristic g M) :
    HasFourierExpansion {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)}
    (formalThetaConstant M (expPiI (2 / M ^ 2)) b) fun ξ => thetaConstant M (periodMatrixOfCoords M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun x => expPiI (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * fourierMonomial (sym2SumSquares x) ξ else 0
  have hWitness : ∀ l i, (M : ℂ) * shiftedIndex3 (boundedToRealPair b) l i = v l i := fun l i => by
    simp only [shiftedIndex3, boundedToRealPair, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have hPointwise : ∀ l, characteristicPhase4 b * term (periodMatrixOfCoords M ξ) (boundedToRealPair b) l = F (v l) :=
    fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [expPi_pow_mod_sq_eq hM, term, quadratic_form_eq_exponent_sum (hWitness l), exp_pi_i_add, mul_left_comm, mul_comm,
      characteristicPhase4,
      ← exp_pi_i_add]
    congr 2
    simp only [dotProduct, complexifyVector, boundedToRealPair, v, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (thetaConstant M (periodMatrixOfCoords M ξ) b) := by
    have h := (summable_norm_jet_terms hξ.2 (boundedToRealPair b) none).of_norm.hasSum.mul_left
      (characteristicPhase4 b)
    rw [thetaValue_eq_phase_mul_theta hξ.1, ← jets_none_eq_theta_char hξ.1]
    simpa only [Option.elim_none, one_mul, jets_eq_tsum, Function.comp_def, ← hPointwise] using h
  have h2 : HasSum F (thetaConstant M (periodMatrixOfCoords M ξ) b) :=
    (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have hExp : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ},
    (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      sym2SumSquares x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := hasSum_sum_fiberwise h2 sym2SumSquares (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => hExp (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        Finset.mem_Icc.2 (abs_le.1 (abs_coord_le_jet_degree x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, formalThetaConstant, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, hExp he]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open ArithmeticCore.AbelianHeights2 MvPolynomial BoundedFourierSystems

variable {g M : ℕ}

private theorem finite_criteria_card_le (hM : M ≠ 0) (p : FiniteThetaTransformation g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → BoundedCoordinatePair (Fin g) M → BoundedCoordinatePair (Fin g) M × Polynomial.nthRootsFinset
    (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.phasePow b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| FiniteThetaTransformation.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b =>
      congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (BoundedCoordinatePair (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_phase_mul_characteristicPhase (hM : M ≠ 0) (s : FiniteThetaTransformation g M) (b : BoundedCoordinatePair (Fin g) M) :
    ‖s.phase b * characteristicPhase4 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.phasePow b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (characteristicPhase_pow_eq_one _) (by positivity), one_mul]

private theorem norm_null_eq_norm_theta (hM : M ≠ 0) (s : FiniteThetaTransformation g M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : IsPeriodMatrix Ω)
    (b : BoundedCoordinatePair (Fin g) M) : ‖s.null Ω b‖ = ‖theta7 Ω (boundedToRealPair (s.map b))‖ := by
  rw [FiniteThetaTransformation.null, thetaValue_eq_phase_mul_theta h.1, ← mul_assoc, norm_mul, norm_phase_mul_characteristicPhase hM,
    one_mul]

private theorem half_le_norm_null_of_reduced (hM : M ≠ 0) (hL : reductionConstant g ≤ M) (s : FiniteThetaTransformation g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsSiegelReduced3 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.exists_theta_norm_ge_half hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (norm_null_eq_norm_theta hM _ h.isPeriodMatrix a).symm).trans (norm_le_pi_norm _ a)

private theorem exists_null_smul_eq {s t : FiniteThetaTransformation g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hs : s.AffineCompatible Ω W)
    (ht : t.AffineCompatible Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem exists_thetaConstant_system (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (ThetaCharacteristic g M) S (dimensionLevelPowerBound g M)) (o : S),
      X.domain = {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)} ∧
      X.domain.Nonempty ∧ X.cone2 = thetaNullLocus g M ∧ X.IsProjectiveImmersion id ∧ (∀ χ, CoversQuarterClasses χ →
        X.ProperOnDominantCoords χ) ∧
      (∀ ξ, X.value o ξ = thetaConstant M (periodMatrixOfCoords M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : ThetaCharacteristic g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := finite_criteria_card_le (g := g) hM FiniteThetaTransformation.IsBijectiveOnPeriods
  let := Fintype.ofFinite {s : FiniteThetaTransformation g M // s.IsBijectiveOnPeriods}
  have hRNonneg3 : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (ThetaCharacteristic g M) {s : FiniteThetaTransformation g M // s.IsBijectiveOnPeriods}
    (dimensionLevelPowerBound g M) :=
    { domain := {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)}
      reduced := {ξ | IsSiegelReduced3 (periodMatrixOfCoords M ξ)}
      value := fun s ξ => s.1.null (periodMatrixOfCoords M ξ)
      pos := by unfold dimensionLevelPowerBound; positivity
      hCard19 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      cardBound3 := by
        rw [← Nat.card_eq_fintype_card, dimensionLevelPowerBound]
        omega
      isOpen := is_open_period_domain
      isPreconnected := is_preconnected_period_domain
      hSiegel4 := fun ξ hξ => IsSiegelReduced3.isPeriodMatrix hξ
      stageCompat := fun ξ hξ t ht => siegel_period_shift_of_im_nonneg hξ ht
      boundedFourier := fun s b => by
        refine ((((bounded_theta_coordinate_expansion g M (s.1.map b) none).root_of_unity_mul (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, characteristicPhase_pow_eq_one (s.1.map b)⟩)).root_of_unity_mul (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.phasePow b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by
              nlinarith))
        rw [FiniteThetaTransformation.null, thetaValue_eq_phase_mul_theta hξ.1, jets_none_eq_theta_char hξ.1,
          Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨hsMem20, rfl⟩ := exists_period_coords_of_is_symm hM k₁.1
        exact ⟨hsMem20, k₁, exists_null_smul_eq h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_forwardStep_reduced h₁
        obtain ⟨t, k₃, k₄⟩ := exists_affine_compatible_change hM h₂ h₁ k₂
        obtain ⟨hsMem20, rfl⟩ := exists_period_coords_of_is_symm hM k₁.symm
        exact ⟨⟨t, k₃⟩, hsMem20, k₁, exists_null_smul_eq h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((theta_reduction_domain_explicit g).imLowerBound _ hξ).shift (by
          simpa using hRNonneg3) (B := dimensionLevelPowerBound g M)
          (by rw [dimensionLevelPowerBound]; omega) ht
        have k := ImaginaryPartLowerBound.isPeriodMatrix2 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [norm_null_eq_norm_theta hM _ k, ← secondOrderJets_none_eq_theta k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ dimensionLevelPowerBound g M :=
          Nat.cast_le.2 (by rw [dimensionLevelPowerBound]; omega)
        push_cast at e
        refine (norm_secondOrderJets_le hRNonneg3 im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (half_le_norm_null_of_reduced hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := FiniteThetaTransformation.exists_identity_change (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : IsPeriodMatrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) :=
      ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := exists_period_coords_of_is_symm hM h.1
    exact ⟨ξ, show IsPeriodMatrix (periodMatrixOfCoords M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine eq_zero_of_period_matrix_eq_zero hM (IsSiegelReduced3.eq_zero_of_hasDerivAt_eq_smul hξ hL (period_matrix_is_symm v)
      (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * characteristicPhase4 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_phase_mul_characteristicPhase hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * characteristicPhase4 (s.1.map a))⁻¹
    simp only [X, id, FiniteThetaTransformation.null, thetaValue_eq_phase_mul_theta (period_matrix_is_symm _),
      ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [period_matrix_add_smul] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, is_compact_period_preimage hM (isCompact_reduced_bounded_trace g (C / (δ * (1 / 2)) / ρ)),
      fun ξ hξ => hξ.1.isPeriodMatrix,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (half_le_norm_null_of_reduced hM hL s.1 hξ.1)),
        fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.map_covers χ hχ (scaledLatticePoint 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (half_le_norm_null_of_reduced hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((norm_null_eq_norm_theta hM _ (IsSiegelReduced3.isPeriodMatrix hξ) _).trans_le (IsSiegelReduced3.norm_theta_le_exp_decay hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by
      positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * imaginaryTrace2 (periodMatrixOfCoords M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e =>
      ?_) _).symm⟩
    simpa [e] using norm_phase_mul_characteristicPhase hM s.1 j

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open ArithmeticCore.AbelianHeights2 MvPolynomial BoundedFourierSystems

private theorem level_ne_zero_of_le {g M : ℕ} (h : reductionConstant g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold reductionConstant; positivity) h).ne'

theorem thetaCone_iff_homogeneous_vanishing : ThetaConeCharacterization := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ :=
      exists_nonvanishing_characteristics theta_first_jet_translation_law exists_nonzero_theta_level_two (level_ne_zero_of_le hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [thetaValue_eq_phase_mul_theta hτ.1]
    exact mul_ne_zero (exp_pi_i_ne_zero _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, hConeSpec, proper, -⟩ := exists_thetaConstant_system hL h₄
    rw [← cone] at h ⊢
    exact X.mem_cone_of_homogeneous_relations hConeSpec (proper χ hχ) h₀ h

theorem vanishing_iff_jet_coeffs_zero : ThetaConeVanishingCriterion := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := exists_thetaConstant_system hL h₄
  rw [← cone]
  refine X.vanishes_on_cone_iff_low_coeffs_eq_zero ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact thetaConstant_hasFourierExpansion (level_ne_zero_of_le hL) b

end Reduction24

end
