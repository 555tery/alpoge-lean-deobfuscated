/- Reading edition
Constructs local holomorphic pairs for periodic quotients and derives a positive
semidefinite Hermitian form whose kernel forces the quotient to equal its value at zero.
-/

import P.AdditionalResults.R.ReducedSchemeMorphismGluing
import P.AdditionalResults.G.GluingNormalizedThetaRepresentatives
import P.AdditionalResults.L.LocalMinimalHolomorphicDenominator

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Torsion5 Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
open Hypotheses Torsion5.EndoMap
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : Hypotheses.IsNormalizedExponential (σ := i) t u)
include hu

theorem frequently_point_mem_nonempty_open {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).exists_morphism_of_point_map ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).exists_morphism_of_point_map ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).exists_morphism_of_point_map ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, hMem115, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).exists_morphism_of_point_map default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.holomorphic W 0).1 x (top_le_preimage_iff_default_mem.2 hMem115)
    obtain ⟨y, hRel25, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v hWitness c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, top_le_preimage_iff_default_mem.1 c⟩ (top_le_preimage_iff_default_mem.1 (hε hWitness))
    refine (preimage_basic_open_iff_ev_ne_zero (hε hWitness) s).1 (top_le_preimage_iff_default_mem.2 s2) ((CompactHolomorphicControl.analyticOnNhd_of_differentiableOn Metric.isOpen_ball
      ((hu.holomorphic W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hRel25 ?_ hWitness)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds hRel25] with w a b
    exact by_contra fun e => a fun q hq => s1 ((preimage_basic_open_iff_ev_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := alg_closed_points_very_dense i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (top_le_preimage_iff_default_mem.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem exists_local_section_fraction (k : Fin g) (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ),
    IsOpen V ∧ x ∈ V ∧ DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧
    (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).exists_morphism_of_point_map ⁻¹ᵁ U ∧ p z = b z * Hypotheses.ev (u z).exists_morphism_of_point_map U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, hMem115, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).exists_morphism_of_point_map default) trivial
  obtain ⟨q, hHomogeneous15, hUnitNe2⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, hMem115⟩ ⟨_, top_le_preimage_iff_default_mem.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, hUnitNe2⟩ hHomogeneous15
  have := hW.isLocalization_basicOpen s
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj s (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.holomorphic W 0).1
  refine ⟨_, fun z => Hypotheses.ev (u z).exists_morphism_of_point_map W s ^ (n + 1), fun z => Hypotheses.ev (u z).exists_morphism_of_point_map W p *
    Hypotheses.ev (u z).exists_morphism_of_point_map W s, o, top_le_preimage_iff_default_mem.2 hMem115, (hu.holomorphic W s).2.pow _,
    (hu.holomorphic W _).2.mul (hu.holomorphic W s).2, fun z hz =>
      (frequently_point_mem_nonempty_open hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((preimage_basic_open_iff_ev_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (preimage_basic_open_iff_ev_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), ?_⟩
  have := congrArg (evalHom3 _ h1) hp
  rw [map_mul, map_pow, ← ev_eq_eval_hom, ← ev_eq_eval_hom, ← ev_eq_eval_hom, ev_restrict s1 h1] at this
  erw [ev_restrict (B.X.left.basicOpen_le s) h1, ev_restrict (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this]
  ring

end

def IsMinimalHolomorphicPair (A : Set (Fin g → ℂ)) (τ : (Fin g → ℂ) → ℂ) (W : Set (Fin g → ℂ))
    (q : (Fin g → ℂ) → Fin 2 → ℂ) : Prop :=
  IsOpen W ∧ DifferentiableOn ℂ q W ∧ (∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0) ∧
    (∀ z ∈ W, z ∈ A → q z 1 = τ z * q z 0) ∧ ∀ W₂ ⊆ W, IsOpen W₂ →
      ∀ a : (Fin g → ℂ) → Fin 2 → ℂ, DifferentiableOn ℂ a W₂ →
        (∀ z ∈ W₂, z ∈ A → a z 1 = τ z * a z 0) →
          ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z • q z

theorem eq_on_of_eq_where_ne_zero {W : Set (Fin g → ℂ)} (hW : IsOpen W) {F G b : (Fin g → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F W) (hG : DifferentiableOn ℂ G W) (hb : ∀ z ∈ W, ∃ᶠ y in 𝓝 z, b y ≠ 0)
    (h : ∀ z ∈ W, b z ≠ 0 → F z = G z) : ∀ z ∈ W, F z = G z := fun z hz =>
  tendsto_nhds_unique_of_frequently_eq (hF.continuousOn.continuousAt (hW.mem_nhds hz))
    (hG.continuousOn.continuousAt (hW.mem_nhds hz))
    (((hb z hz).and_eventually (hW.mem_nhds hz)).mono fun y hy => h y hy.2 hy.1)

theorem local_theta_system_of_fractions {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (hp : ∀ l ∈ Λ, ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z)
    (hl : ∀ x, ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ), IsOpen V ∧ x ∈ V ∧
      DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
      ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z * τ z) : IsLocalThetaSystem Λ (IsMinimalHolomorphicPair A τ) := by
  refine ⟨fun x => ?_, fun W q h => ⟨h.1, h.2.1, h.2.2.1⟩, fun W q W' q' h h' =>
    h.2.2.2.2 _ Set.inter_subset_left (h.1.inter h'.1) q' (h'.2.1.mono Set.inter_subset_right)
      fun z hz => h'.2.2.2.1 z hz.2, fun l hl W q ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨V, b, p, v1, v2, b1, p1, b2, first_index_card_le_two_pow_T⟩ := hl x
    obtain ⟨W, q, p', hMem115, two_mul_dist_le_of_geodesics, hMul7, hHomogeneous15, hUnitNe2, hDeltaLe4, fourCoordinateTensor⟩ := exists_local_minimal_denominator v1 v2 p1 b1 (b2 x v2)
    have key : ∀ z ∈ W, b z ≠ 0 → p' z = τ z * q z := fun z hz h =>
      mul_right_cancel₀ h (by rw [← hDeltaLe4 z hz, (first_index_card_le_two_pow_T z (hMul7 hz) h).2]; ring)
    obtain ⟨c₀, -, c2⟩ := fourCoordinateTensor W subset_rfl hMem115 b p (b1.mono hMul7) (p1.mono hMul7) fun _ _ => rfl
    refine ⟨W, fun z => ![q z, p' z], two_mul_dist_le_of_geodesics, hMem115, differentiableOn_pi.2 fun i => by
      fin_cases i; exacts [hHomogeneous15, hUnitNe2], fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · refine ((b2 z (hMul7 hz)).and_eventually (hMem115.mem_nhds hz)).mono fun y hy e => hy.1 ?_
      rw [c2 y hy.2, show q y = 0 from congrFun e 0, mul_zero]
    · exact eq_on_of_eq_where_ne_zero (hMem115.inter hA) (hUnitNe2.mono Set.inter_subset_left) ((hτ.mono Set.inter_subset_right).mul
        (hHomogeneous15.mono Set.inter_subset_left)) (fun z hz => b2 z (hMul7 hz.1)) (fun z hz => key z hz.1) z
        ⟨hz, hz'⟩
    · have a0 := differentiableOn_pi.1 a1
      have s' := s.trans hMul7
      obtain ⟨c, c1, c2⟩ := fourCoordinateTensor W₂ s o (a · 0) (a · 1) (a0 0) (a0 1)
        (eq_on_of_eq_where_ne_zero o ((p1.mono s').mul (a0 0)) ((a0 1).mul (b1.mono s')) (fun z hz => b2 z (s' hz))
          fun z hz h => by
            rw [a2 z hz (first_index_card_le_two_pow_T z (s' hz) h).1, (first_index_card_le_two_pow_T z (s' hz) h).2]
            ring)
      refine ⟨c, c1, fun z hz => funext fun i => ?_⟩
      fin_cases i
      · exact c2 z hz
      · exact eq_on_of_eq_where_ne_zero o (a0 1) (c1.mul (hUnitNe2.mono s)) (fun z hz => b2 z (s' hz)) (fun z hz h => by
          rw [a2 z hz (first_index_card_le_two_pow_T z (s' hz) h).1, Pi.mul_apply, key z (s hz) h, c2 z hz]
          ring) z hz
  · have d : ∀ l : Fin g → ℂ, Differentiable ℂ (· + l) := fun l => by fun_prop
    refine ⟨h1.preimage (d l).continuous, h2.comp (d l).differentiableOn fun _ h => h,
      fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · have := h3 _ hz
      rwa [← map_add_right_nhds, frequently_map] at this
    · exact (h4 (z + l) hz ((hp l hl z).1.2 hz')).trans (by rw [(hp l hl z).2])
    · obtain ⟨c, c1, c2⟩ := h5 ((· + -l) ⁻¹' W₂) (fun z hz => by simpa using s hz)
        (o.preimage (d _).continuous) (fun z => a (z + -l))
        (a1.comp (d _).differentiableOn fun _ h => h) fun z hz hz' => by
          rw [a2 _ hz ((hp _ (neg_mem hl) z).1.2 hz'), (hp _ (neg_mem hl) z).2]
      exact ⟨fun z => c (z + l), c1.comp (d l).differentiableOn fun z hz => by simpa using hz,
        fun z hz => by simpa using c2 (z + l) (by simpa using hz)⟩

theorem exists_hermitian_kernel_const {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (h₀ : 0 ∈ A) (h : IsLocalThetaSystem Λ (IsMinimalHolomorphicPair A τ)) (k : IsFullLattice2 Λ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosSemidef ∧
      (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitianForm H l l').im = n) ∧ ∀ v ∈ A, H *ᵥ v = 0 → τ v = τ 0 := by
  obtain ⟨H, ϑ, h1, h2⟩ := h.doubleLowerThreshold k
  have e : ∀ z ∈ A, ϑ z 1 = τ z * ϑ z 0 := fun z hz => by
    obtain ⟨W, q, w, r⟩ := h.ex z
    obtain ⟨c, -, hc⟩ := h2 W q r z w
    simp only [hc, Pi.smul_apply, smul_eq_mul, r.2.2.2.1 z w hz]
    ring
  have f : ∃ᶠ y in 𝓝 0, ϑ y ≠ 0 := by
    obtain ⟨W, q, w, r⟩ := h.ex 0
    refine ((r.2.2.1 0 w).and_eventually (r.1.mem_nhds w)).mono fun y hy => ?_
    obtain ⟨c, c0, hc⟩ := h2 W q r y hy.2
    rw [hc]
    exact smul_ne_zero c0 hy.1
  obtain ⟨p1, p2, hStep16⟩ := h1.scaled_adjoint_product_nonneg k fun c => by simp [c] at f
  refine ⟨H, p1, p2, fun v hWitness h0 => ?_⟩
  have c : ContinuousAt (· + v) (0 : Fin g → ℂ) := by fun_prop
  have m : A ∈ 𝓝 (0 + v) := hA.mem_nhds (by rwa [zero_add])
  have := tendsto_nhds_unique_of_frequently_eq
    (ContinuousAt.comp (f := (· + v)) (hτ.continuousOn.continuousAt m) c)
    (hτ.continuousOn.continuousAt (hA.mem_nhds h₀))
    (((f.and_eventually (hA.mem_nhds h₀)).and_eventually (c m)).mono fun y ⟨⟨hRel25, y2⟩, hCubeAux⟩ => by
      have a := e _ hCubeAux
      rw [hStep16 v h0, e y y2] at a
      refine (mul_right_cancel₀ (fun z => hRel25 (funext fun i => ?_)) a).symm
      fin_cases i
      · exact z
      · exact (e y y2).trans (by rw [z, mul_zero]; rfl))
  simpa using this

theorem holomorphic_of_normalized_exponential {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : Hypotheses.IsNormalizedExponential (σ := i) t u) (k : IsFullLattice2 u.ker) : ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧
      ∀ l ∈ u.ker, ∀ l' ∈ u.ker, ∃ n : ℤ, (hermitianForm H l l').im = n := by
  classical
  have o := (hu.holomorphic U 0).1
  choose H h1 h2 h3 using fun a : Fin g => exists_hermitian_kernel_const o (hu.holomorphic U (t a)).2 hu.mem
    (local_theta_system_of_fractions (Λ := u.ker) o (hu.holomorphic U (t a)).2 (fun l hl z => by
      have : u (z + l) = u z := by rw [map_add, show u l = 0 from hl, add_zero]
      simp only [Set.mem_ofPred_eq, this, and_self]) (exists_local_section_fraction hu a)) k
  have hOrderAux : (∑ a, H a).PosSemidef := posSemidef_sum _ fun a _ => h1 a
  refine ⟨∑ a, H a, posDef_iff_dotProduct_mulVec.2 ⟨hOrderAux.isHermitian, fun v hWitness =>
    (hOrderAux.dotProduct_mulVec_nonneg v).lt_of_ne' fun c => hWitness ?_⟩, fun l hl l' hl' => ?_⟩
  · rw [sum_mulVec, dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => (h1 a).dotProduct_mulVec_nonneg v] at c
    have d : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have d1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.deriv d (zero_smul _ _).symm
    have m : ∀ᶠ s : ℂ in 𝓝 0, s • v ∈ {z | ⊤ ≤ (u z).exists_morphism_of_point_map ⁻¹ᵁ U} :=
      d.continuousAt (o.mem_nhds (by rw [zero_smul]; exact hu.mem))
    exact d1.unique ((hasDerivAt_const (0 : ℂ) fun a => Hypotheses.ev (u 0).exists_morphism_of_point_map U (t a)).congr_of_eventuallyEq
      (m.mono fun s hs => funext fun a => h3 a _ hs (by
        rw [mulVec_smul, (h1 a).dotProduct_mulVec_zero_iff.1 (c a (Finset.mem_univ a)),
          smul_zero])))
  · choose n hn using fun a => h2 a l hl l' hl'
    refine ⟨∑ a, n a, ?_⟩
    simp only [hermitianForm] at hn ⊢
    rw [sum_mulVec, dotProduct_sum, Complex.im_sum]
    simp [hn]

end ThetaArithmetic.T
