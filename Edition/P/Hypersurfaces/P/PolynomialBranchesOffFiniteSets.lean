/- Reading edition
Covers the complement of a finite complex set by finitely many convex open sets and proves
that holomorphic solutions of monic polynomial equations there are polynomial.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology

namespace SmoothHypersurfaces2

namespace Approximation14

def coordinateHalfPlane (s : ℂ) (j : Fin 4) : Set ℂ := ![{z | s.re < z.re}, {z | z.re < s.re}, {z | s.im < z.im}, {z | z.im < s.im}] j

theorem coordinate_half_plane_properties (s : ℂ) (j : Fin 4) : IsOpen (coordinateHalfPlane s j) ∧ Convex ℝ (coordinateHalfPlane s j) ∧ s ∉ coordinateHalfPlane s j := by
  fin_cases j
  · exact ⟨isOpen_lt continuous_const Complex.continuous_re, convex_halfSpace_re_gt _, lt_irrefl s.re⟩
  · exact ⟨isOpen_lt Complex.continuous_re continuous_const, convex_halfSpace_re_lt _, lt_irrefl s.re⟩
  · exact ⟨isOpen_lt continuous_const Complex.continuous_im, convex_halfSpace_im_gt _, lt_irrefl s.im⟩
  · exact ⟨isOpen_lt Complex.continuous_im continuous_const, convex_halfSpace_im_lt _, lt_irrefl s.im⟩

theorem mem_half_plane_of_ne (s z : ℂ) (h : z ≠ s) : ∃ j, z ∈ coordinateHalfPlane s j := by
  rcases lt_trichotomy s.re z.re with h1 | h1 | h1
  · exact ⟨0, h1⟩
  · rcases lt_trichotomy s.im z.im with h2 | h2 | h2
    · exact ⟨2, h2⟩
    · exact absurd (Complex.ext h1.symm h2.symm) h
    · exact ⟨3, h2⟩
  · exact ⟨1, h1⟩

theorem exists_finite_open_convex_cover_compl (S : Set ℂ) (hS : S.Finite) :
    ∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ := by
  haveI : Finite S := hS
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (S → Fin 4)
  refine ⟨n, fun a => ⋂ s : S, coordinateHalfPlane s (e.symm a s), fun a => ⟨isOpen_iInter_of_finite fun s => (coordinate_half_plane_properties _ _).1,
    convex_iInter fun s => (coordinate_half_plane_properties _ _).2.1⟩, ?_⟩
  ext z
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
  constructor
  · rintro ⟨a, ha⟩ hz
    exact (coordinate_half_plane_properties z _).2.2 (ha ⟨z, hz⟩)
  · intro hz
    choose φ hφ using fun s : S => mem_half_plane_of_ne s z fun h => hz (h ▸ s.2)
    exact ⟨e φ, fun s => by rw [Equiv.symm_apply_apply]; exact hφ s⟩

theorem norm_root_le_one_add_sum_norm (n : ℕ) (c : ℕ → ℂ) (y : ℂ) (h : ∑ i ∈ Finset.range n, c i * y ^ i + y ^ n = 0) :
    ‖y‖ ≤ 1 + ∑ i ∈ Finset.range n, ‖c i‖ := by
  by_contra l
  rw [not_le] at l
  have s0 : 0 ≤ ∑ i ∈ Finset.range n, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have one_le_y : 1 ≤ ‖y‖ := by linarith
  cases n with
  | zero => simp at h
  | succ m =>
    have e : ‖y‖ ^ (m + 1) = ‖∑ i ∈ Finset.range (m + 1), c i * y ^ i‖ := by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_pow]
    have k : ‖∑ i ∈ Finset.range (m + 1), c i * y ^ i‖ ≤ (∑ i ∈ Finset.range (m + 1), ‖c i‖) * ‖y‖ ^ m := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)
    have p : 0 < ‖y‖ ^ m := pow_pos (by linarith) m
    rw [← e, pow_succ'] at k
    have := le_of_mul_le_mul_right k p
    linarith

theorem exists_norm_eval_le_mul_pow (p : ℂ[X]) : ∃ C : ℝ, ∀ N, p.natDegree ≤ N → ∀ t : ℂ, 1 ≤ ‖t‖ → ‖p.eval t‖ ≤ C * ‖t‖ ^ N := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖, fun N hN t ht => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hN)) (norm_nonneg _)

theorem polynomial_of_entire_growth (n : ℕ) : ∀ (g : ℂ → ℂ) (C R : ℝ), Differentiable ℂ g → 1 ≤ R →
    (∀ t : ℂ, R ≤ ‖t‖ → ‖g t‖ ≤ C * ‖t‖ ^ n) → ∃ p : ℂ[X], ∀ t, g t = p.eval t := by
  induction n with
  | zero =>
    intro g C R hg _ hb
    obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuous.continuousOn
    refine ⟨Polynomial.C (g 0), fun t => ?_⟩
    rw [eval_C]
    refine hg.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨max C C', ?_⟩) t 0
    rintro _ ⟨z, rfl⟩
    rcases le_total R ‖z‖ with h | h
    · have := hb z h
      rw [pow_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    · exact (hC' z (mem_closedBall_zero_iff.2 h)).trans (le_max_right _ _)
  | succ n ih =>
    intro g C R hg hR hb
    have e : ∀ t, t * dslope g 0 t = g t - g 0 := fun t => by
      have := sub_smul_dslope g 0 t
      rwa [sub_zero, smul_eq_mul] at this
    have hd : Differentiable ℂ (dslope g 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hg.differentiableOn)
    obtain ⟨p, hp⟩ := ih (dslope g 0) (C + ‖g 0‖) R hd hR fun t ht => by
      have t1 : 1 ≤ ‖t‖ := hR.trans ht
      have t0 : 0 < ‖t‖ := by linarith
      refine le_of_mul_le_mul_left ?_ t0
      rw [← norm_mul, e]
      have k1_2 := norm_sub_le (g t) (g 0)
      have k2 := hb t ht
      have hLower8 : ‖g 0‖ ≤ ‖g 0‖ * ‖t‖ ^ (n + 1) := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ t1)
      have hFirstTerm : ‖t‖ * ((C + ‖g 0‖) * ‖t‖ ^ n) = C * ‖t‖ ^ (n + 1) + ‖g 0‖ * ‖t‖ ^ (n + 1) := by ring
      linarith
    refine ⟨X * p + Polynomial.C (g 0), fun t => ?_⟩
    rw [eval_add, eval_mul, eval_X, eval_C, ← hp, e, sub_add_cancel]

theorem entire_extension_of_continuous_bound (S : Set ℂ) (hS : S.Finite) (f : ℂ → ℂ) (B : ℂ → ℝ) (hf : DifferentiableOn ℂ f Sᶜ) (hB : Continuous B)
    (hb : ∀ t ∉ S, ‖f t‖ ≤ B t) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t ∉ S, g t = f t := by
  classical
  refine ⟨fun t => if t ∈ S then limUnder (𝓝[≠] t) f else f t, fun c => ?_, fun t ht => by simp [ht]⟩
  by_cases hc : c ∈ S
  · have hV : (S \ {c})ᶜ ∩ Metric.closedBall c 1 ∈ 𝓝 c :=
      inter_mem ((hS.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
        (Metric.closedBall_mem_nhds c one_pos)
    have sub : ((S \ {c})ᶜ ∩ Metric.closedBall c 1) \ {c} ⊆ Sᶜ := fun z hz h => hz.1.1 ⟨h, hz.2⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn hB.continuousOn
    have hd := Complex.differentiableOn_update_limUnder_of_bddAbove hV (hf.mono sub) ⟨C, by
      rintro _ ⟨z, hz, rfl⟩
      exact ((hb z (sub hz)).trans (le_abs_self _)).trans (hC z hz.1.2)⟩
    refine (hd.differentiableAt hV).congr_of_eventuallyEq ?_
    filter_upwards [hV] with z hz
    by_cases h : z = c
    · subst h
      simp [hc]
    · have : z ∉ S := sub ⟨hz, h⟩
      simp [this, h]
  · have hV : Sᶜ ∈ 𝓝 c := hS.isClosed.isOpen_compl.mem_nhds hc
    refine (hf.differentiableAt hV).congr_of_eventuallyEq ?_
    filter_upwards [hV] with z hz
    have : z ∉ S := hz
    simp [this]

end Approximation14

theorem convex_cover_and_polynomial_branches : FinitePunctureCoverAndPolynomialExtension := by
  intro S hS
  refine ⟨Approximation14.exists_finite_open_convex_cover_compl S hS, fun f P hf hm h0 => ?_⟩
  have hb : ∀ t ∉ S, ‖f t‖ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖(P.coeff i).eval t‖ := fun t ht => by
    have h := h0 t ht
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at h
    exact Approximation14.norm_root_le_one_add_sum_norm _ (fun i => (P.coeff i).eval t) _ h
  obtain ⟨g, hg, e⟩ := Approximation14.entire_extension_of_continuous_bound S hS f _ hf
    (continuous_const.add (continuous_finsetSum _ fun i _ => (P.coeff i).continuous.norm)) hb
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  choose C hC using fun i => Approximation14.exists_norm_eval_le_mul_pow (P.coeff i)
  obtain ⟨p, hp⟩ := Approximation14.polynomial_of_entire_growth (∑ i ∈ Finset.range P.natDegree, (P.coeff i).natDegree) g
    (1 + ∑ i ∈ Finset.range P.natDegree, C i) (max 1 (R + 1)) hg (le_max_left _ _) fun t ht => by
      have t1 : 1 ≤ ‖t‖ := (le_max_left _ _).trans ht
      have powActRingHom : t ∉ S := fun h => by
        have := hR t h
        have := (le_max_right _ _).trans ht
        linarith
      rw [e t powActRingHom, add_mul, one_mul, Finset.sum_mul]
      refine (hb t powActRingHom).trans (add_le_add (one_le_pow₀ t1) (Finset.sum_le_sum fun i hi => hC i _ ?_ t t1))
      exact Finset.single_le_sum (f := fun i => (P.coeff i).natDegree) (fun _ _ => Nat.zero_le _) hi
  exact ⟨p, fun t ht => (e t ht).symm.trans (hp t)⟩

end SmoothHypersurfaces2
