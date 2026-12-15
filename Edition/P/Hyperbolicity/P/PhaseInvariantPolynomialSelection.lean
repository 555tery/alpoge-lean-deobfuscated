/- Reading edition
Constructs Hermitian polynomial selections in the coordinates of yyᴴ for open,
phase-invariant constraints with nonempty convex Hermitian fibers on compact sets of unit
vectors.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WeightedOuterProductsAndPrincipalMinors

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.PhaseInvariantPolynomialSelection

open ArithmeticCore.Hyperbolic2

variable {N R : ℕ}

private def outerProductEntries (y : ComplexVec N) : Fin N × Fin N → ℂ := fun p => y p.1 * star (y p.2)

private lemma continuous_outer_coordinates : Continuous (outerProductEntries (N := N)) := by
  unfold outerProductEntries
  fun_prop

private lemma exists_phase_of_outer_eq {y y' : ComplexVec N} (hy : normSq2 y = 1) (hy' : normSq2 y' = 1)
    (h : outerProductEntries y = outerProductEntries y') : ∃ a : ℂ, ‖a‖ = 1 ∧ y' = a • y := by
  set a : ℂ := ∑ l, y' l * star (y l) with ha
  have hsq : ∀ v : ComplexVec N, (∑ l, v l * star (v l)) = ((normSq2 v : ℝ) : ℂ) := by
    intro v
    simp only [normSq2, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Complex.mul_conj' _
  have hySmul2 : y' = a • y := by
    funext p
    have hp : ∀ l, y' l * star (y l) * y p = y' l * (y' p * star (y' l)) := by
      intro l
      have := congrFun h (p, l)
      simp only [outerProductEntries] at this
      rw [← this]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.sum_mul, hp]
    have := hsq y'
    rw [hy', Complex.ofReal_one] at this
    calc y' p = y' p * ∑ l, y' l * star (y' l) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨a, ?_, hySmul2⟩
  have hn : normSq2 y' = ‖a‖ ^ 2 * normSq2 y := by
    rw [hySmul2]
    simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hy, hy', mul_one] at hn
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖a‖ + 1)]

private lemma eval_swap_conj_eq_conj_eval (y : ComplexVec N) (Q : MvPolynomial (Fin N × Fin N) ℂ) :
    MvPolynomial.eval (outerProductEntries y) (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q)) =
      star (MvPolynomial.eval (outerProductEntries y) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
    simp [outerProductEntries, mul_comm]

private lemma exists_polynomial_approx_hermitian {K : Set (Fin N × Fin N → ℂ)} (hK : IsCompact K)
    (hKs : ∀ M ∈ K, ∀ p, star (M p) = M p.swap) (g : (Fin N × Fin N → ℂ) → ℂ) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ K, ‖MvPolynomial.eval M P - g M‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coords : Fin N × Fin N → C(K, ℂ) := fun p => ⟨fun M => M.1 p, (continuous_apply p).comp continuous_subtype_val⟩
  have heval : ∀ (Q : MvPolynomial (Fin N × Fin N) ℂ) (M : K),
      MvPolynomial.aeval coords Q M = MvPolynomial.eval M.1 Q := by
    intro Q M
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, coords]
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { (MvPolynomial.aeval coords).range with
      star_mem' := by
        rintro f ⟨Q, rfl⟩
        refine ⟨MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q), ?_⟩
        ext M
        change MvPolynomial.aeval coords _ M = star (MvPolynomial.aeval coords Q M)
        rw [heval, heval]
        obtain ⟨M, hM⟩ := M
        have hZero4 : ∀ Q' : MvPolynomial (Fin N × Fin N) ℂ,
            MvPolynomial.eval M (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q')) =
              star (MvPolynomial.eval M Q') := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp_all
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
            rw [hKs M hM i, mul_comm]
        exact hZero4 Q }
  have hsep : A.SeparatesPoints := by
    intro M M' hNonzero
    have : M.1 ≠ M'.1 := fun h => hNonzero (Subtype.ext h)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp this
    refine ⟨coords p, ⟨coords p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩
  have hDense2 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let profileSeq : C(K, ℂ) := ⟨K.domRestrict g, hg.domRestrict⟩
  have hmem : profileSeq ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hDense2]
    trivial
  obtain ⟨b, hScaleEq, hb⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨Q, rfl⟩ := hScaleEq
  refine ⟨Q, fun M hM => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := profileSeq) (g := MvPolynomial.aeval coords Q) ⟨M, hM⟩
  rw [heval, dist_comm, dist_eq_norm] at h1
  exact lt_of_le_of_lt h1 hb

private lemma exists_continuous_outer_selection {S : Set (ComplexVec N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, normSq2 y = 1) (G : ComplexVec N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c)
    (hNonzero : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (hUnitScale : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ F : (Fin N × Fin N → ℂ) → Matrix (Fin R) (Fin R) ℂ, Continuous F ∧
      ∀ y ∈ S, (F (outerProductEntries y)).IsHermitian ∧ G y (F (outerProductEntries y)) := by
  classical
  choose! c0 hIndexMem3 hLocalMem3 using hNonzero
  let V : ComplexVec N → Set (ComplexVec N) := fun y => {z | ∀ᶠ z' in 𝓝 z, z' ∈ S → G z' (c0 y)}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_setOfPred_eventually_nhds
  let O : S → Set (Fin N × Fin N → ℂ) := fun y => (outerProductEntries '' (S \ V y))ᶜ
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    ((hS.diff (hVo y)).image continuous_outer_coordinates).isClosed.isOpen_compl
  have hGood : ∀ (y : S), ∀ z ∈ S, outerProductEntries z ∈ O y → G z (c0 y) := by
    intro y z hz hEvalMem3
    have hzV : z ∈ V y := by
      by_contra hn
      exact hEvalMem3 ⟨z, ⟨hz, hn⟩, rfl⟩
    exact hzV.self_of_nhds hz
  have hcover : outerProductEntries '' S ⊆ ⋃ y : S, O y := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwV⟩, hwz⟩
    obtain ⟨a, ha, rfl⟩ := exists_phase_of_outer_eq (hS1 z hz) (hS1 w hw) hwz.symm
    exact hwV (hloc _ hw _ (hUnitScale z hz _ (hLocalMem3 z hz) a ha hw))
  obtain ⟨t, ht⟩ := (hS.image continuous_outer_coordinates).elim_finite_subcover O hOo hcover
  let ι : Fin t.card → S := fun k => (t.equivFin.symm k : S)
  have hImageCover : outerProductEntries '' S ⊆ ⋃ k, O (ι k) := by
    intro M hM
    obtain ⟨y, hDenom2, hY5⟩ := mem_iUnion₂.mp (ht hM)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, hDenom2⟩, by simpa [ι] using hY5⟩
  obtain ⟨f, hfSupport, hSumAux14, hf01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hOo (ι k)) (hS.image continuous_outer_coordinates) hImageCover
  refine ⟨fun M => ∑ k, f k M • c0 (ι k), ?_, fun y hy => ?_⟩
  · exact continuous_finsetSum _ fun k _ => (f k).continuous.smul continuous_const
  · have hsum : ∑ k, f k (outerProductEntries y) = 1 := by
      have := hSumAux14 ⟨y, hy, rfl⟩
      simpa using this
    set T := Finset.univ.filter fun k => f k (outerProductEntries y) ≠ 0
    have h1 : ∑ k ∈ T, f k (outerProductEntries y) • c0 (ι k) = ∑ k, f k (outerProductEntries y) • c0 (ι k) :=
      Finset.sum_filter_of_ne fun k _ hk h0 => hk (by rw [h0, zero_smul])
    have h2 : ∑ k ∈ T, f k (outerProductEntries y) = 1 := by
      rw [Finset.sum_filter_ne_zero, hsum]
    have hmem := (hconv y hy).sum_mem (t := T) (fun k _ => (hf01 k _).1) h2 (fun k hk => by
      have hk' : f k (outerProductEntries y) ≠ 0 := (Finset.mem_filter.mp hk).2
      have : outerProductEntries y ∈ O (ι k) := hfSupport k (subset_tsupport _ hk')
      exact ⟨hIndexMem3 _ (ι k).2, hGood (ι k) y hy this⟩)
    rw [h1] at hmem
    exact hmem

private lemma exists_uniform_entrywise_radius_of_compact {S : Set (ComplexVec N)} (hS : IsCompact S) (G : ComplexVec N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (F : ComplexVec N → Matrix (Fin R) (Fin R) ℂ) (hF : Continuous F) (hFG : ∀ y ∈ S, G y (F y)) :
    ∃ ε > 0, ∀ y ∈ S, ∀ c : Matrix (Fin R) (Fin R) ℂ, (∀ i j, ‖c i j - F y i j‖ < ε) → G y c := by
  let W : Set (ComplexVec N × (Fin R → Fin R → ℂ)) :=
    {q | ∀ᶠ q' in 𝓝 q, q'.1 ∈ S → G q'.1 (Matrix.of q'.2)}
  have hOpenW : IsOpen W := isOpen_setOfPred_eventually_nhds
  let T : Set (ComplexVec N × (Fin R → Fin R → ℂ)) := (fun y => (y, Matrix.of.symm (F y))) '' S
  have hT : IsCompact T := hS.image (continuous_id.prodMk hF)
  have hApproximation : T ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hopen y hy (F y) (hFG y hy)
  obtain ⟨ε, hε, hBallMem2⟩ := hT.exists_thickening_subset_open hOpenW hApproximation
  refine ⟨ε, hε, fun y hy c hc => ?_⟩
  have hmem : ((y, Matrix.of.symm c) : ComplexVec N × (Fin R → Fin R → ℂ)) ∈ thickening ε T := by
    refine mem_thickening_iff.mpr ⟨(y, Matrix.of.symm (F y)), ⟨y, hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hc i j
  exact (hBallMem2 hmem).self_of_nhds hy

theorem exists_hermitian_polynomial_selection {N R : ℕ} {S : Set (ComplexVec N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, normSq2 y = 1) (G : ComplexVec N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (hNonzero : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (hUnitScale : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ, ∀ y ∈ S,
      (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).IsHermitian ∧
      G y (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)) := by
  classical
  have hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c := fun y hy c h =>
    ((continuous_id.prodMk continuous_const).tendsto y).eventually (hopen y hy c h)
  obtain ⟨F, hFc, hF⟩ := exists_continuous_outer_selection hS hS1 G hconv hloc hNonzero hUnitScale
  obtain ⟨ε, hε, hEpsSpec2⟩ := exists_uniform_entrywise_radius_of_compact hS G hopen (fun y => F (outerProductEntries y)) (hFc.comp continuous_outer_coordinates)
    fun y hy => (hF y hy).2
  have hKs : ∀ M ∈ outerProductEntries '' S, ∀ p, star (M p) = M p.swap := by
    rintro _ ⟨y, -, rfl⟩ p
    simp [outerProductEntries, mul_comm]
  have hDominates3 : ∀ i j, ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ outerProductEntries '' S,
      ‖MvPolynomial.eval M P - F M i j‖ < ε := fun i j =>
    exists_polynomial_approx_hermitian (hS.image continuous_outer_coordinates) hKs (fun M => F M i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hFc)).continuousOn hε
  choose P hP using hDominates3
  refine ⟨fun i j => (1 / 2 : ℂ) • (P i j + MvPolynomial.rename Prod.swap
    (MvPolynomial.map (starRingEnd ℂ) (P j i))), fun y hy => ?_⟩
  have hE : ∀ i j, MvPolynomial.eval (fun p => y p.1 * star (y p.2)) ((1 / 2 : ℂ) • (P i j +
      MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) (P j i)))) =
      (1 / 2 : ℂ) * (MvPolynomial.eval (outerProductEntries y) (P i j) + star (MvPolynomial.eval (outerProductEntries y) (P j i))) := by
    intro i j
    change MvPolynomial.eval (outerProductEntries y) _ = _
    simp only [MvPolynomial.smul_eval, map_add, eval_swap_conj_eq_conj_eval]
  have hCard := (hF y hy).1
  refine ⟨?_, hEpsSpec2 y hy _ fun i j => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hE, star_mul', star_add, star_star]
    simp only [one_div, star_inv₀, RCLike.star_def, map_ofNat]
    ring
  · simp only [Matrix.of_apply, hE]
    have h1 := hP i j (outerProductEntries y) ⟨y, hy, rfl⟩
    have h2 := hP j i (outerProductEntries y) ⟨y, hy, rfl⟩
    have hFEq3 : F (outerProductEntries y) i j = (1 / 2 : ℂ) * (F (outerProductEntries y) i j + star (F (outerProductEntries y) j i)) := by
      rw [hCard.apply i j]
      ring
    rw [hFEq3]
    have : (1 / 2 : ℂ) * (MvPolynomial.eval (outerProductEntries y) (P i j) + star (MvPolynomial.eval (outerProductEntries y) (P j i))) -
        (1 / 2 : ℂ) * (F (outerProductEntries y) i j + star (F (outerProductEntries y) j i)) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval (outerProductEntries y) (P i j) - F (outerProductEntries y) i j) +
          star (MvPolynomial.eval (outerProductEntries y) (P j i) - F (outerProductEntries y) j i)) := by
      rw [star_sub]
      ring
    rw [this, norm_mul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(MvPolynomial.eval (outerProductEntries y) (P i j) - F (outerProductEntries y) i j) +
          star (MvPolynomial.eval (outerProductEntries y) (P j i) - F (outerProductEntries y) j i)‖
        ≤ (1 / 2) * (‖MvPolynomial.eval (outerProductEntries y) (P i j) - F (outerProductEntries y) i j‖ +
          ‖MvPolynomial.eval (outerProductEntries y) (P j i) - F (outerProductEntries y) j i‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ < (1 / 2) * (ε + ε) := by gcongr
      _ = ε := by ring

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.PhaseInvariantPolynomialSelection
