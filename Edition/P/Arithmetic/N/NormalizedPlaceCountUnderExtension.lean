/- Reading edition
Combines descent of valuation conditions with bounds on sums of logarithmic prime norms to
show that the normalized place count cannot increase under field extension.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace normalized_count_le_under_embedding

def ShallowRatioAt {K : Type} [Field K] [NumberField K] (s : Fin 4 → K) (v : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  ∃ i j, (∀ k, v.valuation K (s k) ≤ v.valuation K (s j)) ∧ v.valuation K (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation K (s i / s j)

theorem finite_valuation_ne_one7 {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun v hWitness => ?_
  rcases lt_or_gt_of_ne (show v.valuation K x ≠ 1 from hWitness) with h | h
  · right
    show 1 < v.valuation K x⁻¹
    rw [(v.valuation K).one_lt_val_iff (inv_ne_zero hx), inv_inv]
    exact h
  · left
    exact h

theorem finite_small_valuation_gap_places {K : Type} [Field K] [NumberField K] (s : Fin 4 → K) (hs : ∀ k, s k ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | ShallowRatioAt s v}.Finite := by
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    finite_valuation_ne_one7 (s i / s j) (div_ne_zero (hs i) (hs j))).subset fun v hWitness => ?_
  obtain ⟨i, j, -, h, -⟩ := hWitness
  exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h.ne⟩⟩

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

instance liesOverUnder (w : HeightOneSpectrum (𝓞 M)) :
    w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal :=
  ⟨rfl⟩

theorem valuation_gap_descends (s : Fin 4 → F) (w : HeightOneSpectrum (𝓞 M))
    (h : ShallowRatioAt (fun k => algebraMap F M (s k)) w) : ShallowRatioAt s (w.under (𝓞 F)) := by
  obtain ⟨i, j, h1, h2, h3⟩ := h
  set v := w.under (𝓞 F)
  have he : (v.asIdeal.ramificationIdx' w.asIdeal) ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hWitness : ∀ x : F, w.valuation M (algebraMap F M x) =
      v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := fun x =>
    (HeightOneSpectrum.valuation_liesOver M v w x).symm
  rw [← map_div₀, hWitness] at h2 h3
  have h2' : v.valuation F (s i / s j) < 1 :=
    (pow_lt_pow_iff_left₀ zero_le zero_le he).1 (by rwa [one_pow])
  refine ⟨i, j, fun k => ?_, h2', ?_⟩
  · have := h1 k
    rw [hWitness, hWitness] at this
    exact (pow_le_pow_iff_left₀ zero_le zero_le he).1 this
  · exact h3.trans_le (pow_le_of_le_one zero_le h2'.le he)

theorem sum_log_absNorm_over_le_finrank_mul (v : HeightOneSpectrum (𝓞 F)) (A : Finset (HeightOneSpectrum (𝓞 M))) :
    ∑ w ∈ A with w.under (𝓞 F) = v, Real.log (Ideal.absNorm w.asIdeal) ≤
      finrank F M * Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hlog : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _
  have hPointwise : ∀ w ∈ A.filter (fun w => w.under (𝓞 F) = v),
      Real.log (Ideal.absNorm w.asIdeal) =
        (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
    intro w hw
    have hwv : w.under (𝓞 F) = v := (Finset.mem_filter.1 hw).2
    subst hwv
    rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal, Nat.cast_pow,
      Real.log_pow]
  rw [Finset.sum_congr rfl hPointwise, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hlog
  have key := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 M)
  have hrank : finrank (𝓞 F) (𝓞 M) = finrank F M :=
    (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M).symm
  rw [← hrank, ← key, Nat.cast_sum]
  let g : HeightOneSpectrum (𝓞 M) → Ideal (𝓞 M) := fun w => w.asIdeal
  calc ∑ w ∈ A.filter (fun w => w.under (𝓞 F) = v), (w.asIdeal.inertiaDeg (𝓞 F) : ℝ)
      = ∑ P ∈ (A.filter (fun w => w.under (𝓞 F) = v)).image g, (P.inertiaDeg (𝓞 F) : ℝ) := by
        rw [Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    _ ≤ ∑ P ∈ Finset.univ.map (Function.Embedding.subtype (· ∈ v.asIdeal.primesOver (𝓞 M))),
          (P.inertiaDeg (𝓞 F) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hP
          have hwv : w.under (𝓞 F) = v := (Finset.mem_filter.1 hw).2
          subst hwv
          exact Finset.mem_map.2 ⟨⟨w.asIdeal, w.isPrime, inferInstance⟩, Finset.mem_univ _, rfl⟩
        · intros
          positivity
    _ = ∑ q : v.asIdeal.primesOver (𝓞 M), (q.1.inertiaDeg (𝓞 F) : ℝ) := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ q : v.asIdeal.primesOver (𝓞 M),
          ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have := q.2.1
        have he := Ideal.ramificationIdx_pos q.1 (𝓞 F)
        push_cast
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast he)

theorem count_shallowRatio_le_finrank_mul (s : Fin 4 → F) (hs : ∀ k, s k ≠ 0) :
    primeLogNormSum (ShallowRatioAt fun k => algebraMap F M (s k)) ≤ finrank F M * primeLogNormSum (ShallowRatioAt s) := by
  classical
  have hF := finite_small_valuation_gap_places s hs
  have hM := finite_small_valuation_gap_places (fun k => algebraMap F M (s k)) fun k => by
    simpa using hs k
  change ∑ᶠ (w) (_ : w ∈ {w | ShallowRatioAt (fun k => algebraMap F M (s k)) w}), _ ≤
    _ * ∑ᶠ (v) (_ : v ∈ {v | ShallowRatioAt s v}), _
  rw [finsum_mem_eq_finite_toFinset_sum _ hM, finsum_mem_eq_finite_toFinset_sum _ hF,
    Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 F))
      (t := hF.toFinset) fun w hw => by
        simpa using valuation_gap_descends s w (by simpa using hw)]
  exact Finset.sum_le_sum fun v _ => sum_log_absNorm_over_le_finrank_mul v _

end normalized_count_le_under_embedding

open normalized_count_le_under_embedding in
theorem normalized_count_le_under_embedding : NormalizedCountUnderEmbedding := by
  intro F M _ _ _ _ i s hs
  let : Algebra F M := i.toAlgebra
  have h := count_shallowRatio_le_finrank_mul (M := M) s hs
  change primeLogNormSum (ShallowRatioAt fun k => algebraMap F M (s k)) / finrank ℚ M ≤ primeLogNormSum (ShallowRatioAt s) / finrank ℚ F
  have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hStep12 : (0 : ℝ) < finrank F M := Nat.cast_pos.2 Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ F M, Nat.cast_mul, div_le_div_iff₀ (mul_pos hF hStep12) hF]
  nlinarith [mul_le_mul_of_nonneg_right h hF.le]

end ArithmeticCore.DiophantineExamples.Field
