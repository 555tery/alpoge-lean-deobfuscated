/- Reading edition
Controls the algebraic size of substituted indeterminates and converts a positive product
bound into an additive logarithmic estimate for use with lifted growth bounds.
-/

module
public import P.Consequences.L.LocalBoundsForFrameExpansionsPart2
public import P.Consequences.G.GlobalSpecializedFrameHeightEstimate
public import P.Consequences.A.AlgebraicSizeOfFrameLogDerivatives
public import P.Consequences.G.GrowthBoundsAndLocalHeightProducts
public import P.Consequences.C.ComparisonOfPlaceLogJacobianSums
public import P.Consequences.U.UniformCoefficientAndPlaceEstimates
public import P.Consequences.S.SpecialisationOfPolynomialEvaluations
public import P.Consequences.L.LocalHeightAndBoundaryEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial IsDedekindDomain ArithmeticCore.V ArithmeticCore.V.Vojta LocalDerivativeReduction DeriveLogDerivativeHeightBound

namespace DeriveLogDerivativeHeightBound

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GenericFrame o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem algOfSize_indeterminateValues (hL : Size2.BoxEstimates G) (hG : Good G) (hΦ : Φ.DataAndLawsOfSize g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) {u₀ : K} (hUPos : AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) u₀)
    (t : Fin (r + 2)) : AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (augmentedChartCoords ξ b β u₀ t) := by
  refine Fin.cases ?_ (fun l => ?_) t
  · simpa [augmentedChartCoords] using hUPos
  · simpa [augmentedChartCoords] using (algOfSize_ratio_and_label hL hG hΦ hb β l).2

private theorem log_le_add_log_of_le_mul {x y C : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ C * y) (hC : 0 < C) :
    Real.log x ≤ Real.log C + Real.log y := by
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with hy' | hy'
    · exact hy'
    · rw [← hy', mul_zero] at h; linarith
  rw [← Real.log_mul hC.ne' hy'.ne']
  exact Real.log_le_log hx h

end DeriveLogDerivativeHeightBound

set_option maxHeartbeats 1000000 in
theorem lift_bound_for_indeterminate_values : DeriveLogDerivativeHeightBound := by
  intro G G' hIndexJ hT g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ F _ _ z hz a b
  classical
  have hG : Good G := hIndexJ.1
  have hL : Size2.BoxEstimates G := hT.1
  obtain ⟨s, hs⟩ := hΦ.2.2.2.1
  have hLamBound := selector_pairing_eq_delta s Φ.e hs
  have hn : Φ.n ≤ g := by
    have h1 := Φ.independent.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    have := hΦ.2.1
    omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have hSizeControl2 : ∀ {i : ℕ} {x : K}, i ≤ 99 → AlgOfSize2 (G^[i] g) (combinedParameters c U ξ T) x →
      x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) := fun hi hx => hz _ (alg_of_size_mono2 hx (iterate_le_of_iteratedLift hIndexJ hi g))
  have hg2 : g ≤ G^[2] g := iterate_mono2 hG (i := 0) (by norm_num) le_rfl
  have hXiBase : ξ o = 1 := Φ.inChart.2.1
  have hLambdaEmpty : ω.Λ o = ∅ := Φ.inChart.1
  have hzEq : z.val (ξ o) = 1 := by rw [hXiBase, LocalDerivativeReduction.val_one2]
  have hMemA : ∀ j, algebraMap k K (c j) ∈ z.A := fun j => (hSizeControl2 (i := 0) (by norm_num) (alg_of_size_algebra_map_parameter hΦ j)).1
  have hXiMem : ∀ l, ξ l ∈ z.A := fun l => (hSizeControl2 (i := 0) (by norm_num) (algOfSize_coord hΦ l)).1
  have hrAux3 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A := fun b l hb =>
    (hSizeControl2 (i := 2) (by norm_num) (algOfSize_ratio_and_label hL hG hΦ hb (fun _ => false) l).1).1
  have hExists5 : ∀ u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K,
      (∀ b β, ξ b ≠ 0 → AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (u₀ b β)) →
      ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 → frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A := by
    intro u₀ hUPos b β τ hb
    have h := alg_of_size_log_jacobian6 hL hG hΦ hg2 _ fun m => algOfSize_indeterminateValues hL hG hΦ hb β (hUPos b β hb) (τ m)
    rw [← Function.iterate_add_apply] at h
    exact (hSizeControl2 (by norm_num) h).1
  obtain ⟨hFinite6, hBCard⟩ := finite_and_card_admissible_path_pair (G := G) hG hΦ
  haveI : Fintype (AdmissiblePathPair g Φ c U T) := Fintype.ofFinite _
  have hProduct : ∀ β : AdmissiblePathPair g Φ c U T, Φ.D β.1.2 β.1.1 / β.1.1 ∈ z.A := fun β =>
    (hSizeControl2 (i := 3) (by norm_num) (alg_of_size_inv_and_log_deriv hL hG hΦ le_rfl β.2.1 β.1.2).2).1
  have hUAux : ∀ β : AdmissiblePathPair g Φ c U T, z.val β.1.1 ≠ 0 := fun β =>
    (hSizeControl2 (i := 0) (by norm_num) β.2.1).2 fun h => β.2.2 (by rw [h, map_zero])
  set src : Fin (r + 1) → (Fin (r + 1) → Bool) → Option (AdmissiblePathPair g Φ c U T) → K :=
    fun b β p => p.elim (shiftedChartRatio ξ b β o) fun p => p.1.1 with hsrc
  have hSrcSize : ∀ b β p, ξ b ≠ 0 → AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (src b β p) := by
    intro b β p hb
    rcases p with _ | p
    · exact (algOfSize_ratio_and_label hL hG hΦ hb β o).2
    · exact alg_of_size_mono2 p.2.1 hg2
  set concatCoords : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (AdmissiblePathPair g Φ c U T) →
      Fin Φ.n → K := fun f m => augmentedChartCoords ξ f.1 f.2.1 (src f.1 f.2.1 f.2.2.2) (f.2.2.1 m) with hTupleDef
  have hTupleSize : ∀ f, ξ f.1 ≠ 0 → ∀ m, AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (concatCoords f m) := fun f hb m =>
    algOfSize_indeterminateValues hL hG hΦ hb f.2.1 (hSrcSize _ _ _ hb) _
  let Y := {f : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (AdmissiblePathPair g Φ c U T) //
    ξ f.1 ≠ 0 ∧ frameLogJacobian4 Φ (concatCoords f) ≠ 0}
  have hYCard : Fintype.card Y ≤ G^[20] g := by
    refine (Fintype.card_subtype_le _).trans ?_
    have hP : Fintype.card (AdmissiblePathPair g Φ c U T) ≤ G^[3] g := by rw [← Nat.card_eq_fintype_card]; exact hBCard
    have h := expansion_count_le_twenty_iterates hG hr hn hP
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    calc _ = (r + 1) * 2 ^ (r + 1) * (r + 2) ^ Φ.n * (Fintype.card (AdmissiblePathPair g Φ c U T) + 1) := by ring
      _ ≤ _ := h
  have hyA : ∀ f : Y, ∀ m, z.val (concatCoords f.1 m) ≠ 0 := fun f m =>
    (hSizeControl2 (i := 2) (by norm_num) (hTupleSize f.1 f.2.1 m)).2 fun h0 => f.2.2 (by
      unfold frameLogJacobian4
      exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0])
  have hFApplied := specialized_frame_height_bound hIndexJ hT hΦ (Y := Y) (fun f => concatCoords f.1) hYCard
    (fun f m => alg_of_size_mono2 (hTupleSize f.1 f.2.1 m) (iterate_mono2 hG (by norm_num) le_rfl))
    (fun f => f.2.2) z hz
  set ν : AbsoluteValue F ℝ → ℝ := fun w => localCoefficientProduct w fun j => z.val (algebraMap k K (c j)) with hν
  have hLower3 : ∀ w, 1 ≤ ν w := fun w => one_le_local_coefficient_product w _
  have hExistsAtInfinity : ∀ v : InfinitePlace F, ∃ f : Y,
      Real.log (v ((fun β : Option (AdmissiblePathPair g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) ≤
        Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) + Real.log (v (z.val (frameLogJacobian4 Φ (concatCoords f.1)))) := by
    intro v
    have hK : 0 < (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n :=
      pow_pos (mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (by linarith [hLower3 v.1]) _)) _
    have key : ∀ (q : K) (p : Option (AdmissiblePathPair g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        ExpandsAsSum Φ (representativeOrZero s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ f : Y, v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n * v (z.val (frameLogJacobian4 Φ (concatCoords f.1))) := by
      intro q p J hq hpMem16 hqPos2
      obtain ⟨b', β', τ, hb', hle⟩ := archimedean_val_expansion_le hρ Φ s c g hΦ.2.2.1 z hMemA hXiMem hrAux3 q _ J hq hpMem16
        (hExists5 _ fun b β hb => hSrcSize b β p hb) v
      have hEvalNe49 : frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, LocalDerivativeReduction.val_zero2, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 hqPos2)) hle
      exact ⟨⟨(b', β', τ, p), hb', hEvalNe49⟩, hle⟩
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, hNonzero⟩ := hc
      obtain ⟨f, hf⟩ := key _ (some β) _ (has_polynomial_expansion_log_deriv hρ Φ (representativeOrZero s) hLamBound β.1.1 β.1.2) (hProduct β) hNonzero
      refine ⟨f, ?_⟩
      simp only [hβ, Option.elim]
      exact log_le_add_log_of_le_mul (InfinitePlace.pos_iff.2 hNonzero) (apply_nonneg v _) hf hK
    · have hLogZero : Real.log (v ((fun β : Option (AdmissiblePathPair g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h0]
      obtain ⟨f, hf⟩ := key 1 none Fin.succ (has_polynomial_expansion_one hρ Φ (representativeOrZero s) hLamBound _) (one_mem _)
        (by rw [LocalDerivativeReduction.val_one2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [hLogZero]
      rw [LocalDerivativeReduction.val_one2, map_one] at hf
      have := log_le_add_log_of_le_mul one_pos (apply_nonneg v _) hf hK
      rwa [Real.log_one] at this
  have hNBound : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have hPlaceCases : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := hNBound w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  set encodedChartWitness : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have hFiniteClosure : ∀ w : FinitePlace F, ∃ f : Y,
      Real.log (w ((fun β : Option (AdmissiblePathPair g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) -
          (if ∃ t, w ((fun (β : Option (AdmissiblePathPair g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1
            then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        Real.log (ν w.1 ^ (g * Φ.n)) + (Real.log (w (z.val (frameLogJacobian4 Φ (concatCoords f.1)))) -
          (if ∃ t, w (z.val (concatCoords f.1 t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if encodedChartWitness w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have hK : 0 < ν w.1 ^ (g * Φ.n) := pow_pos (by linarith [hLower3 w.1]) _
    have key : ∀ (q : K) (p : Option (AdmissiblePathPair g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        ExpandsAsSum Φ (representativeOrZero s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ (f : Y) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (concatCoords f.1 m)) ≠ 1 → w (z.val (src b' β' p)) ≠ 1 ∨ encodedChartWitness w) ∧
          (∀ l, w (z.val (shiftedChartRatio ξ b' β' l)) ≠ 1 → encodedChartWitness w) ∧
          Real.log (w (z.val q)) ≤ Real.log (ν w.1 ^ (g * Φ.n)) + Real.log (w (z.val (frameLogJacobian4 Φ (concatCoords f.1)))) := by
      intro q p J hq hpMem16 hqPos2
      obtain ⟨b', β', τ, hb', hle, hunit⟩ := val_expansion_bounds hρ Φ s c g hΦ.2.2.1 z hMemA hXiMem hrAux3 q _ J hq
        hpMem16 (hExists5 _ fun b β hb => hSrcSize b β p hb) w
      have hqPos : 0 < w (z.val q) := FinitePlace.pos_iff.2 hqPos2
      have hEvalNe49 : frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, LocalDerivativeReduction.val_zero2, map_zero, mul_zero] at hle
        linarith
      refine ⟨⟨(b', β', τ, p), hb', hEvalNe49⟩, b', β', fun m hm => ?_, hunit,
        log_le_add_log_of_le_mul hqPos (apply_nonneg w _) hle hK⟩
      rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
      · refine Or.inl ?_
        have hm' : w (z.val (augmentedChartCoords ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [augmentedChartCoords] using hm'
      · refine Or.inr (hunit l ?_)
        have hm' : w (z.val (augmentedChartCoords ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [augmentedChartCoords] using hm'
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, hNonzero⟩ := hc
      obtain ⟨f, b', β', hfMem18, -, hLogBound28⟩ :=
        key _ (some β) _ (has_polynomial_expansion_log_deriv hρ Φ (representativeOrZero s) hLamBound β.1.1 β.1.2) (hProduct β) hNonzero
      refine ⟨f, ?_⟩
      have hp := hPlaceCases w (∃ t, w (z.val (concatCoords f.1 t)) ≠ 1) (∃ t : Unit, w (z.val β.1.1) ≠ 1) (encodedChartWitness w)
        (fun ⟨m, hm⟩ => (hfMem18 m hm).imp (fun h => ⟨(), h⟩) id)
      simp only [hβ, Option.elim]
      linarith
    · have hLogZero : Real.log (w ((fun β : Option (AdmissiblePathPair g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h0]
      obtain ⟨f, b', β', hfMem18, hLogEstimate5, hLogBound28⟩ := key 1 none Fin.succ (has_polynomial_expansion_one hρ Φ (representativeOrZero s) hLamBound _)
        (one_mem _) (by rw [LocalDerivativeReduction.val_one2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [LocalDerivativeReduction.val_one2, map_one, Real.log_one] at hLogBound28
      have hp := hPlaceCases w (∃ t, w (z.val (concatCoords f.1 t)) ≠ 1) False (encodedChartWitness w) (fun ⟨m, hm⟩ => by
        rcases hfMem18 m hm with h | h
        · exact Or.inr (hLogEstimate5 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w ((fun (β : Option (AdmissiblePathPair g Φ c U T)) (_ : Unit) =>
          β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact hNBound w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [hLogZero]
      linarith
  choose a' ha' using hExistsAtInfinity
  choose b' hb' using hFiniteClosure
  have hOptionValueNe : ∀ (β : Option (AdmissiblePathPair g Φ c U T)) (t : Unit),
      (fun (β : Option (AdmissiblePathPair g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) β t ≠ 0 := by
    rintro (_ | β) t
    · simp
    · simpa using hUAux β
  have hFinSupp3 : (Function.support fun w : FinitePlace F => Real.log (ν w.1)).Finite := by
    have hfin : (⋃ j, {w : FinitePlace F | 1 < w (z.val (algebraMap k K (c j)))}).Finite := by
      refine Set.finite_iUnion fun j => ?_
      by_cases hj : z.val (algebraMap k K (c j)) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (algebraMap k K (c j))) := hw
        rw [hj, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    by_contra hnot
    apply hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h1 : ν w.1 = 1 := Finset.prod_eq_one fun j _ => max_eq_left (hnot j)
    simp [h1]
  have hSupportFinite3 : (Function.support fun w : FinitePlace F => Real.log (ν w.1 ^ (g * Φ.n))).Finite :=
    hFinSupp3.subset fun w hw h0 => hw (by
      show Real.log (ν w.1 ^ (g * Φ.n)) = 0
      rw [Real.log_pow, show Real.log (ν w.1) = 0 from h0, mul_zero])
  have hChartFinite : {w | encodedChartWitness w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o hLambdaEmpty
    rw [hzEq, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := place_log_jacobian_sum_le_of_local
    (fun β : Option (AdmissiblePathPair g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))
    (fun (β : Option (AdmissiblePathPair g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b
    (fun f : Y => z.val (frameLogJacobian4 Φ (concatCoords f.1))) (fun f m => z.val (concatCoords f.1 m)) a' b' hOptionValueNe hyA
    (fun v => Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n)) (fun w => Real.log (ν w.1 ^ (g * Φ.n)))
    hSupportFinite3 encodedChartWitness hChartFinite ha' (fun w => by convert hb' w)
  have hPartition4 := hFApplied a' b'
  have hBounded3 := LocalHeightEstimates.sum_log_norm_le_boundary_count ω (fun l => z.val (ξ l)) o hzEq hLambdaEmpty encodedChartWitness fun w h => h
  have hAux11 : 0 ≤ ω.boundaryCount2 (fun l => z.val (ξ l)) := by
    have h := LocalHeightEstimates.sum_log_norm_le_boundary_count ω (fun l => z.val (ξ l)) o hzEq hLambdaEmpty (fun _ => False)
      fun w h => h.elim
    simpa using h
  set C₀ : ℝ := Real.log ((r : ℝ) + 2) + g * Real.log 2 with hC₀
  have hPointwise : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      (v.mult : ℝ) * (Φ.n * C₀) + (Φ.n * g) * ((v.mult : ℝ) * Real.log (ν v.1)) := by
    intro v
    have hSignBound : ν v.1 ≠ 0 := by linarith [hLower3 v.1]
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ hSignBound), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, hC₀]
    ring
  have hKBound11 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      finrank ℚ F * (Φ.n * C₀) + (Φ.n * g) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) := by
    rw [Finset.sum_congr rfl fun v _ => hPointwise v, Finset.sum_add_distrib, sum_infinite_place_mult_mul, ← Finset.mul_sum]
  have hKBound5 : ∑ᶠ w : FinitePlace F, Real.log (ν w.1 ^ (g * Φ.n)) =
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) := by
    simp_rw [Real.log_pow]
    rw [mul_finsum]
    push_cast
    rfl
  set Hc : ℝ := ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) with hHEstimate
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) + ∑ᶠ w : FinitePlace F, Real.log (ν w.1) =
      Hc := sum_log_local_product_eq_sum_heights (F := F) fun j => z.val (algebraMap k K (c j))
  have hHeightNonneg16 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h4 : (4 * (Φ.n * g) : ℝ) ≤ G' g := by
    exact_mod_cast (four_mul_mul_le_iterate_five hG hn).trans (iterate_le_of_iteratedLift hIndexJ (i := 5) (by norm_num) g)
  have hgLe : (1 : ℝ) ≤ G' g := by
    have h : g ≤ G' g := iterate_le_of_iteratedLift hIndexJ (i := 0) (by norm_num) g
    have : 1 ≤ G' g := by omega
    exact_mod_cast this
  have hdeg : (2 * (finrank ℚ F * (Φ.n * (g + 1 + g))) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast (double_degree_bound_le_eight_iterates hG hn (d := finrank ℚ F)).trans
      (iterate_le_of_iteratedLift hIndexJ (i := 8) (by norm_num) _)
  have hCZeroBound : C₀ ≤ g + 1 + g := by
    have h1 : Real.log ((r : ℝ) + 2) ≤ r + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r + 2 by positivity); linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr' : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
    have h3 : (g : ℝ) * Real.log 2 ≤ g := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    rw [hC₀]; linarith
  have hLBound2 := one_le_one_add_log_abs_discr2 F
  have hNeZero2 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ G' (g + finrank ℚ F) / 2 * (1 + Real.log |(discr F : ℝ)|) := by
    have hCNonneg : 0 ≤ C₀ := by
      rw [hC₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ r + 2 by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have e1 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ finrank ℚ F * (Φ.n * (g + 1 + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left hCZeroBound (Nat.cast_nonneg _)
    have e2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith
  have hHeightProductBound : (Φ.n * g : ℝ) * Hc ≤ G' g / 4 * Hc := by
    apply mul_le_mul_of_nonneg_right _ hHeightNonneg16
    linarith
  have hBoundaryCountLe : ω.boundaryCount2 (fun l => z.val (ξ l)) ≤ G' g * ω.boundaryCount2 (fun l => z.val (ξ l)) := by
    nlinarith
  have hG2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  unfold importedLogForms.localHeightAllowance
  rw [hKBound11, hKBound5] at hcmp
  have hIdentity2 : (Φ.n * g : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) = (Φ.n * g) * Hc := by
    rw [← hsum]; ring
  nlinarith


end ArithmeticResults.LogCotangent2
