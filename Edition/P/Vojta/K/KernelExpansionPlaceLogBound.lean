/- Reading edition
Combines finite place discriminant estimates and a nonarchimedean determinant bound to
control the place logarithm sum for kernel series expansions.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.L.LocalDeterminantProductEstimates
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
open NumberField Module Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria.Compatibility ArithmeticCore.V.AbcCriteria.Compatibility.TangentMinorPlaceSumAssembly

namespace KernelSeriesPlaceSumBound

theorem log_factorial_add_log_terms_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n N M : ℕ) (hN : 0 < N) :
    Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N ≤ G' (n + N + M) := by
  have h := hG.1
  set b := n + N + M
  have h0 : ∀ x, x ≤ b → x ≤ G^[0] b := fun x hx => by simpa using hx
  have hn := h0 n (by omega)
  have hN' := h0 N (by omega)
  have hM := h0 M (by omega)
  have h1 := h0 1 (by omega)
  have hfac : n.factorial ≤ G^[3] b := h.up (h.factorial_le_growth hn) (by norm_num)
  have hMN : (M + 1) * N ≤ G^[2] b := h.val_prod_le_add (h.val_add_le hM h1) (h.up hN' (by norm_num))
  have hProductBound30 : n * ((M + 1) * N) ≤ G^[3] b := h.val_prod_le_add (h.up hn (by norm_num)) hMN
  have hnN : n * N ≤ G^[3] b := h.up (h.val_prod_le_add hn hN') (by norm_num)
  have h4 : n.factorial + n * ((M + 1) * N) ≤ G^[4] b := h.val_add_le hfac hProductBound30
  have h5 : n.factorial + n * ((M + 1) * N) + n * N ≤ G^[5] b := h.val_add_le h4 (h.up hnN (by norm_num))
  have hsum : n.factorial + n * ((M + 1) * N) + n * N ≤ G' b := hG.le h5 (by norm_num)
  have l1 : Real.log n.factorial ≤ n.factorial := Real.log_le_self (Nat.cast_nonneg _)
  have routing_lower_bound : Real.log ((M + 1) * N : ℕ) ≤ ((M + 1) * N : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  have routing_index_count_le_two_pow_T : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg _)
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : (n.factorial : ℝ) + n * (((M + 1) * N : ℕ) : ℝ) + n * N ≤ G' b := by exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left routing_lower_bound hnNonneg, mul_le_mul_of_nonneg_left routing_index_count_le_two_pow_T hnNonneg]

open TangentMinorPlaceSumAssembly Classical in
theorem kernel_place_sum_le_discr_add_log_terms (slot_optional_label_card_le : FinitePlaceRamificationDiscriminantBounds) (rankOne : NonarchimedeanDetRankOneUpdateBound) (n N : ℕ) {F B Φ : Type} [Field F] [NumberField F]
    [Fintype B] [Fintype Φ] (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ)
    (m : Φ → Fin n → ℚ) (E : Finset Nat.Primes) (Λ : ℝ) (hN : 0 < N) (hc : c ≠ 0)
    (huSpec9 : ∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) (hf : ∀ φ, f φ ≠ 0)
    (hEBound2 : ∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) (hUpperEstimate : RationalRowValuationBounds E Λ f m)
    (hExp : ∀ β k, LocalCoefficientRepresentationBounds N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F))
    (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    ArithmeticCore.V.placeLogSum j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ +
      (Real.log n.factorial + n * Real.log ((Fintype.card Φ + 1) * N : ℕ) + n * Real.log N)) := by
  set M := Fintype.card Φ
  have hΦ : Fintype.card Φ ≤ M := le_rfl
  obtain ⟨hMapPow, hEvalSingle, hw, hD⟩ := slot_optional_label_card_le F
  obtain ⟨hMem20, hPrincipalSpec⟩ := hUpperEstimate
  simp only [LocalCoefficientRepresentationBounds] at hExp
  have hDetAux4 : ∀ β, (ℓ β).det = c * j β := fun β => ((huSpec9 β).2.2).symm
  have hDetAux : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [hDetAux4]
    exact mul_ne_zero hc (huSpec9 β).1
  have hNBound : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport hNBound)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (huSpec9 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((huSpec9 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold ArithmeticCore.V.placeLogSum
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra hwAux4
    obtain ⟨_, _, hj⟩ := hout w hwAux4
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := infinite_place_det_bound n N M hΦ v (ℓ (a v)) m Λ hMem20 fun k => (hExp (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (hDetAux _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if hMapPow w ∉ E then hEvalSingle w * Real.log (hMapPow w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have hWitness : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [hDetAux4, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (huSpec9 _).1).ne']
      ring
    rw [hWitness]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨hePos, hVal2, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, hRhoAux3, hρ, hm⟩ := hPrincipalSpec (hMapPow w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [hDetAux4, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (huSpec9 _).1).ne']
      ring
    have hwAux : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu hqAux6 hqAux6
    · have key := finite_place_log_det_bound_by_cases rankOne n N hN w (hMapPow w) (hEvalSingle w) hePos hVal2 hnorm hlt E (hEBound2 _) f hf m ρ hRhoAux3 hρ hm
        (ℓ (b w)) (u (b w)) (hDetAux _) (fun k => (hExp (b w) k).2 w) _ hwAux fun _ => rfl
      linarith [key.1 hqAux6]
    · have key := finite_place_log_det_bound_by_cases rankOne n N hN w (hMapPow w) (hEvalSingle w) hePos hVal2 hnorm hlt E (hEBound2 _) f hf m ρ hRhoAux3 hρ hm
        (ℓ (b w)) (u (b w)) (hDetAux _) (fun k => (hExp (b w) k).2 w) _ hwAux fun _ => rfl
      linarith [key.2 hqAux6]
    · have key := finite_place_log_det_bound_by_cases rankOne n N hN w (hMapPow w) (hEvalSingle w) hePos hVal2 hnorm hlt E (hEBound2 _) f hf m ρ hRhoAux3 hρ hm
        (ℓ (b w)) (u (b w)) (hDetAux _) (fun k => (hExp (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 hqAux6]
    · have key := finite_place_log_det_bound_by_cases rankOne n N hN w (hMapPow w) (hEvalSingle w) hePos hVal2 hnorm hlt E (hEBound2 _) f hf m ρ hRhoAux3 hρ hm
        (ℓ (b w)) (u (b w)) (hDetAux _) (fun k => (hExp (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 hqAux6]
  · set S := hfin.toFinset
    have hpc := sum_log_places_eq_zero2 c hc S fun w hw => (hout w hw).1
    have hNotDvd := sum_log_places_eq_zero2 (N : F) hNBound S fun w hw => (hout w hw).2.1
    have hMultSum : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at hNotDvd
    rw [← Finset.sum_mul, hMultSum] at hNotDvd
    have hD' := hD (S.filter fun w => hMapPow w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMultSum]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if hMapPow w ∉ E then hEvalSingle w * Real.log (hMapPow w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if hMapPow w ∉ E then hEvalSingle w * Real.log (hMapPow w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end KernelSeriesPlaceSumBound

open KernelSeriesPlaceSumBound in
theorem place_log_bound_of_kernel_expansions : KernelSeriesPlaceSumReduction := by
  intro slot_optional_label_card_le rankOne G G' hG n N F B Φ _ _ _ _ j u ℓ c f m E Λ hN hc huSpec9 hf hEBound2 hUpperEstimate hExp a b
  refine (kernel_place_sum_le_discr_add_log_terms slot_optional_label_card_le rankOne n N j u ℓ c f m E Λ hN hc huSpec9 hf hEBound2 hUpperEstimate hExp a b).trans ?_
  have hC := log_factorial_add_log_terms_le_lift hG n N (Fintype.card Φ) hN
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  gcongr

end ArithmeticCore.V.Main7.Compatibility
