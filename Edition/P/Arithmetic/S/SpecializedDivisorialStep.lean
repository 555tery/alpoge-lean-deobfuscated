/- Reading edition
Derives budget inequalities from the shifted growth hypothesis and shows some defining
polynomial stays nonzero under specialization, then proves the specialized divisorial
step.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.G.GlobalHeightSummation

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
open ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps Real

namespace SpecializedDivisorialStep

variable {a : ℕ} {G G' : ℕ → ℕ}

theorem iterate_bounds_of_forward_step (hS : ForwardStep a G G') {g j s : ℕ} (hs : G'^[(j + 1) * G' g] g ≤ s) :
    G^[2 * (j + 1) * G g] g ≤ s ∧ G (G g) ≤ s ∧ 2 * (j + 1) * g ≤ s ∧ 1 ≤ G g := by
  have hG := hS.1
  have h1 : G g ≤ G' g := by simpa using hS.le (i := 1) (by norm_num) (le_refl g)
  have h2 : g ≤ G g := by have := hG.val_add_le g; omega
  have hpos : 1 ≤ G g := by have := hG.val_add_le g; omega
  have h3 : 2 * (j + 1) * G g ≤ 99 * ((j + 1) * G' g) :=
    calc 2 * (j + 1) * G g = 2 * ((j + 1) * G g) := by ring
      _ ≤ 99 * ((j + 1) * G' g) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h1)
  have hComp2 : G^[2 * (j + 1) * G g] g ≤ s := (hS.iterate_growth_le_tower h3 g).trans hs
  refine ⟨hComp2, ?_, ?_, hpos⟩
  · have h4 : G^[2] g ≤ G^[2 * (j + 1) * G g] g :=
      hG.iterate_mono_in_count (Nat.le_mul_of_pos_right _ hpos |>.trans' (by omega)) le_rfl
    exact h4.trans hComp2
  · exact (Nat.mul_le_mul_left (2 * (j + 1)) h2).trans
      ((Nat.le_add_left _ _).trans ((hG.add_le_iterate _ g).trans hComp2))

theorem exists_aeval_ne_zero_of_contains_bounded (hG : ShiftChainCondition a G) {g s : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsBoundedCoordinateBasis a P T) (hP : PairBounded2 g P T) (hs : G (G g) ≤ s) {F : Type} [Field F] {z : RationalPoint2 P.K F}
    (hz : ContainsAlgebraicElementsOfSize s (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ s := le_trans (by have := hG.val_add_le g; have := hG.val_add_le (G g); omega) hs
  have hx : ∀ b, P.x b ∈ z.A := fun b =>
    hz _ (Complete2.AtlasInequalityTransfer.alg_of_size_mono2 hg (hP.2.2.1 b))
  have hq : QuotOfSize2 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    nlinarith
  have ha : AlgOfSize2 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot g (Fin (P.M + 1)) P.x _ hcard hP.2.2.1 hq
  have h0 : z.val (aeval P.x (P.g j)) ≠ 0 := left_ne_zero_of_mul_eq_one (hG.val_inv_of_alg_of_size_ne_zero hT.1.1 hs hz ha hj)
  rwa [(LiftedPairHeightBounds.aeval_mem_and_val_eq5 z P.x hx (P.g j)).2] at h0

end SpecializedDivisorialStep

open SpecializedDivisorialStep in
theorem specialized_divisorial_step : SpecializedDivisorialStep := by
  intro hPL hC a G G' hS hPIn hNormLe7 g j s N E P T m k r f hT hPartitionAux hD hf hfNeZero2 hs F _ _ z hz
  have hG := hS.1
  obtain ⟨hComp2, hGenericAux2, hjs, hGOne⟩ := iterate_bounds_of_forward_step hS hs
  have hGProperty : G g ≤ s := le_trans (by have := hG.val_add_le (G g); omega) hGenericAux2
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ + 1 = 2 * (j + 1) * G g :=
    ⟨_, Nat.sub_add_cancel (Nat.mul_pos (by omega) hGOne : 0 < 2 * (j + 1) * G g)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : IndexSet F → ℝ := fun w => log (⨆ i, w.norm (z.val (f i)))
  set a2 : IndexSet F → ℝ := fun w => log (⨆ b, w.norm (z.val (P.x b)))
  set c : IndexSet F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : IndexSet F → ℝ := fun w => chartPlaceLogWeight P (z.val ∘ P.x) w
  set B : IndexSet F → ℝ := fun w => log (w.bound N)
  have hloc : ∀ w : IndexSet F, ∃ u, IsFrame2 s P T u ∧ a1 w - k * a2 w ≤
      m * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + mt w) + (m + 1) * B w +
        c w / ((j₁ : ℝ) + 1) :=
    fun w => hNormLe7 g j₁ s N E P T m k r f hT hPartitionAux hD hf hfNeZero2 (by rw [hj₁]; exact hComp2) F z w hz
  obtain ⟨-, hLowerBound8⟩ := hPIn g P T m k r f hT hPartitionAux hD
  obtain ⟨hcf, hcs⟩ := hLowerBound8 F z (Complete2.AtlasInequalityTransfer.containsBoundedElements_anti hGProperty hz.generic2)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have hA7 : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := GlobalHeightSum.finsum_log_sup_norm_eq_logHeight hPL (z.val ∘ f)
  have haAux6 : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) :=
    GlobalHeightSum.finsum_log_sup_norm_eq_logHeight hPL (z.val ∘ P.x)
  have hSupportFinite5 : mt.support.Finite :=
    GlobalHeightSum.finite_support_local_term hC P _ (exists_aeval_ne_zero_of_contains_bounded hG hT hPartitionAux.1 hGenericAux2 hz.generic2)
  have hFinsumEq : ∑ᶠ w, mt w = finrank ℚ F * P.truncCount2 (z.val ∘ P.x) := GlobalHeightSum.finsum_local_term_eq_degree_mul hC P _
  have hBf : B.support.Finite := GlobalHeightSum.finite_support_log_bound hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine Complete2.AtlasInequalityTransfer.log_height_nonneg_of_coord_one hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (one_mem _)]
    exact map_one z.φ
  have hLogNormBound : 0 ≤ log ((N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have hFinite5 : S.Finite := (((hA7.1.union haAux6.1).union hcf).union hSupportFinite5).union hBf
  have hZero : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ hFinite5.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← GlobalHeightSum.finsum_eq_sum_of_support_subset2 hFinite5 fun w hw => (hZero w hw).1]
    exact hA7.2
  have e2 : ∑ w ∈ hFinite5.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← GlobalHeightSum.finsum_eq_sum_of_support_subset2 hFinite5 fun w hw => (hZero w hw).2.1]
    exact haAux6.2
  have e3 : ∑ w ∈ hFinite5.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← GlobalHeightSum.finsum_eq_sum_of_support_subset2 hFinite5 fun w hw => (hZero w hw).2.2.1]
    exact hcs'
  have hEstimate12 : ∑ w ∈ hFinite5.toFinset, mt w = finrank ℚ F * P.truncCount2 (z.val ∘ P.x) := by
    rw [← GlobalHeightSum.finsum_eq_sum_of_support_subset2 hFinite5 fun w hw => (hZero w hw).2.2.2.1]
    exact hFinsumEq
  have hRelBound : ∑ w ∈ hFinite5.toFinset, B w = 2 * finrank ℚ F * log ((N : ℕ) : ℝ) := by
    rw [← GlobalHeightSum.finsum_eq_sum_of_support_subset2 hFinite5 fun w hw => (hZero w hw).2.2.2.2]
    exact hN N
  set jetNorm := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set hScaledBound := P.truncCount2 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hIndexJ : (j₁ : ℝ) + 1 = 2 * ((j : ℝ) + 1) * G g := by exact_mod_cast hj₁
  have hGPos : (0 : ℝ) < G g := by exact_mod_cast hGOne
  have hUpperEstimate : (∑ w ∈ hFinite5.toFinset, c w) / ((j₁ : ℝ) + 1) ≤ (d + X) / (2 * ((j : ℝ) + 1)) := by
    rw [hIndexJ, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ w ∈ hFinite5.toFinset, c w) * (2 * ((j : ℝ) + 1)) ≤ G g * (d + X) * (2 * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right e3 (by positivity)
      _ = (d + X) * (2 * ((j : ℝ) + 1) * G g) := by ring
  have hh : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_eq_div_iff (by positivity) hj0.ne']
    ring
  have hXAux4 : 1 / (2 * ((j : ℝ) + 1)) * X + 1 / (2 * ((j : ℝ) + 1)) * X = 1 / ((j : ℝ) + 1) * X := by
    rw [← add_mul, hh]
  have he1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hed : 1 / (2 * ((j : ℝ) + 1)) * d ≤ d := mul_le_of_le_one_left hd.le he1
  have hDivAdd2 : (d + X) / (2 * ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) * d + 1 / (2 * ((j : ℝ) + 1)) * X := by
    ring
  have hDLe3 : 0 ≤ d * log ((N : ℕ) : ℝ) := mul_nonneg hd.le hLogNormBound
  have heX : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_nonneg (by positivity) hX
  have hdStep : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | hmPos
  ·
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ hFinite5.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ hFinite5.toFinset, (B w + c w / ((j₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        simp only [hm0, zero_mul, zero_add, one_mul] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, hRelBound] at hsum
    have key : jetNorm ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hd]
    calc jetNorm ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := key
      _ = (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + (2 * log ((N : ℕ) : ℝ) + 1) * d := by rw [hdStep]; ring
      _ = _ := by rw [hm0]; ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hmPos
    have hM : (0 : ℝ) < m := by linarith
    set ℓ : IndexSet F → ℝ := fun w => (a1 w - k * a2 w - c w / ((j₁ : ℝ) + 1)) / m - mt w with hLinear9
    have hEllNonneg : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hZero w hw
      simp only [hLinear9, h1, h2, h3, h4]
      ring
    have hEll5 : ℓ.support.Finite := hFinite5.subset fun w hw => by
      by_contra hn
      exact hw (hEllNonneg w hn)
    have hbound : ∀ w : IndexSet F, ∃ u, IsFrame2 s P T u ∧
        ℓ w ≤ log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + log (w.bound (N * N)) := by
      intro w
      obtain ⟨u, hu, hw⟩ := hloc w
      refine ⟨u, hu, ?_⟩
      obtain ⟨hB1, hBLe, -⟩ := hb w N N
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have hBLe2 : log (w.bound (N * N)) = 2 * B w := by
        rw [hBLe, Real.log_mul (by linarith) (by linarith)]
        ring
      have hMulLe37 : B w * 1 ≤ B w * m := mul_le_mul_of_nonneg_left hM1 hB0
      rw [hBLe2]
      simp only [hLinear9]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hz.frames (N * N) ℓ hEll5 hbound
    rw [GlobalHeightSum.finsum_eq_sum_of_support_subset2 hFinite5 hEllNonneg] at hl
    have hsplit : ∑ w ∈ hFinite5.toFinset, ℓ w =
        (jetNorm - k * X - (∑ w ∈ hFinite5.toFinset, c w) / ((j₁ : ℝ) + 1)) / m - d * hScaledBound := by
      rw [← e1, ← e2, ← hEstimate12]
      simp only [hLinear9, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hNN : log (((N * N : ℕ+) : ℕ) : ℝ) = 2 * log ((N : ℕ) : ℝ) := by
      have hNBound : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul hNBound hNBound]
      ring
    rw [hsplit, hNN] at hl
    have hFirstProduct : jetNorm - k * X - (∑ w ∈ hFinite5.toFinset, c w) / ((j₁ : ℝ) + 1) ≤
        (d * hScaledBound + 1 / ((s : ℝ) + 1) * X + E + 2 * d * (2 * log ((N : ℕ) : ℝ))) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((s : ℝ) + 1) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (j + 1) * g : ℕ) : ℝ) ≤ s := by exact_mod_cast hjs
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := hPartitionAux.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))]
    have hBetaAux : (m : ℝ) / ((s : ℝ) + 1) * X ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have hIff : 1 / ((s : ℝ) + 1) * X * m = (m : ℝ) / ((s : ℝ) + 1) * X := by ring
    have hmN : 0 ≤ (m : ℝ) * (d * log ((N : ℕ) : ℝ)) := mul_nonneg hM.le hDLe3
    have key : jetNorm ≤ m * hScaledBound * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E +
        (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by
      linarith
    have hDiff2 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc jetNorm ≤ m * hScaledBound * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E + (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := key
      _ = m * hScaledBound * d + (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + m * E / d * d +
          (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by rw [hdStep, hDiff2]
      _ = _ := by ring

end ArithmeticCore.EffectiveTranscendence
