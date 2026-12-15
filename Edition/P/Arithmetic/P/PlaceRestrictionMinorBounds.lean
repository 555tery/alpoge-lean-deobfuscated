/- Reading edition
Relates place values to ideal norms and valuation orders, proves linearity of
log-derivative directions, and combines archimedean and nonarchimedean minor estimates
with base-change sums over places above a base place.
-/

import P.Arithmetic.P.PlaceSumsAndProductFormula

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module

namespace TangentBoundBaseChange

theorem sum_over_fibers_eq_finsum {A B : Type} (below : B → A) (t : A → Finset B)
    (ht : ∀ a W, W ∈ t a ↔ below W = a)
    (g : B → ℝ) (hg : (Function.support g).Finite) :
    ∃ S : Finset A, (∀ a ∉ S, ∑ W ∈ t a, g W = 0) ∧ ∑ a ∈ S, ∑ W ∈ t a, g W = ∑ᶠ W, g W := by
  classical
  refine ⟨hg.toFinset.image below, fun a ha => Finset.sum_eq_zero fun W hW => ?_, ?_⟩
  · by_contra hNonzero
    exact ha (Finset.mem_image.2 ⟨W, hg.mem_toFinset.2 hNonzero, (ht a W).1 hW⟩)
  · rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp),
      ← Finset.sum_fiberwise_of_maps_to (fun W hW => Finset.mem_image_of_mem below hW)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_of_ne (p := (· ∈ hg.toFinset)) fun W _ hNonzero => hg.mem_toFinset.2 hNonzero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext W
    simp [ht, and_comm]

theorem finite_support_log_finitePlace2 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    (Function.support fun W : FinitePlace L => Real.log (W M)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hM).subset fun W hW => ?_
  intro h
  exact hW (by simp only [h, Real.log_one])

end TangentBoundBaseChange

open TangentBoundBaseChange in
theorem tangent_bound_base_change_holds : TangentBoundBaseChange := by
  intro hMain hLP _ k L σ ι _ _ _ _ _ _ _ x V M β β' G hM hβ hC hG
  classical
  obtain ⟨⟨below, m, hm, hmBound⟩, hinf⟩ := hMain k L (algebraMap k L)
  choose t ht hIndexWeightEq using hmBound
  have hFinrankKPos : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hFinrankLPos : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have hLogBound28 := finite_support_log_finitePlace2 hM
  obtain ⟨S, hS0, hSumAux5⟩ := sum_over_fibers_eq_finsum below t ht (fun W => β W + Real.log (W M))
      ((hβ.union hLogBound28).subset
    (Function.support_add _ _))
  refine ⟨S, fun w => finrank ℚ k / finrank ℚ L * ∑ W ∈ t w, (β W + Real.log (W M)),
    fun w => finrank ℚ k / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
      if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0,
    fun w hw => by simp only [hS0 w hw, mul_zero], ?_, fun C hCNonneg =>
                     ⟨fun w hM4 => ?_, fun w hw => ?_⟩⟩
  · have hMultEq : ∀ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult)) =
        finrank ℚ k / finrank ℚ L := fun w => by
      field_simp [(Nat.cast_pos.2 w.mult_pos : (0 : ℝ) < w.mult).ne']
    have hSumEq : ∑ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult) *
        ∑ W : InfinitePlace L, if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0) =
        finrank ℚ k / finrank ℚ L * ∑ W : InfinitePlace L,
            (W.mult : ℝ) * (β' W + Real.log (W M)) := by
      simp_rw [← mul_assoc, hMultEq, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    have hsplit : ∑ W : InfinitePlace L, (W.mult : ℝ) * (β' W + Real.log (W M)) =
        ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W + ∑ W : InfinitePlace L,
            (W.mult : ℝ) * Real.log (W M) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have h0 := hLP L M hM
    rw [hSumEq, ← Finset.mul_sum, hSumAux5, finsum_add_distrib hβ hLogBound28, hsplit]
    calc (finrank ℚ k : ℝ) * G = finrank ℚ k / finrank ℚ L * (finrank ℚ L * G) := by field_simp
      _ ≤ finrank ℚ k / finrank ℚ L * (∑ᶠ W, β W + ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by linear_combination (-((finrank ℚ k : ℝ) / finrank ℚ L)) * h0
  · have hwc : 0 < w C.det := FinitePlace.pos_iff.2 hCNonneg
    have hloc : ∀ W ∈ t w, β W + Real.log (W M) ≤ -((m W : ℝ) * Real.log (w C.det)) := by
      intro W hW
      have hbw := (ht w W).1 hW
      have hU : NestedPowerBound (algebraMap k L) W w := ⟨m W, (hm W).1, fun z => hbw ▸ (hm W).2 z⟩
      have h1 := (hC C hCNonneg).1 w W hU hM4
      rw [map_mul, (hm W).2, hbw, Real.log_mul (pow_pos hwc _).ne' (FinitePlace.pos_iff.2 hM).ne',
        Real.log_pow] at h1
      linarith
    have hsum : ∑ W ∈ t w, (β W + Real.log (W M)) ≤
        -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hloc
    have hd : (finrank ℚ k : ℝ) * ∑ W ∈ t w, (m W : ℝ) = finrank ℚ L := by exact_mod_cast hIndexWeightEq w
    calc _ ≤ (finrank ℚ k : ℝ) / finrank ℚ L * -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [div_mul_eq_mul_div, mul_neg, ← mul_assoc, hd, neg_div, mul_div_cancel_left₀ _ hFinrankLPos.ne']
  · have hwc : 0 < w C.det := InfinitePlace.pos_iff.2 hCNonneg
    have hloc : ∀ W : InfinitePlace L, (if W.comap (algebraMap k L) =
        w then (W.mult : ℝ) * (β' W + Real.log (W M))
        else 0) ≤ -Real.log (w C.det) * (if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) else 0) := by
      intro W
      split_ifs with hW
      · have hap : ∀ z, W (algebraMap k L z) = w z := fun z => by
          rw [← InfinitePlace.comap_apply, hW]
        have h1 := (hC C hCNonneg).2 W fun a l => by rw [hap]; exact hw a l
        rw [map_mul, hap, Real.log_mul hwc.ne' (InfinitePlace.pos_iff.2 hM).ne'] at h1
        have hMultPos : (0 : ℝ) < W.mult := Nat.cast_pos.2 W.mult_pos
        nlinarith
      · simp
    have hd : (finrank ℚ k : ℝ) * ∑ W : InfinitePlace L,
        (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) = finrank ℚ L * w.mult := by
      simpa [Finset.sum_ite_eq'] using hinf fun w' => if w' = w then (1 : ℝ) else 0
    have hw0 : (0 : ℝ) < finrank ℚ L * w.mult := mul_pos hFinrankLPos (Nat.cast_pos.2 w.mult_pos)
    calc _ ≤ (finrank ℚ k : ℝ) / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
          -Real.log (w C.det) * (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ => hloc W) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_left_comm, hd,
              mul_div_cancel_right₀ _ hw0.ne']

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module IsDedekindDomain ArithmeticCore.NumberFields

namespace RamificationCostBound

theorem place_lt_one_iff_order_pos3 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) {x : K}
    (hx : x ≠ 0) :
    w x < 1 ↔ 0 < order w x := by
  have hValuationNeZero : w.maximalIdeal.valuation K x ≠ 0 := by simpa using hx
  have hw : w x = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono
      (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)
  rw [hw, order, Left.neg_pos_iff, WithZero.log_lt_iff_lt_exp hValuationNeZero, WithZero.exp_zero,
      ← NNReal.coe_one,
    NNReal.coe_lt_coe, ← map_one (WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)),
    hmono.lt_iff_lt]

theorem one_le_height {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {e : FinitePlace F → ℤ} (he : IsUniformizerOrderFamily k e) (P : FinitePlace F) : 1 ≤ e P := by
  obtain ⟨w, π, ⟨m, hm, hP⟩, hπ, hPe⟩ := he P
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have hw : w π < 1 := (place_lt_one_iff_order_pos3 w hPiNeZero).2 (by rw [hπ]; exact one_pos)
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hP]
    exact pow_lt_one₀ (apply_nonneg w π) hw hm.ne'
  have h := (place_lt_one_iff_order_pos3 P ((map_ne_zero _).2 hPiNeZero)).1 hlt
  rw [hPe] at h
  exact h

theorem two_le_place_absNorm {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    (2 : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal

theorem finite_ramified_places (hR : RamificationDiscriminantBound) {k F : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : IsUniformizerOrderFamily k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have hLogBound28 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * logRootDiscriminant F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have hPointwise : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log
      (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (two_le_place_absNorm P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ hPointwise
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * logRootDiscriminant F) / Real.log 2)
  rw [div_le_iff₀ hLogBound28] at hc
  push_cast at hle
  nlinarith

end RamificationCostBound

open RamificationCostBound in
theorem ramification_cost_bound_holds : RamificationCostBound := by
  intro hR k F _ _ _ _ _ d x₀ e hx0 hx1 he
  have hfin : ∀ z : F, z ≠ 0 → {P : FinitePlace F | P z ≠ 1}.Finite :=
    fun z hz => FinitePlace.hasFiniteMulSupport hz
  have hd : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have h1 : (1 - x₀ : F) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  refine ((((hfin _ hd).union (hfin _ hx0)).union (hfin _ h1)).union
      (finite_ramified_places hR he)).subset ?_
  intro P hP
  simp only [Function.mem_support, placeCostExponent] at hP
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at hP with hBasicBound hc
  · right
    have hNonzero : (e P : ℝ) ≠ 1 := by
      intro h
      apply hP
      rw [h]
      ring
    have hENeOneCast := one_le_height he P
    have : e P ≠ 1 := fun h => hNonzero (by exact_mod_cast h)
    omega
  · left
    by_cases hx : P x₀ = 1
    · exact Or.inr (fun h => hc ⟨hx, h⟩)
    · exact Or.inl (Or.inr hx)
  · left; left; left
    exact hBasicBound

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module ArithmeticCore.One

namespace ArchimedeanMinorBound

private lemma log_deriv_direction_linear_comb {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k)
    (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    directionalLogDeriv2 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * directionalLogDeriv2 t (v b) f := by
  simp only [directionalLogDeriv2, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma archimedean_conjugate_ratio_bound {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
    (C : Matrix (Fin s) (Fin s) k)
    (hSB : ResidueRatioPlaceBound2) (hG : AdaptedTangentData k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (residueRatio x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, hCSpec2, hTranslate2⟩ := hG
  have hMulApply : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := hCSpec2 (C b)
  rw [← hMulApply] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have hLogBound28 : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f = 0
    · simp [directionalLogDeriv2, hz]
    obtain ⟨l, -, hV⟩ := hTranslate2 f hf hz
    have hsum : directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [hMulApply, log_deriv_direction_linear_comb]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) hLogBound28).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end ArchimedeanMinorBound

open ArchimedeanMinorBound in
theorem archimedean_minor_bound_holds : ArchimedeanMinorBound := by
  intro hSB hDet6 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have hApplied := hDet6 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (residueRatio x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          InfinitePlace.norm_embedding_eq]
      exact archimedean_conjugate_ratio_bound ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at hApplied
  exact hApplied

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module ArithmeticCore.One

namespace NonarchimedeanMinorBound

variable {k : Type} [Field k] {d s : ℕ}

theorem smul_matrix_mul_row_eq_sum (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem matrix_mul_entry_div_eq_sum {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k)
    (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem logDerivDirection_matrix_mul (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k)
    (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    directionalLogDeriv2 t ((C * v) b) f = ∑ b', C b b' * directionalLogDeriv2 t (v b') f := by
  simp only [directionalLogDeriv2, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem lies_over_of_composed_place {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : FinitePlaceRestrictionExists)
    (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ)
    (hW : NestedPowerBound (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : RestrictsToPositivePower P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : NestedPowerBound (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end NonarchimedeanMinorBound

open NonarchimedeanMinorBound in
theorem nonarchimedean_minor_bound_holds : NonarchimedeanMinorBound := by
  intro hDet6 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ hTransferCost W w P m C hG hVectorCard hW hψ hSubobject
  obtain ⟨-, -, -, -, hCSpec2, hTranslate2⟩ := hG
  have hentry : ∀ b a, P a (residueRatio x₀ ((C * v) b)) ≤
      Real.exp (hTransferCost (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, hClosed4⟩ := hSubobject b
    refine hVectorCard (P a) w ((C * v) b) c e (lies_over_of_composed_place hB (ψ a) W w (P a) (m a) hW (hψ a))
        (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := hCSpec2 fun b' => t * C b b'
      exact ⟨γ, by rwa [smul_matrix_mul_row_eq_sum]⟩
    · intro f hf hFProp
      obtain ⟨l, hxl, hVl⟩ := hTranslate2 f hf hFProp
      have h1 : (C * V) b l / x l = directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) ((C * v) b) f := by
        rw [matrix_mul_entry_div_eq_sum, logDerivDirection_matrix_mul]
        simp only [hVl]
      have h2 := hClosed4 l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine hDet6 L W.val s (Matrix.of fun b a => ψ a (residueRatio x₀ ((C * v) b)))
    (fun a => (Real.exp (hTransferCost (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (residueRatio x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField

namespace PlaceNormFacts

variable {F : Type} [Field F] [NumberField F]

theorem place_eq_absNorm_zpow_neg_order (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have h0 : P.maximalIdeal.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal P]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, WithZero.toAdd_unzero_eq_log, order, neg_neg]
  push_cast
  rfl

theorem one_lt_absNorm7 (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  have h1 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact P.maximalIdeal.isPrime.ne_top
  have h0 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact P.maximalIdeal.ne_bot
  exact_mod_cast (by omega : 1 < Ideal.absNorm P.maximalIdeal.asIdeal)

theorem place_lt_imp_mul_absNorm_le (P : FinitePlace F) {y z : F} (hz : z ≠ 0) (h : P y < P z) :
    P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z := by
  by_cases hy : y = 0
  · rw [hy, map_zero, zero_mul]
    exact apply_nonneg P z
  have hN := one_lt_absNorm7 P
  rw [place_eq_absNorm_zpow_neg_order P hz, place_eq_absNorm_zpow_neg_order P hy] at h ⊢
  have hlt := (zpow_lt_zpow_iff_right₀ hN).mp h
  calc (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y) * Ideal.absNorm
        P.maximalIdeal.asIdeal
      = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y + 1) := by
        rw [zpow_add_one₀ (by positivity)]
    _ ≤ (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) :=
        zpow_le_zpow_right₀ hN.le (by omega)

end PlaceNormFacts

theorem place_norm_facts_hold : PlaceNormFacts :=
  fun _ _ _ P => ⟨fun _ hz => PlaceNormFacts.place_eq_absNorm_zpow_neg_order P hz, fun _ _ hz h =>
      PlaceNormFacts.place_lt_imp_mul_absNorm_le P hz h⟩

end ArithmeticCore.UniformExplicitBoundsForm

end
