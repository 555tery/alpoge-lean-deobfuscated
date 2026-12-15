/- Reading edition
Bounds weighted theta series on reduced Siegel matrices by a summable product majorant,
and uses root-of-unity sums to show some theta constant has norm at least ½ at large
levels.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem im_dotProduct_mulVec_ofReal (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ τ.map Complex.im *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im]

private theorem norm_exp_quadForm (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ‖exp (Real.pi * I * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)))‖ =
      Real.exp (-(Real.pi * (v ⬝ᵥ τ.map Complex.im *ᵥ v))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im]
  rw [im_dotProduct_mulVec_ofReal]
  ring

private def shiftedLatticePoint4 {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private theorem shiftedLatticePoint_eq_real {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    dual_joint_imported c n = fun j => ((shiftedLatticePoint4 c n j : ℝ) : ℂ) := by
  funext j
  simp [dual_joint_imported, shiftedLatticePoint4]

private theorem norm_weightedThetaTerm (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    ‖weightedThetaTerm M P τ c n‖ = ‖eval (dual_joint_imported c n) P‖ *
      Real.exp (-(Real.pi * (shiftedLatticePoint4 c n ⬝ᵥ τ.map Complex.im *ᵥ shiftedLatticePoint4 c n))) := by
  rw [weightedThetaTerm, norm_mul, Complex.exp_add, norm_mul, ← norm_exp_quadForm τ (shiftedLatticePoint4 c n),
    ← shiftedLatticePoint_eq_real]
  have h : ‖exp (2 * Real.pi * I * (dual_joint_imported c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))‖ = 1 := by
    rw [Complex.norm_exp, shiftedLatticePoint_eq_real]
    simp [dotProduct, Complex.mul_re, Complex.re_sum, Complex.im_sum, Complex.div_re,
      Complex.div_im]
  rw [h, mul_one]

private def thetaMajorant (t : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| + 1) ^ 2 * Real.exp (-Real.pi * (t * (m : ℝ) ^ 2 - 2 * t * |(m : ℝ)|))

private theorem thetaMajorant_nonneg (t : ℝ) (m : ℤ) : 0 ≤ thetaMajorant t m := by
  unfold thetaMajorant
  positivity

private theorem thetaMajorant_summable {t : ℝ} (ht : 0 < t) : Summable (thetaMajorant t) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound t ht 0
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound t ht 1
  have h2 := summable_pow_mul_jacobiTheta₂_term_bound t ht 2
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun m => ?_
  simp only [thetaMajorant, Int.cast_abs]
  ring

private theorem summable_and_tsum_pi_prod_le_pow {β : ℤ → ℝ} (h0 : ∀ m, 0 ≤ β m) (hβ : Summable β) :
    Summable (fun n : Fin g → ℤ => ∏ i, β (n i)) ∧
      ∑' n : Fin g → ℤ, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
  classical
  have key : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : Fin g => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i =>
        Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    calc ∑ n ∈ s, ∏ i, β (n i)
        ≤ ∑ n ∈ Fintype.piFinset fun _ : Fin g => u, ∏ i, β (n i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => h0 _
      _ = ∏ _i : Fin g, ∑ m ∈ u, β m := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _i : Fin g, ∑' m, β m :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => h0 _)
            fun _ _ => hβ.sum_le_tsum u fun _ _ => h0 _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key,
    Real.tsum_le_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key⟩

private theorem reduced_quadForm_lower_bound {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : isMinkowskiReduced c₀ τ) (x : Fin g → ℝ) :
    c₀ ^ 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  refine le_trans ?_ (hτ.2.2.1 x)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc₀.le
  exact mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)

private theorem le_prod_of_one_le2 {f : Fin g → ℝ} (hf : ∀ i, 1 ≤ f i) (j : Fin g) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  refine le_mul_of_one_le_right (by linarith [hf j]) ?_
  calc (1 : ℝ) = ∏ _i ∈ Finset.univ.erase j, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hf i

private def polyGrowthBound {M : ℕ} (c : ThetaCharacteristic g M) (P : MvPolynomial (Fin g) ℂ) : Prop :=
  ∀ n : Fin g → ℤ, ‖eval (dual_joint_imported c n) P‖ ≤ ∏ i, (|(n i : ℝ)| + 1) ^ 2

private theorem shifted_abs_le_and_sq_ge {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (i : Fin g) :
    |shiftedLatticePoint4 c n i| ≤ |(n i : ℝ)| + 1 ∧
      (n i : ℝ) ^ 2 - 2 * |(n i : ℝ)| ≤ shiftedLatticePoint4 c n i ^ 2 := by
  have ha0 : 0 ≤ ((c.1 i : ℕ) : ℝ) / M := by positivity
  have hDivLeOne : ((c.1 i : ℕ) : ℝ) / M ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (c.1 i).isLt.le) (Nat.cast_nonneg M)
  set a := ((c.1 i : ℕ) : ℝ) / M
  have hr : shiftedLatticePoint4 c n i = (n i : ℝ) + a := rfl
  rw [hr]
  refine ⟨(abs_add_le _ _).trans (by rw [abs_of_nonneg ha0]; linarith), ?_⟩
  have h1 := neg_abs_le (n i : ℝ)
  have h2 : -|(n i : ℝ)| * a ≤ (n i : ℝ) * a := mul_le_mul_of_nonneg_right h1 ha0
  have h3 : |(n i : ℝ)| * a ≤ |(n i : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) hDivLeOne
  nlinarith [sq_nonneg a]

private theorem polyGrowthBound_one {M : ℕ} (c : ThetaCharacteristic g M) : polyGrowthBound c 1 := by
  intro n
  rw [map_one, norm_one]
  calc (1 : ℝ) = ∏ _i : Fin g, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
      nlinarith [abs_nonneg (n i : ℝ)]

private theorem polyGrowthBound_quadMonomial {M : ℕ} (c : ThetaCharacteristic g M) (j k : Fin g) :
    polyGrowthBound c (X j * X k) := by
  intro n
  have hf : ∀ i, 1 ≤ |(n i : ℝ)| + 1 := fun i => by linarith [abs_nonneg (n i : ℝ)]
  rw [map_mul, eval_X, eval_X, norm_mul, shiftedLatticePoint_eq_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Finset.prod_pow, sq]
  exact mul_le_mul ((shifted_abs_le_and_sq_ge c n j).1.trans (le_prod_of_one_le2 hf j))
    ((shifted_abs_le_and_sq_ge c n k).1.trans (le_prod_of_one_le2 hf k)) (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => by linarith [hf i])

private theorem norm_weightedThetaTerm_le_prod {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : isMinkowskiReduced c₀ τ) {c : ThetaCharacteristic g M} {P : MvPolynomial (Fin g) ℂ}
    (hP : polyGrowthBound c P) (n : Fin g → ℤ) :
    ‖weightedThetaTerm M P τ c n‖ ≤ ∏ i, thetaMajorant (c₀ ^ 2) (n i) := by
  rw [norm_weightedThetaTerm]
  simp only [thetaMajorant]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul (hP n) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => by positivity)
  have h1 := reduced_quadForm_lower_bound hc₀ hτ (shiftedLatticePoint4 c n)
  have h2 : ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) ≤ ∑ i, shiftedLatticePoint4 c n i ^ 2 :=
    Finset.sum_le_sum fun i _ => (shifted_abs_le_and_sq_ge c n i).2
  have h3 : ∑ i, -Real.pi * (c₀ ^ 2 * (n i : ℝ) ^ 2 - 2 * c₀ ^ 2 * |(n i : ℝ)|) =
      -Real.pi * c₀ ^ 2 * ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  have hπ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c₀)]

private theorem weightedTheta_summable_norm_le {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : isMinkowskiReduced c₀ τ) {c : ThetaCharacteristic g M}
    {P : MvPolynomial (Fin g) ℂ} (hP : polyGrowthBound c P) :
    Summable (weightedThetaTerm M P τ c) ∧
      ‖weightedThetaSeries M P τ c‖ ≤ (∑' m, thetaMajorant (c₀ ^ 2) m) ^ g := by
  obtain ⟨hs, hle⟩ := summable_and_tsum_pi_prod_le_pow (g := g) (thetaMajorant_nonneg (c₀ ^ 2))
    (thetaMajorant_summable (by positivity))
  have hn : Summable fun n => ‖weightedThetaTerm M P τ c n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_weightedThetaTerm_le_prod hc₀ hτ hP) hs
  refine ⟨hn.of_norm, ?_⟩
  calc ‖weightedThetaSeries M P τ c‖ ≤ ∑' n, ‖weightedThetaTerm M P τ c n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : Fin g → ℤ, ∏ i, thetaMajorant (c₀ ^ 2) (n i) :=
      hn.tsum_le_tsum (norm_weightedThetaTerm_le_prod hc₀ hτ hP) hs
    _ ≤ _ := hle

private theorem det_norm_le_factorial_mul_pow {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ Fintype.card ι)
    fun σ _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : ι, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem siegel_mem_positiveImaginarySymmetricPart {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    τ ∈ positiveImaginarySymmetricPart g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem frame_values_bounded_on_reduced (hInput6 : thetaWeightedSeriesIdentities) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (M : ℕ) : ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      isMinkowskiReduced c₀ τ → ∀ f : Frame g M, ‖thetaFrameDeterminant M τ f‖ ≤ K := by
  refine ⟨(Fintype.card (Option (SymmetricIndex g))).factorial *
    ((∑' m, thetaMajorant (c₀ ^ 2) m) ^ g) ^ Fintype.card (Option (SymmetricIndex g)),
    fun τ hτ hClosedReduced f => det_norm_le_factorial_mul_pow _ fun s t => ?_⟩
  cases t with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    rw [(hInput6 g M τ (f s)).1]
    exact (weightedTheta_summable_norm_le hc₀ hClosedReduced (polyGrowthBound_one _)).2
  | some p =>
    simp only [Matrix.of_apply, Option.elim_some]
    rw [(hInput6 g M τ (f s)).2 (siegel_mem_positiveImaginarySymmetricPart hτ) p]
    exact (weightedTheta_summable_norm_le hc₀ hClosedReduced (polyGrowthBound_quadMonomial _ _ _)).2

private theorem sum_roots_of_unity_eq_ite {M : ℕ} (hM : M ≠ 0) (l : ℤ) :
    ∑ b : Fin M, exp (2 * Real.pi * I * ((l : ℂ) * (((b : ℕ) : ℂ) / M))) =
      if (M : ℤ) ∣ l then (M : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  set ζ := exp (2 * Real.pi * I / M) with hZetaAux10
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℂ) / M))) = (ζ ^ l) ^ b := fun b => by
    rw [hZetaAux10, ← exp_int_mul, ← exp_nat_mul]
    congr 1
    ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ M = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hζ.pow_eq_one, _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem multi_sum_roots_of_unity_eq_ite {M : ℕ} (hM : M ≠ 0) (l : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, exp (2 * Real.pi * I * ∑ j, (l j : ℂ) * (((b j : ℕ) : ℂ) / M)) =
      if ∀ j, (M : ℤ) ∣ l j then (M : ℂ) ^ g else 0 := by
  simp only [Finset.mul_sum, Complex.exp_sum]
  rw [← Fintype.prod_sum fun j (b : Fin M) =>
    exp (2 * Real.pi * I * ((l j : ℂ) * (((b : ℕ) : ℂ) / M)))]
  simp only [sum_roots_of_unity_eq_ite hM]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem sum_thetaConst_over_b_eq {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hsum : ∀ c : ThetaCharacteristic g M, Summable (weightedThetaTerm M 1 τ c)) :
    ∑ b : Fin g → Fin M, weightedThetaSeries M 1 τ ((fun _ => ⟨0, hM⟩), b) =
      (M : ℂ) ^ g * ∑' k : Fin g → ℤ, exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
  set T : (Fin g → ℤ) → ℂ := fun n =>
    exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ))) with hT
  set F : (Fin g → ℤ) → ℂ := fun n =>
    if ∀ j, (M : ℤ) ∣ n j then (M : ℂ) ^ g * T n else 0 with hF
  have hi : Function.Injective fun (k : Fin g → ℤ) j => (M : ℤ) * k j := fun k k' h =>
    funext fun j => mul_left_cancel₀ (by exact_mod_cast hM.ne') (congrFun h j)
  have h1 : ∀ n, ∑ b : Fin g → Fin M, weightedThetaTerm M 1 τ ((fun _ => ⟨0, hM⟩), b) n = F n := by
    intro n
    have e : ∀ b : Fin g → Fin M, weightedThetaTerm M 1 τ ((fun _ => ⟨0, hM⟩), b) n =
        T n * exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M)) := by
      intro b
      have hs : dual_joint_imported ((fun _ => ⟨0, hM⟩), b) n = fun j => (n j : ℂ) := by
        funext j
        simp [dual_joint_imported]
      simp only [weightedThetaTerm, hs, map_one, one_mul, hT, ← Complex.exp_add]
      simp [dotProduct]
    simp only [e, ← Finset.mul_sum, multi_sum_roots_of_unity_eq_ite hM.ne' n, hF]
    split_ifs <;> ring
  have h2 : Function.support F ⊆ Set.range fun (k : Fin g → ℤ) j => (M : ℤ) * k j := by
    intro n hn
    have h : ∀ j, (M : ℤ) ∣ n j := by
      by_contra h
      exact hn (by simp [hF, h])
    choose k hk using h
    exact ⟨k, funext fun j => (hk j).symm⟩
  calc ∑ b : Fin g → Fin M, weightedThetaSeries M 1 τ ((fun _ => ⟨0, hM⟩), b)
      = ∑' n, ∑ b : Fin g → Fin M, weightedThetaTerm M 1 τ ((fun _ => ⟨0, hM⟩), b) n := by
        simp only [weightedThetaSeries]
        exact (Summable.tsum_finsetSum fun b _ => hsum _).symm
    _ = ∑' n, F n := tsum_congr h1
    _ = ∑' k : Fin g → ℤ, F fun j => (M : ℤ) * k j := (hi.tsum_eq h2).symm
    _ = ∑' k : Fin g → ℤ, (M : ℂ) ^ g * exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
        refine tsum_congr fun k => ?_
        have hd : ∀ j, (M : ℤ) ∣ (M : ℤ) * k j := fun j => Dvd.intro _ rfl
        simp only [hF, hd, implies_true, ↓reduceIte, hT]
        push_cast
        rfl
    _ = _ := tsum_mul_left

private theorem reduced_imag_part_bounds {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (hClosedReduced : isMinkowskiReduced c₀ τ) :
    IsReducedImaginaryPart c₀ (1 / c₀) (τ.map Complex.im) := by
  refine ⟨?_, fun i j => ?_, hClosedReduced.2.2.1, hClosedReduced.1⟩
  · ext i j
    simp [hτ.1.apply i j]
  · have h := hClosedReduced.2.1 i j
    simp only [Matrix.map_apply]
    rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact h

private theorem exists_large_thetaConst_on_reduced (hInput6 : thetaWeightedSeriesIdentities) (hUniformTheta : PolynomialThetaTailBound) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : ∃ M₁ : ℕ, ∀ M : ℕ, 0 < M → M₁ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      sourceSiegel τ → isMinkowskiReduced c₀ τ → ∃ c : ThetaCharacteristic g M, 1 / 2 ≤ ‖thetaConstant M τ c‖ := by
  obtain ⟨N₀, K, κ, hκ, hD⟩ := hUniformTheta g 0 c₀ (1 / c₀) 0 hc₀
  have hlim : Tendsto (fun M : ℕ => K * Real.exp (-κ * M)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))
    simpa using h.const_mul K
  have hEventuallyLt := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    (hEventuallyLt.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀))
  refine ⟨M₁, fun M hM hMOneLe τ hτ hClosedReduced => ?_⟩
  obtain ⟨nBound, hN⟩ := hM₁ M hMOneLe
  set Y := τ.map Complex.im
  obtain ⟨hs, hb⟩ := hD M hN Y (reduced_imag_part_bounds hc₀ hτ hClosedReduced) 0 (by simp) 1 (by simp)
  set D : (Fin g → ℤ) → ℝ := fun k =>
    ‖MvPolynomial.eval (fun i => (shiftedLatticePoint2 0 M k i : ℂ)) (1 : MvPolynomial (Fin g) ℂ)‖ *
      Real.exp (-Real.pi * (shiftedLatticePoint2 0 M k ⬝ᵥ Y *ᵥ shiftedLatticePoint2 0 M k)) with hDDef
  set S : (Fin g → ℤ) → ℂ := fun k =>
    exp (Real.pi * I * ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) with hS
  have hnorm : ∀ k, ‖S k‖ = D k := by
    intro k
    have e : (fun j => (M : ℂ) * k j) = fun j => ((shiftedLatticePoint2 0 M k j : ℝ) : ℂ) := by
      funext j
      simp [shiftedLatticePoint2]
    simp only [hS, hDDef, e, norm_exp_quadForm, map_one, norm_one, one_mul, neg_mul]
    rfl
  have hSummable : Summable S := Summable.of_norm (hs.congr fun k => (hnorm k).symm)
  have hNormIte : ∀ k : Fin g → ℤ, ‖(if k = 0 then 0 else S k)‖ = if k = 0 then 0 else D k := by
    intro k
    split_ifs <;> simp [hnorm]
  have hDNonneg : ∀ k, 0 ≤ D k := fun k => by rw [← hnorm]; exact norm_nonneg _
  have hSummableOffZero : Summable fun k : Fin g → ℤ => ‖(if k = 0 then 0 else S k)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    rw [hNormIte]
    split_ifs
    · exact hDNonneg k
    · exact le_rfl
  have hcoeff : ∑ m ∈ (1 : MvPolynomial (Fin g) ℂ).support, ‖(1 : MvPolynomial (Fin g) ℂ).coeff m‖
      = 1 := by
    rw [MvPolynomial.support_one]
    simp
  have hE : ‖∑' k : Fin g → ℤ, (if k = 0 then 0 else S k)‖ ≤ K * Real.exp (-κ * M) := by
    refine (norm_tsum_le_tsum_norm hSummableOffZero).trans ?_
    simp only [hNormIte]
    refine hb.trans (le_of_eq ?_)
    rw [hcoeff]
    simp
  have hS0 : S 0 = 1 := by simp [hS]
  have hsum : ‖∑' k, S k‖ ≥ 1 / 2 := by
    rw [hSummable.tsum_eq_add_tsum_ite 0, hS0]
    have := norm_sub_norm_le (1 : ℂ) (-∑' k : Fin g → ℤ, (if k = 0 then 0 else S k))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hSummableTerm : ∀ c : ThetaCharacteristic g M, Summable (weightedThetaTerm M 1 τ c) := fun c =>
    (weightedTheta_summable_norm_le hc₀ hClosedReduced (polyGrowthBound_one c)).1
  have hav := sum_thetaConst_over_b_eq hM hSummableTerm
  have : Nonempty (Fin g → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ‖∑ b : Fin g → Fin M, weightedThetaSeries M 1 τ ((fun _ => ⟨0, hM⟩), b)‖ <
      (M : ℝ) ^ g * (1 / 2) := by
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ b : Fin g → Fin M, ‖weightedThetaSeries M 1 τ ((fun _ => ⟨0, hM⟩), b)‖
        < ∑ _b : Fin g → Fin M, (1 / 2 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => by
            rw [← (hInput6 g M τ _).1]
            exact hcon _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  rw [hav, norm_mul, norm_pow, Complex.norm_natCast] at hlt
  have hMg : 0 < (M : ℝ) ^ g := by positivity
  nlinarith

theorem thetaConst_bounds_on_reduced : frameBoundFromReduction := by
  intro hSetup hSA hSR hUniformTheta hInput6 g
  obtain ⟨c₀, hc₀, hClosedReduced⟩ := hSR g
  obtain ⟨M₁, hM₁⟩ := exists_large_thetaConst_on_reduced (g := g) hInput6 hUniformTheta hc₀
  refine ⟨2 * (M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h2 : 2 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hMOneLe : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨K₃, hK₃⟩ := frame_values_bounded_on_reduced (g := g) hInput6 hc₀ M
  refine ⟨max K₃ 0 * 2 ^ thetaFrameExponent g, fun τ hτ f' => ?_⟩
  obtain ⟨γ, hγ, hTransfer⟩ := hClosedReduced τ hτ
  obtain ⟨hunit, hProp, -⟩ := hSA g γ hγ τ hτ
  obtain ⟨σ, ζ, hζ, H⟩ := hSetup g M h2 hM γ hγ
  obtain ⟨h, hh, hθ, hW⟩ := H τ hτ
  obtain ⟨c, hc⟩ := hM₁ M hM hMOneLe _ hProp hTransfer
  refine ⟨σ c, ?_⟩
  have hHNeZero : h ≠ 0 := by
    rintro rfl
    exact hunit.ne_zero (by rw [← hh]; simp)
  have hWApplied := hW fun s => σ.symm (f' s)
  simp only [Equiv.apply_symm_apply] at hWApplied
  have hProdNormOne : ‖∏ s, ζ (σ.symm (f' s))‖ = 1 := by
    rw [norm_prod]
    simp [hζ]
  have hNormEq : ‖thetaFrameDeterminant M (symplecticAction2 γ τ) fun s => σ.symm (f' s)‖ =
      ‖h‖ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ f'‖ := by
    rw [hWApplied, norm_mul, norm_mul, norm_pow, hProdNormOne, mul_one]
  have hNormMul : ‖thetaConstant M (symplecticAction2 γ τ) c‖ = ‖h‖ * ‖thetaConstant M τ (σ c)‖ := by
    rw [hθ c, norm_mul, norm_mul, hζ, mul_one]
  have hbound := hK₃ _ hProp hTransfer fun s => σ.symm (f' s)
  have hpos : 0 < ‖h‖ ^ thetaFrameExponent g := pow_pos (norm_pos_iff.2 hHNeZero) _
  have hOneLe : 1 ≤ 2 ^ thetaFrameExponent g *
      ‖thetaConstant M (symplecticAction2 γ τ) c‖ ^ thetaFrameExponent g := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have key : ‖h‖ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ f'‖ ≤
      ‖h‖ ^ thetaFrameExponent g * (max K₃ 0 * 2 ^ thetaFrameExponent g *
        ‖thetaConstant M τ (σ c)‖ ^ thetaFrameExponent g) := by
    rw [← hNormEq]
    calc _ ≤ max K₃ 0 := hbound.trans (le_max_left _ _)
      _ = max K₃ 0 * 1 := (mul_one _).symm
      _ ≤ max K₃ 0 * (2 ^ thetaFrameExponent g *
          ‖thetaConstant M (symplecticAction2 γ τ) c‖ ^ thetaFrameExponent g) :=
        mul_le_mul_of_nonneg_left hOneLe (le_max_right _ _)
      _ = _ := by
        rw [hNormMul, mul_pow]
        ring
  exact le_of_mul_le_mul_left key hpos

end ArithmeticCore.AbelianHeights2
