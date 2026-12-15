/- Reading edition
Combines entropy estimates for sums and determinants with block pivots to derive linear,
bilinear, and quotient volume bounds.
-/

module
public import P.Vojta.D.DeterminantVolumeAndDerivationAlgebra

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.AbcCriteria.stages2.AdmissibleBounds

section Construction12
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem component_entropy_nonneg {N : ℝ} (hN : 0 ≤ N) : 0 ≤ archimedeanFactor2 w N := by
  unfold archimedeanFactor2; split_ifs <;> linarith

theorem archimedean_factor_mono {N N' : ℝ} (h : N ≤ N') : archimedeanFactor2 w N ≤ archimedeanFactor2 w N' := by
  unfold archimedeanFactor2; split_ifs <;> linarith

theorem component_entropy_mul (N N' : ℝ) : archimedeanFactor2 w N * archimedeanFactor2 w N' = archimedeanFactor2 w (N * N') := by
  unfold archimedeanFactor2; split_ifs <;> simp

theorem component_entropy_pow (N : ℝ) (n : ℕ) : archimedeanFactor2 w N ^ n = archimedeanFactor2 w (N ^ n) := by
  unfold archimedeanFactor2; split_ifs <;> simp

theorem abs_sum_le_component_entropy_mul {α : Type} (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, w (f x) ≤ M) : w (∑ x ∈ s, f x) ≤ archimedeanFactor2 w s.card * M := by
  unfold archimedeanFactor2
  split_ifs with h
  · rw [one_mul]
    exact Finset.sum_induction f (fun y => w y ≤ M) (fun a b ha hb => (h a b).trans (max_le ha hb))
      (by simpa using hM) hf
  · calc w (∑ x ∈ s, f x) ≤ ∑ x ∈ s, w (f x) := AbsoluteValue.sum_le w s f
      _ ≤ ∑ _x ∈ s, M := Finset.sum_le_sum hf
      _ = s.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem det_le_archimedean_factor_mul_pow {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n F) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ a b, w (B a b) ≤ M) : w B.det ≤ archimedeanFactor2 w (Fintype.card n).factorial * M ^ Fintype.card n := by
  rw [Matrix.det_apply]
  have := abs_sum_le_component_entropy_mul w Finset.univ (fun σ : Equiv.Perm n => Equiv.Perm.sign σ • ∏ i, B (σ i) i)
    (pow_nonneg hM (Fintype.card n)) fun σ _ => by
      have hs : w (Equiv.Perm.sign σ • ∏ i, B (σ i) i) = ∏ i, w (B (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
      rw [hs, ← Finset.card_univ (α := n), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
  rwa [Finset.card_univ, Fintype.card_perm] at this

theorem volume_nonneg {ι κ : Type} [Fintype κ] [DecidableEq κ] (A : ι → κ → F) : 0 ≤ determinantValue w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem volume_mul_det_le_entropy_factorial {ι n : Type} [Fintype n] [DecidableEq n] (A : ι → n → F) (U : Matrix n n F)
    (h : ∀ α a, w ((Matrix.of A * U) α a) ≤ 1) : determinantValue w A * w U.det ≤ archimedeanFactor2 w (Fintype.card n).factorial := by
  unfold determinantValue
  rw [Real.iSup_mul_of_nonneg (w.nonneg _)]
  refine Real.iSup_le (fun f => ?_) (component_entropy_nonneg w (Nat.cast_nonneg _))
  rw [← map_mul, ← Matrix.det_mul]
  have := det_le_archimedean_factor_mul_pow w ((Matrix.of fun b a => A (f b) a) * U) zero_le_one fun b a => by
    simpa [Matrix.mul_apply] using h (f b) a
  simpa using this

end Construction12

theorem linear_block_det_bound_of_coeff_le (pivot : PivotNormalization) (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ]
    [Fintype τ] [DecidableEq κ] [DecidableEq μ] : ∃ N : ℝ, 0 ≤ N ∧ ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
      (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ), 0 < determinantValue w A → 0 ≤ C → (∀ b t, w (c b t) ≤ C) →
      (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * determinantValue w (fun α => A α ∘ .inl) ≤
        archimedeanFactor2 w N * C ^ Fintype.card μ * determinantValue w A := by
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    by positivity, fun F _ w A c l C hA hC hc hVanish2 => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have hCMul : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, hVanish2]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x = (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have hAux : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, hCMul]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hThetaMul3 : ∀ b a, (Θ * R) b a = ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
    intro b a
    have e := congrFun (congrFun hAux b) (.inr a)
    rw [Matrix.mul_apply] at e
    simp only [hLU, Matrix.of_apply, Matrix.fromCols_apply_inr] at e
    exact e.symm
  have hEntryBound : ∀ b a, w ((Θ * R) b a) ≤ archimedeanFactor2 w (Fintype.card τ) * C := by
    intro b a
    rw [hThetaMul3]
    have := abs_sum_le_component_entropy_mul w Finset.univ
      (fun t => c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a)) hC fun t _ => by
        rw [map_mul]; simpa using mul_le_mul (hc b t) (hU (l t) (.inr a)) (w.nonneg _) hC
    rwa [Finset.card_univ] at this
  have h1 : w Θ.det * w R.det ≤
      archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * C) ^ Fintype.card μ := by
    rw [← map_mul, ← Matrix.det_mul]
    exact det_le_archimedean_factor_mul_pow w _ (mul_nonneg (component_entropy_nonneg w (Nat.cast_nonneg _)) hC) hEntryBound
  have h2 : determinantValue w (fun α => A α ∘ .inl) * w P.det ≤ archimedeanFactor2 w (Fintype.card κ).factorial :=
    volume_mul_det_le_entropy_factorial w _ P fun α a => by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := volume_nonneg w A
  have hV1 := volume_nonneg w (fun α => A α ∘ .inl)
  have hS1 : 0 ≤ archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * C) ^ Fintype.card μ :=
    mul_nonneg (component_entropy_nonneg w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (component_entropy_nonneg w (Nat.cast_nonneg _)) hC) _)
  have hconst : archimedeanFactor2 w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ =
      archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * C) ^ Fintype.card μ *
        archimedeanFactor2 w (Fintype.card κ).factorial := by
    rw [← component_entropy_mul, ← component_entropy_mul, ← component_entropy_pow, mul_pow]; ring
  rw [hconst]
  calc w Θ.det * determinantValue w (fun α => A α ∘ .inl)
      ≤ w Θ.det * determinantValue w (fun α => A α ∘ .inl) * (determinantValue w A * (w P.det * w R.det)) :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) hV1) hPR
    _ = (w Θ.det * w R.det) * (determinantValue w (fun α => A α ∘ .inl) * w P.det) * determinantValue w A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (mul_nonneg hV1 (w.nonneg _)) hS1) hV

theorem linear_block_bound_of_pivot (pivot : PivotNormalization) : RowCombinationVolumeBound := by
  intro ι κ μ τ _ _ _ _ _ _
  obtain ⟨N, -, hN⟩ := linear_block_det_bound_of_coeff_le pivot ι κ μ τ
  refine ⟨N, fun F _ w A c l hA hc hVanish2 => ?_⟩
  simpa using hN F w A c l 1 hA zero_le_one hc hVanish2

theorem bilinear_block_bound_of_pivot (pivot : PivotNormalization) : BilinearCombinationVolumeBound := by
  intro ι κ μ τ _ _ _ _ _ _
  classical
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    fun F _ w A c l r hA hc hMemRadical => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set G : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hG
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  set L' : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (r t) x with hL'
  set U : Matrix (κ ⊕ μ) (κ ⊕ μ) F := Matrix.fromBlocks P Q 0 R with hUDef2
  have hentry : ∀ (X Y : Matrix τ (κ ⊕ μ) F) x y,
      (X.transpose * Matrix.diagonal c * Y) x y = ∑ t, c t * X t x * Y t y := by
    intro X Y x y
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 G := by
    ext (a | a) (b | b) <;> simp [hentry, hMemRadical, hG, hL, hL']
  have hG' : (L * U).transpose * Matrix.diagonal c * (L' * U) = Matrix.fromBlocks 0 0 0 (R.transpose * G * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, hUDef2, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have hGramEntry : ∀ a b, (R.transpose * G * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hG' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have hEntryBound : ∀ a b, w ((R.transpose * G * R) a b) ≤ archimedeanFactor2 w (Fintype.card τ) * 1 := by
    intro a b
    rw [hGramEntry]
    have := abs_sum_le_component_entropy_mul w Finset.univ
      (fun t => c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b)) zero_le_one
      fun t _ => by
        rw [map_mul, map_mul]
        simpa using mul_le_mul (mul_le_mul (hc t) (hU (l t) (.inr a)) (w.nonneg _) zero_le_one)
          (hU (r t) (.inr b)) (w.nonneg _) (by norm_num)
    rwa [Finset.card_univ] at this
  have hS1 : 0 ≤ archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * 1) ^ Fintype.card μ :=
    mul_nonneg (component_entropy_nonneg w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (component_entropy_nonneg w (Nat.cast_nonneg _)) zero_le_one) _)
  have h1 : w G.det * w R.det ^ 2 ≤
      archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := det_le_archimedean_factor_mul_pow w _ (mul_nonneg (component_entropy_nonneg w (Nat.cast_nonneg _)) zero_le_one) hEntryBound
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w G.det * w R.det ^ 2 = w R.det * w G.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : determinantValue w (fun α => A α ∘ .inl) * w P.det ≤ archimedeanFactor2 w (Fintype.card κ).factorial :=
    volume_mul_det_le_entropy_factorial w _ P fun α a => by
      simpa [hUDef2, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := volume_nonneg w A
  have hV1 := volume_nonneg w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ determinantValue w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : archimedeanFactor2 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * 1) ^ Fintype.card μ *
        archimedeanFactor2 w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← component_entropy_mul, ← component_entropy_mul, ← component_entropy_pow, ← component_entropy_pow]; ring
  rw [hconst]
  calc w G.det * determinantValue w (fun α => A α ∘ .inl) ^ 2
      ≤ w G.det * determinantValue w (fun α => A α ∘ .inl) ^ 2 * (determinantValue w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w G.det * w R.det ^ 2) * (determinantValue w (fun α => A α ∘ .inl) * w P.det) ^ 2 * determinantValue w A ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

theorem quotient_volume_bound_of_pivot (pivot : PivotNormalization) : ColumnChangeVolumeComparison := by
  intro ι ι' κ κ' μ _ _ _ _ _ _ _ _
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  obtain ⟨N₁, -, hForms⟩ := linear_block_det_bound_of_coeff_le pivot ι' κ' μ ι
  refine ⟨N₁ * max N₀ 0 ^ Fintype.card μ * (Fintype.card (κ ⊕ μ)).factorial,
    fun F _ w A A' j m hA hA' hl hr => ?_⟩
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := hN₀ F w A hA
  set leftBlock : Matrix μ κ F := Matrix.of fun b a => ∑ α, c b α * A α (.inl a) with hTKappa
  set restrictedSet : Matrix μ μ F := Matrix.of fun b a => ∑ α, c b α * A α (.inr a) with hTμ
  have hT : c * Matrix.of A = Matrix.fromCols leftBlock restrictedSet := by
    ext b (a | a) <;> simp [hTKappa, hTμ, Matrix.mul_apply]
  have hTU : Matrix.fromCols leftBlock restrictedSet * Matrix.fromBlocks P Q 0 R = Matrix.fromCols 0 1 := by
    rw [← hT, Matrix.mul_assoc, hcU]
  have hTop2 : leftBlock * P = 0 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inl a)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have hDetPNeZero : P.det ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hP
    linarith
  have hT0 : leftBlock = 0 :=
    calc leftBlock = leftBlock * P * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDetPNeZero), Matrix.mul_one]
      _ = 0 := by rw [hTop2, Matrix.zero_mul]
  have hTR : restrictedSet * R = 1 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inr a)
    rw [hT0] at e
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have hDetAux4 : w restrictedSet.det * w R.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hTR, Matrix.det_one, map_one]
  have hVanish2 : ∀ b a', ∑ α, c b α * A' (j α) (.inl a') = 0 := by
    intro b a'
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∑ α, c b α * A α (.inl a) = 0 := by
      have := congrFun (congrFun hT0 b) a
      simpa [hTKappa] using this
    calc ∑ α, c b α * (A α (.inl a) * m a a') = (∑ α, c b α * A α (.inl a)) * m a a' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  have hC : 0 ≤ archimedeanFactor2 w (max N₀ 0) := component_entropy_nonneg w (le_max_right _ _)
  have hc' : ∀ b α, w (c b α) ≤ archimedeanFactor2 w (max N₀ 0) := fun b α => (hc b α).trans (archimedean_factor_mono w (le_max_left _ _))
  have hf := hForms F w A' c j (archimedeanFactor2 w (max N₀ 0)) hA' hC hc' hVanish2
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = restrictedSet := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := volume_mul_det_le_entropy_factorial w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := volume_nonneg w A
  have hV1 := volume_nonneg w (fun α => A α ∘ .inl)
  have hV1' := volume_nonneg w (fun α => A' α ∘ .inl)
  have hSBound : 0 ≤ archimedeanFactor2 w (Fintype.card (κ ⊕ μ)).factorial := component_entropy_nonneg w (Nat.cast_nonneg _)
  have hLocal26 : determinantValue w A * w R.det ≤ archimedeanFactor2 w (Fintype.card (κ ⊕ μ)).factorial * determinantValue w (fun α => A α ∘ .inl) :=
    calc determinantValue w A * w R.det ≤ determinantValue w A * w R.det * (determinantValue w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = determinantValue w A * (w P.det * w R.det) * determinantValue w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  calc determinantValue w A * determinantValue w (fun α => A' α ∘ .inl)
      = determinantValue w A * determinantValue w (fun α => A' α ∘ .inl) * (w restrictedSet.det * w R.det) := by rw [hDetAux4, mul_one]
    _ = (determinantValue w A * w R.det) * (w restrictedSet.det * determinantValue w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (archimedeanFactor2 w (Fintype.card (κ ⊕ μ)).factorial * determinantValue w (fun α => A α ∘ .inl)) *
          (archimedeanFactor2 w N₁ * archimedeanFactor2 w (max N₀ 0) ^ Fintype.card μ * determinantValue w A') :=
        mul_le_mul hLocal26 hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg hSBound hV1)
    _ = _ := by rw [← component_entropy_mul, ← component_entropy_mul, ← component_entropy_pow]; ring

end ArithmeticCore.V.AbcCriteria.stages2.AdmissibleBounds

namespace ArithmeticCore.V.AbcCriteria.stages2

theorem volume_lemmas_from_pivot : VolumeLemmasFromPivot := fun pivot =>
  ⟨AdmissibleBounds.linear_block_bound_of_pivot pivot, AdmissibleBounds.bilinear_block_bound_of_pivot pivot, AdmissibleBounds.quotient_volume_bound_of_pivot pivot⟩

end ArithmeticCore.V.AbcCriteria.stages2
