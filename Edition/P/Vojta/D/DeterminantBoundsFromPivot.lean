/- Reading edition
Combines pivot normalization with explicit factorial and power estimates to prove
determinant bounds for linear combinations, bilinear forms and base changes of volumes,
absorbing constants into the lifted growth function.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
import P.Vojta.A.AdmissibleBlockDeterminantBounds
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.stages2.AdmissibleBounds

variable {G G' : ℕ → ℕ}

private theorem linear_det_bound_explicit (pivot : PivotNormalization2 G) (ι κ μ τ : Type) [Fintype ι] [Fintype κ]
    [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ) (hA : 0 < determinantValue w A) (hC : 0 ≤ C)
    (hc : ∀ b t, w (c b t) ≤ C) (hVanish2 : ∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) :
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * determinantValue w (fun α => A α ∘ .inl) ≤
      archimedeanFactor2 w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ * determinantValue w A := by
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have hCMul : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, hVanish2]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x =
      (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have hAux : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, hCMul]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hThetaMul3 : ∀ b a, (Θ * R) b a =
      ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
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

private theorem bilinear_det_bound_explicit (pivot : PivotNormalization2 G) (ι κ μ τ : Type) [Fintype ι]
    [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F]
    (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F) (l r : τ → ι) (hA : 0 < determinantValue w A)
    (hc : ∀ t, w (c t) ≤ 1)
    (hMemRadical : ∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧
      ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) :
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        determinantValue w (fun α => A α ∘ .inl) ^ 2 ≤
      archimedeanFactor2 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * determinantValue w A ^ 2 := by
  classical
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set B : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hB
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
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 B := by
    ext (a | a) (b | b) <;> simp [hentry, hMemRadical, hB, hL, hL']
  have hB' : (L * U).transpose * Matrix.diagonal c * (L' * U) =
      Matrix.fromBlocks 0 0 0 (R.transpose * B * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, hUDef2, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have hCongruenceSum : ∀ a b, (R.transpose * B * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hB' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have hEntryBound : ∀ a b, w ((R.transpose * B * R) a b) ≤ archimedeanFactor2 w (Fintype.card τ) * 1 := by
    intro a b
    rw [hCongruenceSum]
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
  have h1 : w B.det * w R.det ^ 2 ≤
      archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := det_le_archimedean_factor_mul_pow w _ (mul_nonneg (component_entropy_nonneg w (Nat.cast_nonneg _)) zero_le_one) hEntryBound
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w B.det * w R.det ^ 2 = w R.det * w B.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : determinantValue w (fun α => A α ∘ .inl) * w P.det ≤ archimedeanFactor2 w (Fintype.card κ).factorial :=
    volume_mul_det_le_entropy_factorial w _ P fun α a => by
      simpa [hUDef2, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV1 := volume_nonneg w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ determinantValue w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : archimedeanFactor2 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      archimedeanFactor2 w (Fintype.card μ).factorial * (archimedeanFactor2 w (Fintype.card τ) * 1) ^ Fintype.card μ *
        archimedeanFactor2 w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← component_entropy_mul, ← component_entropy_mul, ← component_entropy_pow, ← component_entropy_pow]; ring
  rw [hconst]
  calc w B.det * determinantValue w (fun α => A α ∘ .inl) ^ 2
      ≤ w B.det * determinantValue w (fun α => A α ∘ .inl) ^ 2 * (determinantValue w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w B.det * w R.det ^ 2) * (determinantValue w (fun α => A α ∘ .inl) * w P.det) ^ 2 * determinantValue w A ^ 2 := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

private theorem base_change_bound_explicit (pivot : PivotNormalization2 G) (ι ι' κ κ' μ : Type) [Fintype ι]
    [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ] [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ]
    (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F)
    (j : ι → ι') (m : κ → κ' → F) (hA : 0 < determinantValue w A) (hA' : 0 < determinantValue w A')
    (hl : ∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a')
    (hr : ∀ α b, A' (j α) (.inr b) = A α (.inr b)) :
    determinantValue w A * determinantValue w (fun α => A' α ∘ .inl) ≤
      archimedeanFactor2 w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
        (Fintype.card ι : ℝ) ^ Fintype.card μ) *
        (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
        (Fintype.card (κ ⊕ μ)).factorial) * (determinantValue w A' * determinantValue w fun α => A α ∘ .inl) := by
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := pivot ι κ μ F w A hA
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
  have hC : 0 ≤ archimedeanFactor2 w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) :=
    component_entropy_nonneg w (Nat.cast_nonneg _)
  have hf := linear_det_bound_explicit pivot ι' κ' μ ι F w A' c j _ hA' hC hc hVanish2
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = restrictedSet := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := volume_mul_det_le_entropy_factorial w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := volume_nonneg w A
  have hV1 := volume_nonneg w (fun α => A α ∘ .inl)
  have hV1' := volume_nonneg w (fun α => A' α ∘ .inl)
  have hSBound : 0 ≤ archimedeanFactor2 w (Fintype.card (κ ⊕ μ)).factorial := component_entropy_nonneg w (Nat.cast_nonneg _)
  have hLocal26 : determinantValue w A * w R.det ≤
      archimedeanFactor2 w (Fintype.card (κ ⊕ μ)).factorial * determinantValue w (fun α => A α ∘ .inl) :=
    calc determinantValue w A * w R.det ≤ determinantValue w A * w R.det * (determinantValue w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = determinantValue w A * (w P.det * w R.det) * determinantValue w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  have hconst : ∀ a b d : ℝ, archimedeanFactor2 w (a * b ^ Fintype.card μ * d) =
      archimedeanFactor2 w a * archimedeanFactor2 w b ^ Fintype.card μ * archimedeanFactor2 w d := fun a b d => by
    rw [component_entropy_pow, component_entropy_mul, component_entropy_mul]
  calc determinantValue w A * determinantValue w (fun α => A' α ∘ .inl)
      = determinantValue w A * determinantValue w (fun α => A' α ∘ .inl) * (w restrictedSet.det * w R.det) := by rw [hDetAux4, mul_one]
    _ = (determinantValue w A * w R.det) * (w restrictedSet.det * determinantValue w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (archimedeanFactor2 w (Fintype.card (κ ⊕ μ)).factorial * determinantValue w (fun α => A α ∘ .inl)) *
          (archimedeanFactor2 w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
            (Fintype.card ι : ℝ) ^ Fintype.card μ)) *
            archimedeanFactor2 w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
            determinantValue w A') :=
        mul_le_mul hLocal26 hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg hSBound hV1)
    _ = _ := by rw [hconst]; ring

private theorem factorial_linear_le_lift (hG : Lift G G') (i k m t : ℕ) :
    k.factorial * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.val_prod_le_add (h.factorial_le_growth hm) (h.twice_pow_le ht hm)
  have h2 : k.factorial ≤ G^[2] (i + k + m + t) := h.up (h.factorial_le_growth hk) (by norm_num)
  exact hG.le (h.val_prod_le_add h2 h1) (by norm_num)

private theorem factorial_sq_le_lift (hG : Lift G G') (i k m t : ℕ) :
    k.factorial ^ 2 * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.val_prod_le_add (h.factorial_le_growth hm) (h.twice_pow_le ht hm)
  have h2 : k.factorial * k.factorial ≤ G^[2] (i + k + m + t) :=
    h.val_prod_le_add (h.factorial_le_growth hk) (h.factorial_le_growth hk)
  rw [sq]
  exact hG.le (h.val_prod_le_add h2 h1) (by norm_num)

private theorem base_change_const_le_lift (hG : Lift G G') (i i' k k' m : ℕ) :
    k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m * (k + m).factorial ≤
      G' (i + i' + k + k' + m) := by
  have h := hG.1
  have hk' : k' ≤ G^[0] (i + i' + k + k' + m) := by show k' ≤ i + i' + k + k' + m; omega
  have hm : m ≤ G^[0] (i + i' + k + k' + m) := by show m ≤ i + i' + k + k' + m; omega
  have hi : i ≤ G^[0] (i + i' + k + k' + m) := by show i ≤ i + i' + k + k' + m; omega
  have hkm2 : k + m ≤ G^[0] (i + i' + k + k' + m) := by show k + m ≤ i + i' + k + k' + m; omega
  have hBaseIterateBound : i + k + m ≤ G^[0] (i + i' + k + k' + m) := by
    show i + k + m ≤ i + i' + k + k' + m; omega
  have a1 : m.factorial * i ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.val_prod_le_add (h.factorial_le_growth hm) (h.twice_pow_le hi hm)
  have a2 : k'.factorial * (m.factorial * i ^ m) ≤ G^[3] (i + i' + k + k' + m) :=
    h.val_prod_le_add (h.up (h.factorial_le_growth hk') (by norm_num)) a1
  have a3 : G (i + k + m) ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.twice_pow_le (h.growth_le_step hBaseIterateBound) (h.up hm (by norm_num))
  have hMulLeftLe : k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m ≤ G^[4] (i + i' + k + k' + m) :=
    h.val_prod_le_add a2 (h.up a3 (by norm_num))
  exact hG.le (h.val_prod_le_add hMulLeftLe (h.up (h.factorial_le_growth hkm2) (by norm_num))) (by norm_num)

theorem determinant_bounds_holds : DeterminantBoundsStatement := by
  intro G G' hG pivot
  refine ⟨?_, ?_, ?_⟩
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l hA hc hVanish2
    have hb := linear_det_bound_explicit pivot ι κ μ τ F w A c l 1 hA zero_le_one hc hVanish2
    rw [one_pow, mul_one] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (archimedean_factor_mono w ?_) (volume_nonneg w A))
    exact_mod_cast factorial_linear_le_lift hG _ _ _ _
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l r hA hc hMemRadical
    refine (bilinear_det_bound_explicit pivot ι κ μ τ F w A c l r hA hc hMemRadical).trans
      (mul_le_mul_of_nonneg_right (archimedean_factor_mono w ?_) (sq_nonneg _))
    exact_mod_cast factorial_sq_le_lift hG _ _ _ _
  · intro ι ι' κ κ' μ _ _ _ _ _ _ _ _ F _ w A A' j m hA hA' hl hr
    refine (base_change_bound_explicit pivot ι ι' κ κ' μ F w A A' j m hA hA' hl hr).trans
      (mul_le_mul_of_nonneg_right (archimedean_factor_mono w ?_)
        (mul_nonneg (volume_nonneg w _) (volume_nonneg w _)))
    rw [Fintype.card_sum]
    exact_mod_cast base_change_const_le_lift hG _ _ _ _ _

end ArithmeticCore.V.Main7.stages2
