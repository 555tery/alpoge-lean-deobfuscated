/- Reading edition
Uses integral coordinate and polynomial height bounds to obtain a sufficiently large prime
avoiding the prescribed product and satisfying integer null vanishing with shifted
weights.
-/

import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

private theorem integer_log_height_zero : ArithmeticCore.integerLogHeight 0 = 0 := by simp [ArithmeticCore.integerLogHeight]

private theorem integer_log_height_mul_le (x y : ℤ) : ArithmeticCore.integerLogHeight (x * y) ≤
    ArithmeticCore.integerLogHeight x + ArithmeticCore.integerLogHeight y := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem integer_log_height_mono_abs {x y : ℤ} (h : |x| ≤ |y|) : ArithmeticCore.integerLogHeight x ≤
    ArithmeticCore.integerLogHeight y := by
  unfold ArithmeticCore.integerLogHeight
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem integer_log_height_pow_le (x : ℤ) (n : ℕ) : ArithmeticCore.integerLogHeight (x ^ n) ≤ n *
    ArithmeticCore.integerLogHeight x := by
  induction n with
  | zero => simp [ArithmeticCore.integerLogHeight]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [integer_log_height_mul_le (x ^ n) x]

private theorem integer_log_height_abs (x : ℤ) : ArithmeticCore.integerLogHeight |x| =
    ArithmeticCore.integerLogHeight x := by simp [ArithmeticCore.integerLogHeight]

private theorem integer_log_height_sign_mul (b : Prop) [Decidable b] (x : ℤ) :
    ArithmeticCore.integerLogHeight ((if b then 1 else -1) * x) = ArithmeticCore.integerLogHeight x := by
  split_ifs <;> simp [ArithmeticCore.integerLogHeight]

private theorem one_le_lD2 (F : Type) [Field F] [NumberField F] : 1 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
  linarith [Real.log_nonneg h]

private theorem transfer_bound_inequalities {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * coordinateHeightFactor d ≤ transferBound k ∧
      relationHeightFactor d k + 1 ≤ transferBound k ∧
      normHeightFactor d ≤ transferBound k ∧
      20 * d * coordinateHeightFactor d ≤ transferBound k ∧
      2 * k + 2 ≤ transferBound k ∧
      coordinateHeightFactor d ≤ transferBound k := by
  have hP : coordinateHeightFactor d ≤ coordinateHeightFactor k := by
    unfold coordinateHeightFactor; gcongr
  have hN : normHeightFactor d ≤ normHeightFactor k := by unfold normHeightFactor; gcongr
  have hB : relationHeightFactor d k ≤ relationHeightFactor k k := by
    unfold relationHeightFactor; gcongr
  have h1 : 0 < coordinateHeightFactor k := by unfold coordinateHeightFactor; positivity
  have hS : relationHeightFactor k k + normHeightFactor k + coordinateHeightFactor k ≤
      transferBound k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * coordinateHeightFactor d ≤ transferBound k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * coordinateHeightFactor d ≤ 20 * k ^ 2 * coordinateHeightFactor d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ transferBound k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem int_cast_eval_eq_eval_map {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem eval_aeval_eq_eval {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem eval_scaled_polynomial {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (homogenizeAt Δ e P) = Δ ^ e * eval x P := by
  unfold homogenizeAt
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hSumLe : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hSumLe]
  rw [this]
  ring

private theorem norm_int_cast_eq_pow_finrank {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem exists_prime_integer_null_vanishing (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : IntegralCoordinateData F d θ f Δ co) (hdk : d ≤ k) (hnPos3 : 0 < n) (hnk : n ≤ k)
    (hTotalDegLe3 : Nf.totalDegree ≤ d) (hNfCoeffHeight : ∀ a, ArithmeticCore.integerLogHeight (Nf.coeff a) ≤ normHeightFactor d *
        ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)
    (hEvalNorm2 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hDegLe12 : ∀ q, (ρ' q).totalDegree ≤ k)
    (hRhoCoeffHeight : ∀ q a, ArithmeticCore.integerLogHeight ((ρ' q).coeff a) ≤
      J / (((Q + 1) * transferBound k : ℕ) : ℝ) + relationHeightFactor d k *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)
    (hRhoEq : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenizeAt (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : ArithmeticCore.PrimeSelectionBound (ι × Fin d) (κ × Fin d) Unit n s (transferBound k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (hIndexJ : (((Q + 1) * transferBound k : ℕ) : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * transferBound k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (hLogHeightLe2 : ArithmeticCore.integerLogHeight M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ transferBound k < p ∧
      IntegerNullVanishing p n s (transferBound k) ρ' (fun q => τ q.1 + weightIncrement k)
        (fun j => γ j + weightIncrement k * k) (signedNormPolynomial co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hData2, hrel, hPrimeProp, hPrimeBound, hDivides, hpe⟩ := transfer_bound_inequalities hdk
  set B := transferBound k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := one_le_lD2 F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have hLDLe : ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have hBxNonneg : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have hQMulLe : (Q : ℝ) * (B * x) ≤ J := by linarith
  have hBxLe : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg hBxNonneg]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) hLDLe (by linarith) (by positivity)
  have hJNonneg : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans hQMulLe
  have hws : weightIncrement k * (20 * k ^ 2) = 1 := by unfold weightIncrement; field_simp
  have hNonneg : 0 ≤ weightIncrement k := by unfold weightIncrement; positivity
  have hLeTwentieth : weightIncrement k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have hHeightLe : ArithmeticCore.integerLogHeight (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have hkJLe : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) hJNonneg
    linarith [integer_log_height_mul_le M Δ, hT.deltaHeight]
  have hEvalEq : ∀ j, eval z' (signedNormPolynomial co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have hEvalNorm : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [hEvalNorm2, ← hT.mul_eq_sum_proj_mul, map_mul, norm_int_cast_eq_pow_finrank, hT.finrank_eq]
    rw [signedNormPolynomial, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [hEvalNorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => signedNormPolynomial co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + weightIncrement k) (fun j => γ j + weightIncrement k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) hHeightLe
  ·
    intro q
    have h1 : (coordinateHeightFactor d : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ weightIncrement k * J := by
      have := hc _ hData2
      push_cast at this
      have e : (coordinateHeightFactor d : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F =
          weightIncrement k * (20 * k ^ 2 * coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) := by
        linear_combination (-(coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans hBxLe) hNonneg
    exact ⟨by linarith [hT.power_basis_coordinate_height_le (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(hDegLe12 q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (relationHeightFactor d k : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ relationHeightFactor d k *
        x := by
        gcongr
      have h2 : ((relationHeightFactor d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [hRhoCoeffHeight q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (hRhoEq i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.mul_eq_sum_proj_mul, mul_comm]
      rw [eval_aeval_eq_eval, hl, eval_scaled_polynomial _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, int_cast_eval_eq_eval_map, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, hUSecond, hUThird, hUFourth⟩ := hu j hj
    have hNormNe : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, integer_log_height_zero, zero_div, mul_zero] at hUFourth
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have hHeightMono : ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ ArithmeticCore.integerLogHeight
        (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply integer_log_height_mono_abs
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have hHeightQuarter : ArithmeticCore.integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * ArithmeticCore.integerLogHeight Δ ≤ d * (coordinateHeightFactor d *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) := by
        gcongr; exact hT.deltaHeight
      have e2 := hc _ hPrimeBound
      push_cast at e2
      linarith [integer_log_height_mul_le (Δ ^ d) (Algebra.norm ℤ (z (u j))), integer_log_height_pow_le Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold signedNormPolynomial
      rw [coeff_C_mul, integer_log_height_sign_mul]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : ArithmeticCore.integerLogHeight ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ normHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact hNfCoeffHeight b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, integer_log_height_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ hPrimeProp)
    · rw [hEvalEq]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) hNormNe)
    · rw [hEvalEq, integer_log_height_abs]
      exact hHeightQuarter
    · rw [Fintype.sum_unique, hEvalEq, integer_log_height_abs]
      have e1 : weightIncrement k * k = 1 / 20 * (1 / k) := by unfold weightIncrement; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have hHalfEq : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (ArithmeticCore.integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end ArithBounds.IntegralCoordinateTransfer
