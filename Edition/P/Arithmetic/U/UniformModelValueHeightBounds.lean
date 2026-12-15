/- Reading edition
Combines denominator clearing, monic root estimates, and polynomial evaluation bounds to
control a common integral multiplier and all complex conjugates of specialized model
values.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements
public import P.Arithmetic.U.UniformArithmeticBoundTransfers

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Height4

namespace ModelHeightBounds3

theorem map_eval_with_parameters2 {γ ι S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (c : γ → ℤ) (x : ι → S)
    (F : MvPolynomial (γ ⊕ ι) ℤ) : φ (evalParameters c x F) = evalParameters c (fun i => φ (x i)) F := by
  simp only [evalParameters, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem eval_with_parameters_rat_cast {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParameters c (fun i => (t i : K)) F = ((evalParameters c t F : ℚ) : K) := by
  have h := map_eval_with_parameters2 (Rat.castHom K) c t F
  simp only [Rat.coe_castHom] at h
  exact h.symm

theorem eval_constraint_rat_cast {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (y : K) :
    evalConstraintExpr c (fun i => (t i : K)) y P = (P.map (evalParameters c t)).eval₂ (Rat.castHom K) y := by
  rw [evalConstraintExpr, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => by simp only [RingHom.comp_apply, Rat.coe_castHom]; exact eval_with_parameters_rat_cast c t F

theorem abs_eval_le_coeff_sum_mul_pow {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℝ) {V : ℝ} (hV : 1 ≤ V) (hx : ∀ i, |x i| ≤ V)
    {g : ℕ} (hg : F.totalDegree ≤ g) :
    |eval₂ (Int.castRingHom ℝ) x F| ≤ (∑ a ∈ F.support, ((F.coeff a).natAbs : ℝ)) * V ^ g := by
  rw [MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  have h1 : |(Int.castRingHom ℝ) (F.coeff a)| = ((F.coeff a).natAbs : ℝ) := by
    simp only [eq_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  calc ∏ i ∈ a.support, |x i ^ a i| ≤ ∏ i ∈ a.support, V ^ a i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = V ^ ∑ i ∈ a.support, a i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ V ^ g := pow_le_pow_right₀ hV hle

theorem clear_mvar_eval_denominators {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℚ) (d : ℕ)
    (hx : ∀ i, ∃ z : ℤ, (d : ℚ) * x i = z) {g : ℕ} (hg : F.totalDegree ≤ g) :
    ∃ z : ℤ, (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F = z := by
  suffices h : (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F ∈ (Int.castRingHom ℚ).range by
    obtain ⟨z, hz⟩ := RingHom.mem_range.1 h
    exact ⟨z, by rw [← hz]; simp⟩
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  have key : (d : ℚ) ^ g * ((Int.castRingHom ℚ) (F.coeff a) * ∏ i ∈ a.support, x i ^ a i) =
      (F.coeff a : ℚ) * (d : ℚ) ^ (g - ∑ i ∈ a.support, a i) * ∏ i ∈ a.support, ((d : ℚ) * x i) ^ a i := by
    rw [Finset.prod_congr rfl fun i _ => mul_pow (d : ℚ) (x i) (a i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    simp only [eq_intCast]
    ring
  rw [key]
  refine Subring.mul_mem _ (Subring.mul_mem _ (RingHom.mem_range.2 ⟨F.coeff a, by simp⟩)
    (Subring.pow_mem _ (RingHom.mem_range.2 ⟨(d : ℤ), by simp⟩) _)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  obtain ⟨z, hz⟩ := hx i
  exact RingHom.mem_range.2 ⟨z, by simp [hz]⟩

theorem is_integral_scaled_monic_root {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) (hP : P.Monic) (D : ℕ)
    (hD : ∀ j < P.natDegree, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (hTheta13 : P.eval₂ (Rat.castHom L) ϑ = 0) : IsIntegral ℤ ((D : L) * ϑ) := by
  have hlift : Polynomial.scaleRoots P (D : ℚ) ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy j P.natDegree with hj | hj | hj
    · obtain ⟨z, hz⟩ := hD j hj
      obtain ⟨m, hm⟩ : ∃ m, P.natDegree - j = m + 1 := ⟨P.natDegree - j - 1, by omega⟩
      refine ⟨z * (D : ℤ) ^ m, ?_⟩
      rw [hm, pow_succ]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← hz]
      ring
    · subst hj
      rw [Polynomial.coeff_natDegree, hP.leadingCoeff]
      exact ⟨1, by simp⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      exact ⟨0, by simp⟩
  obtain ⟨Q, hQ, -, hQ2⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hP)
  refine ⟨Q, hQ2, ?_⟩
  have h1 : algebraMap ℤ L = (Rat.castHom L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  rw [h1, ← Polynomial.eval₂_map, hQ]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := P) (Rat.castHom L) ϑ (D : ℚ)
  rw [hTheta13, mul_zero] at h2
  have h3 : (Rat.castHom L) (D : ℚ) = (D : L) := by simp
  rwa [h3] at h2

theorem is_integral_scaled_poly_eval {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) {b : ℕ}
    (hP : P.natDegree ≤ b) (D : ℕ) (hc : ∀ j, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (hTheta13 : IsIntegral ℤ ((D : L) * ϑ)) : IsIntegral ℤ ((D : L) ^ (b + 1) * P.eval₂ (Rat.castHom L) ϑ) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have hJ6 : j ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hP
  obtain ⟨z, hz⟩ := hc j
  have hz' : (D : L) * (P.coeff j : L) = (z : L) := by
    have := congrArg (fun q : ℚ => (q : L)) hz
    push_cast at this
    exact this
  have key : (D : L) ^ (b + 1) * ((Rat.castHom L) (P.coeff j) * ϑ ^ j) =
      (z : L) * (D : L) ^ (b - j) * ((D : L) * ϑ) ^ j := by
    rw [← hz', mul_pow]
    conv_lhs => rw [show b + 1 = 1 + (b - j) + j by omega, pow_add, pow_add]
    simp only [Rat.coe_castHom]
    ring
  rw [key]
  have hzI : IsIntegral ℤ (z : L) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L z))
  have hDFamily : IsIntegral ℤ (D : L) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (D : ℤ)))
  exact (hzI.mul (hDFamily.pow _)).mul (hTheta13.pow _)

theorem norm_root_le_of_monic_of_coeff_bound (P : Polynomial ℚ) (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < P.natDegree, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ) (hθ : P.eval₂ (Rat.castHom ℂ) θ = 0) :
    ‖θ‖ ≤ M + 1 := by
  have hQ : (P.map (Rat.castHom ℂ)).Monic := hP.map _
  have hRoot5 : (P.map (Rat.castHom ℂ)).IsRoot θ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hθ
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero hRoot5
  have hsup : (Finset.range (P.map (Rat.castHom ℂ)).natDegree).sup (fun j => ‖(P.map (Rat.castHom ℂ)).coeff j‖₊) ≤
      M.toNNReal := by
    refine Finset.sup_le fun j hj => ?_
    rw [hP.natDegree_map, Finset.mem_range] at hj
    rw [Real.le_toNNReal_iff_coe_le hM, coe_nnnorm, Polynomial.coeff_map, Rat.coe_castHom, Complex.norm_ratCast]
    exact hc j hj
  have hb : Polynomial.cauchyBound (P.map (Rat.castHom ℂ)) ≤ M.toNNReal + 1 := by
    unfold Polynomial.cauchyBound
    rw [hQ.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  have h2 := NNReal.coe_lt_coe.2 (h.trans_le hb)
  push_cast [Real.coe_toNNReal _ hM] at h2
  exact h2.le

theorem norm_eval_rat_le_of_coeff_bound (P : Polynomial ℚ) {M R : ℝ} (hR : 1 ≤ R) (hc : ∀ j, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ)
    (hθ : ‖θ‖ ≤ R) : ‖P.eval₂ (Rat.castHom ℂ) θ‖ ≤ (P.natDegree + 1) * (M * R ^ P.natDegree) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have hPointwise : ∀ i ∈ Finset.range (P.natDegree + 1),
      ‖(Rat.castHom ℂ) (P.coeff i) * θ ^ i‖ ≤ M * R ^ P.natDegree := by
    intro i hi
    rw [norm_mul, norm_pow, Rat.coe_castHom, Complex.norm_ratCast]
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hθ i).trans (pow_le_pow_right₀ hR hi'))
      (by positivity) ((abs_nonneg _).trans (hc i))
  refine (Finset.sum_le_sum hPointwise).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem abs_cast_le_exp_of_integer_log_height_le2 {x : ℤ} {J : ℝ} (h : integerLogHeight x ≤ J) : |(x : ℝ)| ≤ Real.exp J := by
  simp only [integerLogHeight] at h
  have hpos : (0 : ℝ) < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 h)

theorem abs_and_den_le_exp_of_log_height_le {q : ℚ} {B : ℝ} (h : Height.logHeight₁ q ≤ B) :
    |(q : ℝ)| ≤ Real.exp B ∧ (q.den : ℝ) ≤ Real.exp B := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le q.den_pos (le_max_right _ _))
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  rw [Nat.cast_max, max_le_iff] at hmax
  refine ⟨le_trans ?_ hmax.1, hmax.2⟩
  rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 q.den_pos)

end ModelHeightBounds3

open ModelHeightBounds3

def modelHeightConstant2 (b : ℕ) : ℕ :=
  (b * b * b + (b + b * b) + b * b * b * b) + (b + ((b + b * b) + (b + b * b + 1) * b) + b * b * b)

theorem model_value_bounds_of_size {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) {k b : ℕ} (hk : 0 < k) (hKindsBound : k ≤ b)
    (hsb : s ≤ b) (hdl : Bounded2 b 𝓜.dl) (hW : BoundedCoeffPoly b 𝓜.W) (heAux : ∀ f, BoundedCoeffPoly b (𝓜.el f))
    {J : ℝ} {κ : γ → ℤ} {t : Fin s → ℚ} {L : Type} [Field L] [NumberField L] {ϑ : L} (hIndexJ : 1 ≤ J)
    (hκ : ∀ g, integerLogHeight (κ g) ≤ J) (ht : ∀ i, Height.logHeight₁ (t i) ≤ k * J) (hIsUnit : evalParameters κ t 𝓜.dl ≠ 0)
    (hTheta13 : evalConstraintExpr κ (fun i => (t i : L)) ϑ 𝓜.W = 0) :
    ∃ v : ℤ, v ≠ 0 ∧ integerLogHeight v ≤ modelHeightConstant2 b * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (modelHeightConstant2 b * J) := by
  have hTwoLeE : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have hEBound : 1 ≤ Real.exp J := by linarith
  have hKappaBound14 : ∀ g, |((κ g : ℤ) : ℝ)| ≤ Real.exp J ^ b := fun g =>
    (abs_cast_le_exp_of_integer_log_height_le2 (hκ g)).trans (le_self_pow₀ hEBound (by omega))
  have htBound5 : ∀ i, |((t i : ℚ) : ℝ)| ≤ Real.exp J ^ b ∧ ((t i).den : ℝ) ≤ Real.exp J ^ k := by
    intro i
    have h := abs_and_den_le_exp_of_log_height_le (ht i)
    rw [Real.exp_nat_mul] at h
    exact ⟨h.1.trans (pow_le_pow_right₀ hEBound hKindsBound), h.2⟩
  have hx : ∀ v, |Sum.elim (fun g => ((κ g : ℤ) : ℝ)) (fun i => ((t i : ℚ) : ℝ)) v| ≤ Real.exp J ^ b := by
    rintro (g | i)
    · exact hKappaBound14 g
    · exact (htBound5 i).1
  have hBounded3 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, Bounded2 b F →
      |((evalParameters κ t F : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := by
    intro F hF
    rw [← eval_with_parameters_rat_cast]
    simp only [evalParameters, coe_eval₂Hom]
    refine (abs_eval_le_coeff_sum_mul_pow F _ (one_le_pow₀ hEBound) hx hF.1).trans ?_
    rw [pow_add, ← pow_mul]
    gcongr
    have h2 : ((∑ a ∈ F.support, (F.coeff a).natAbs : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 hF.2
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hTwoLeE b)
  set boxTensor : ℕ := ∏ i, (t i).den with hProdEq17
  have hNPos11 : boxTensor ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t i).den_nz
  have hNBound2 : (boxTensor : ℝ) ≤ Real.exp J ^ (b * b) := by
    rw [hProdEq17, Nat.cast_prod]
    calc ∏ i, ((t i).den : ℝ) ≤ ∏ _i : Fin s, Real.exp J ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (htBound5 i).2
      _ = Real.exp J ^ (k * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ Real.exp J ^ (b * b) := pow_le_pow_right₀ hEBound (Nat.mul_le_mul hKindsBound hsb)
  have hxq : ∀ v, ∃ z : ℤ, (boxTensor : ℚ) * Sum.elim (fun g => ((κ g : ℤ) : ℚ)) t v = z := by
    rintro (g | i)
    · exact ⟨boxTensor * κ g, by push_cast; rfl⟩
    · obtain ⟨r, hr⟩ : (t i).den ∣ boxTensor := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨r * (t i).num, ?_⟩
      simp only [Sum.elim_inr]
      rw [hr]
      push_cast
      rw [← Rat.mul_den_eq_num (t i)]
      ring
  have hInitial6 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, F.totalDegree ≤ b →
      ∃ z : ℤ, ((boxTensor ^ b : ℕ) : ℚ) * evalParameters κ t F = z := by
    intro F hF
    obtain ⟨z, hz⟩ := clear_mvar_eval_denominators F _ boxTensor hxq hF
    exact ⟨z, by push_cast; simpa [evalParameters] using hz⟩
  have hD : ((boxTensor ^ b : ℕ) : ℝ) ≤ Real.exp J ^ (b * b * b) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNBound2 b
  obtain ⟨z, hz⟩ := hInitial6 𝓜.dl hdl.1
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    have hD0 : ((boxTensor ^ b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hNPos11)
    exact mul_ne_zero hD0 hIsUnit (by simpa using hz)
  have hzStep : (z : ℝ) = ((boxTensor ^ b : ℕ) : ℝ) * ((evalParameters κ t 𝓜.dl : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢
    linarith
  have hLt : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hZNeZero
  have hzb : |(z : ℝ)| ≤ Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b) := by
    rw [hzStep, abs_mul, Nat.abs_cast]
    exact mul_le_mul hD (hBounded3 _ hdl) (abs_nonneg _) (by positivity)
  have hMonic16 : (𝓜.W.map (evalParameters κ t)).Monic := 𝓜.monic.1.map _
  have hThetaAux9 : (𝓜.W.map (evalParameters κ t)).eval₂ (Rat.castHom L) ϑ = 0 := by rw [← eval_constraint_rat_cast]; exact hTheta13
  have hCoeffBound : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), BoundedCoeffPoly b P → ∀ j,
      |(((P.map (evalParameters κ t)).coeff j : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact hBounded3 _ (hP.2 j)
  have hCoeffTransfer : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), BoundedCoeffPoly b P → ∀ j,
      ∃ z : ℤ, ((boxTensor ^ b : ℕ) : ℚ) * (P.map (evalParameters κ t)).coeff j = z := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact hInitial6 _ (hP.2 j).1
  have hScaledThetaIntegral : IsIntegral ℤ (((boxTensor ^ b : ℕ) : L) * ϑ) :=
    is_integral_scaled_monic_root _ hMonic16 _ (fun j _ => hCoeffTransfer _ hW j) ϑ hThetaAux9
  have hDenNeZero6 : ((evalParameters κ t 𝓜.dl : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hIsUnit
  have hVal2 : ∀ a, 𝓜.val κ t ϑ a =
      ((𝓜.el a).map (evalParameters κ t)).eval₂ (Rat.castHom L) ϑ / ((evalParameters κ t 𝓜.dl : ℚ) : L) := fun a => by
    simp only [ImportedModel.val]
    rw [eval_constraint_rat_cast, eval_with_parameters_rat_cast]
  set v : ℤ := z * ((boxTensor ^ b : ℕ) : ℤ) ^ b with hvDef2
  have hNz2 : v ≠ 0 := mul_ne_zero hZNeZero (pow_ne_zero _ (by exact_mod_cast pow_ne_zero _ hNPos11))
  have hvb : |(v : ℝ)| ≤ Real.exp J ^ modelHeightConstant2 b := by
    rw [hvDef2]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (boxTensor : ℝ) ^ b)]
    have hD' : ((boxTensor : ℝ) ^ b) ≤ Real.exp J ^ (b * b * b) := by exact_mod_cast hD
    calc |(z : ℝ)| * ((boxTensor : ℝ) ^ b) ^ b ≤
          (Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b)) * (Real.exp J ^ (b * b * b)) ^ b := by
          gcongr
      _ = Real.exp J ^ (b * b * b + (b + b * b) + b * b * b * b) := by ring
      _ ≤ Real.exp J ^ modelHeightConstant2 b := pow_le_pow_right₀ hEBound (by unfold modelHeightConstant2; exact Nat.le_add_right _ _)
  refine ⟨v, hNz2, ?_, fun a => ⟨?_, fun τ => ?_⟩⟩
  ·
    simp only [integerLogHeight]
    have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hNz2
    rw [max_eq_right h1]
    calc Real.log |(v : ℝ)| ≤ Real.log (Real.exp J ^ modelHeightConstant2 b) := Real.log_le_log (by linarith) hvb
      _ = modelHeightConstant2 b * J := by rw [Real.log_pow, Real.log_exp]
  ·
    have heq : (v : L) * 𝓜.val κ t ϑ a =
        ((boxTensor ^ b : ℕ) : L) ^ (b + 1) * ((𝓜.el a).map (evalParameters κ t)).eval₂ (Rat.castHom L) ϑ := by
      have hLevel : (z : L) = ((boxTensor ^ b : ℕ) : L) * ((evalParameters κ t 𝓜.dl : ℚ) : L) := by
        have := congrArg (fun q : ℚ => (q : L)) hz
        push_cast at this ⊢
        exact this.symm
      rw [hVal2, hvDef2]
      push_cast
      push_cast at hLevel
      rw [hLevel]
      field_simp
      ring
    rw [heq]
    exact is_integral_scaled_poly_eval _ ((Polynomial.natDegree_map_le).trans (heAux a).1) _ (hCoeffTransfer _ (heAux a)) ϑ hScaledThetaIntegral
  ·
    have hτ : τ.comp (Rat.castHom L) = Rat.castHom ℂ := RingHom.ext_rat _ _
    have hθ : (𝓜.W.map (evalParameters κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ) = 0 := by
      have := congrArg τ hThetaAux9
      rw [Polynomial.hom_eval₂, map_zero, hτ] at this
      exact this
    have hM : (0 : ℝ) ≤ Real.exp J ^ (b + b * b) := by positivity
    have hM1 : (1 : ℝ) ≤ Real.exp J ^ (b + b * b) := one_le_pow₀ hEBound
    have hNormEstimate := norm_root_le_of_monic_of_coeff_bound _ hMonic16 hM (fun j _ => hCoeffBound _ hW j) (τ ϑ) hθ
    have hR : Real.exp J ^ (b + b * b) + 1 ≤ Real.exp J ^ (b + b * b + 1) := by
      rw [pow_succ]
      nlinarith
    have hdeg : ((𝓜.el a).map (evalParameters κ t)).natDegree ≤ b := (Polynomial.natDegree_map_le).trans (heAux a).1
    have hEvalBound10 := norm_eval_rat_le_of_coeff_bound ((𝓜.el a).map (evalParameters κ t)) (by linarith) (hCoeffBound _ (heAux a)) (τ ϑ) hNormEstimate
    have hb1 : ((b : ℝ) + 1) ≤ Real.exp J ^ b := by
      have h2b : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self
      push_cast at h2b
      exact h2b.trans (pow_le_pow_left₀ (by norm_num) hTwoLeE b)
    set encodedChartWitness : ℝ := Real.exp J ^ b * (Real.exp J ^ (b + b * b) * (Real.exp J ^ (b + b * b + 1)) ^ b) with hExpPow3
    have hPb : ‖((𝓜.el a).map (evalParameters κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ encodedChartWitness := by
      refine hEvalBound10.trans ?_
      have hBasicBound : (((𝓜.el a).map (evalParameters κ t)).natDegree : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (((𝓜.el a).map (evalParameters κ t)).natDegree : ℝ) ≤ b := by exact_mod_cast hdeg
        linarith
      have hRltP : (Real.exp J ^ (b + b * b) + 1) ^ ((𝓜.el a).map (evalParameters κ t)).natDegree ≤
          (Real.exp J ^ (b + b * b + 1)) ^ b :=
        (pow_le_pow_right₀ (by linarith) hdeg).trans (pow_le_pow_left₀ (by positivity) hR b)
      rw [hExpPow3]
      gcongr
      exact hBasicBound.trans hb1
    have hDenNorm : ‖(((evalParameters κ t 𝓜.dl : ℚ) : ℂ))‖ = |((evalParameters κ t 𝓜.dl : ℚ) : ℝ)| := Complex.norm_ratCast _
    have hDenAbsPos : 0 < |((evalParameters κ t 𝓜.dl : ℚ) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hIsUnit)
    have hAbsZ : |(z : ℝ)| = ((boxTensor ^ b : ℕ) : ℝ) * |((evalParameters κ t 𝓜.dl : ℚ) : ℝ)| := by
      rw [hzStep, abs_mul, Nat.abs_cast]
    rw [hVal2, map_div₀, Polynomial.hom_eval₂, hτ, map_ratCast, norm_div, hDenNorm, div_le_iff₀ hDenAbsPos,
      Real.exp_nat_mul]
    have hWitnessNonneg : 0 ≤ encodedChartWitness := by positivity
    calc ‖((𝓜.el a).map (evalParameters κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ encodedChartWitness := hPb
      _ ≤ encodedChartWitness * |(z : ℝ)| := le_mul_of_one_le_right hWitnessNonneg hLt
      _ = (encodedChartWitness * ((boxTensor ^ b : ℕ) : ℝ)) * |((evalParameters κ t 𝓜.dl : ℚ) : ℝ)| := by rw [hAbsZ]; ring
      _ ≤ Real.exp J ^ modelHeightConstant2 b * |((evalParameters κ t 𝓜.dl : ℚ) : ℝ)| := by
        gcongr
        calc encodedChartWitness * ((boxTensor ^ b : ℕ) : ℝ) ≤ encodedChartWitness * Real.exp J ^ (b * b * b) := by gcongr
          _ = Real.exp J ^ (b + ((b + b * b) + (b + b * b + 1) * b) + b * b                * b) := by rw [hExpPow3]; ring
          _ ≤ Real.exp J ^ modelHeightConstant2 b := pow_le_pow_right₀ hEBound (by unfold               modelHeightConstant2; exact Nat.le_add_left _ _)

theorem model_value_denominator_and_height_bound : ModelValueDenominatorAndHeightBound := by
  intro γ Φ B _ _ s 𝓜 k hk
  obtain ⟨b, hsk, hdl, hW, heAux⟩ := ((Filter.eventually_ge_atTop (s + k)).and ((eventually_bounded7 𝓜.dl).and
    ((eventually_bounded_univariate 𝓜.W).and (Filter.eventually_all.2 fun f => eventually_bounded_univariate (𝓜.el f))))).exists
  refine ⟨modelHeightConstant2 b, 1, fun J κ t L _ _ ϑ hIndexJ hκ _ ht hIsUnit hTheta13 => ?_⟩
  exact model_value_bounds_of_size 𝓜 hk (by omega) (by omega) hdl hW heAux (by exact_mod_cast hIndexJ) hκ ht hIsUnit hTheta13

end ArithmeticCore.UniformSelection.Approximation3
