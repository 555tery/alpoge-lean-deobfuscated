/- Reading edition
Defines a logarithmic determinant defect and combines local estimates with a number field
height decomposition to bound prime sums and archimedean contributions.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.LocalDeterminantDefects
open NumberField IsDedekindDomain Module Height Real
section
variable {K : Type} [Field K] {r : ℕ}
def logDetDefect (u : AbsoluteValue K ℝ) (B : Matrix (Fin r) (Fin r) K) : ℝ := ∑ i, log (⨆ j, u (B i j)) - log (u B.det)
theorem row_ne_zero_of_det_ne_zero {B : Matrix (Fin r) (Fin r) K} (h : B.det ≠ 0) (i : Fin r) : B i ≠ 0 := fun e =>
  h (Matrix.det_eq_zero_of_row_eq_zero i (congrFun e))
theorem row_abs_sup_pos_of_det_ne_zero (u : AbsoluteValue K ℝ) {B : Matrix (Fin r) (Fin r) K} (h : B.det ≠ 0) (i : Fin r) : 0 < ⨆ j, u (B i j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (row_ne_zero_of_det_ne_zero h i)
  exact (u.pos hj).trans_le (le_ciSup (f := fun j => u (B i j)) (Set.finite_range _).bddAbove j)
theorem term (u : AbsoluteValue K ℝ) (B : Matrix (Fin r) (Fin r) K) (σ : Equiv.Perm (Fin r)) :
    u (Equiv.Perm.sign σ • ∏ i, B.transpose (σ i) i) ≤ ∏ i, ⨆ j, u (B i j) := by
  rw [u.map_units_int_smul, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => u.nonneg _) fun i _ => le_ciSup (f := fun j => u (B i j)) (Set.finite_range _).bddAbove (σ i)
theorem neg_log_le_defect_of_det_bound (u : AbsoluteValue K ℝ) {B : Matrix (Fin r) (Fin r) K} (h : B.det ≠ 0) {c : ℝ} (hc : 0 < c)
    (e : u B.det ≤ c * ∏ i, ⨆ j, u (B i j)) : -log c ≤ logDetDefect u B := by
  have := log_le_log (u.pos h) e
  rw [log_mul hc.ne' (Finset.prod_pos fun i _ => row_abs_sup_pos_of_det_ne_zero u h i).ne', log_prod fun i _ => (row_abs_sup_pos_of_det_ne_zero u h i).ne'] at this
  unfold logDetDefect
  linarith
theorem defect_nonneg_of_nonarchimedean {u : AbsoluteValue K ℝ} (n : IsNonarchimedean u) {B : Matrix (Fin r) (Fin r) K} (h : B.det ≠ 0) : 0 ≤ logDetDefect u B := by
  have := neg_log_le_defect_of_det_bound u h one_pos (by
    rw [← Matrix.det_transpose, Matrix.det_apply, one_mul]
    obtain ⟨σ, -, e⟩ := n.finset_image_add_of_nonempty (fun σ : Equiv.Perm (Fin r) => Equiv.Perm.sign σ • ∏ i, B.transpose (σ i) i) Finset.univ_nonempty
    exact e.trans (term u B σ))
  rwa [log_one, neg_zero] at this
theorem neg_rank_log_rank_le_defect (u : AbsoluteValue K ℝ) {B : Matrix (Fin r) (Fin r) K} (h : B.det ≠ 0) : -(r * log r) ≤ logDetDefect u B := by
  have f : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  refine le_trans (neg_le_neg ?_) (neg_log_le_defect_of_det_bound u h f ?_)
  · rw [← log_pow]
    exact log_le_log f (by exact_mod_cast r.factorial_le_pow)
  · rw [← Matrix.det_transpose, Matrix.det_apply]
    refine (u.sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => term u B σ).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
theorem defect_diagonal_mul (u : AbsoluteValue K ℝ) {B : Matrix (Fin r) (Fin r) K} {c : Fin r → K} (h : (Matrix.diagonal c * B).det ≠ 0) :
    logDetDefect u (Matrix.diagonal c * B) = logDetDefect u B := by
  rw [Matrix.det_mul, Matrix.det_diagonal] at h
  have c0 : ∀ i, u (c i) ≠ 0 := fun i => u.ne_zero (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) i (Finset.mem_univ i))
  have prodB := right_ne_zero_of_mul h
  have e : ∀ i, log (⨆ j, u ((Matrix.diagonal c * B) i j)) = log (u (c i)) + log (⨆ j, u (B i j)) := fun i => by
    rw [← log_mul (c0 i) (row_abs_sup_pos_of_det_ne_zero u prodB i).ne', mul_iSup_of_nonneg (u.nonneg _)]
    simp only [Matrix.diagonal_mul, map_mul]
  unfold logDetDefect
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod,
    log_mul (Finset.prod_ne_zero_iff.2 fun i _ => c0 i) (u.ne_zero prodB), log_prod fun i _ => c0 i]
  ring
theorem defect_le_of_abs_value_pow {u w : AbsoluteValue K ℝ} {θ : ℝ} (t0 : 0 < θ) (e : ∀ x, w x ^ θ = u x) {B : Matrix (Fin r) (Fin r) K} (h : B.det ≠ 0) :
    logDetDefect u B ≤ θ * logDetDefect w B := by
  unfold logDetDefect
  rw [mul_sub, Finset.mul_sum, ← e B.det, log_rpow (w.pos h)]
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ => ?_) _
  rw [← log_rpow (row_abs_sup_pos_of_det_ne_zero w h i)]
  refine log_le_log (row_abs_sup_pos_of_det_ne_zero u h i) (Real.iSup_le (fun j => ?_) (rpow_nonneg (row_abs_sup_pos_of_det_ne_zero w h i).le _))
  rw [← e]
  exact rpow_le_rpow (w.nonneg _) (le_ciSup (f := fun j => w (B i j)) (Set.finite_range _).bddAbove j) t0.le
theorem defect_map {L : Type} [Field L] (f : K →+* L) (u : AbsoluteValue L ℝ) (B : Matrix (Fin r) (Fin r) K) :
    logDetDefect u (B.map f) = logDetDefect (u.comp f.injective) B := by
  unfold logDetDefect
  rw [← RingHom.mapMatrix_apply, ← f.map_det]
  rfl
def IntegralNonarchimedeanBound (K : Type) [Field K] : Prop := ∀ u : AbsoluteValue K ℝ, IsNonarchimedean u → ∀ z : K, IsIntegral ℤ z → u z ≤ 1
theorem prime_dvd_of_abs_values_lt_one (hI : IntegralNonarchimedeanBound K) {u : AbsoluteValue K ℝ} (n : IsNonarchimedean u) {p q : ℕ} (hp : p.Prime) (h : u p < 1) (h' : u q < 1) : p ∣ q := by
  by_contra d
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 d)
  have e' : (a : K) * p + b * q = 1 := by exact_mod_cast congrArg (Int.cast (R := K)) e
  have := n (a * p) (b * q)
  rw [e', u.map_one, map_mul, map_mul] at this
  have z : ∀ a : ℤ, u a ≤ 1 := fun a => hI u n _ (isIntegral_algebraMap (R := ℤ) (x := a))
  exact this.not_gt (max_lt ((mul_le_of_le_one_left (u.nonneg _) (z a)).trans_lt h) ((mul_le_of_le_one_left (u.nonneg _) (z b)).trans_lt h'))
end
variable {F : Type} [Field F] [NumberField F]
theorem exists_finite_place_of_normalized_abs (hI : IntegralNonarchimedeanBound F) {v : AbsoluteValue F ℝ} {p : ℕ} (hp : p.Prime) (n : IsNonarchimedean v) (hWitness : v p = (p : ℝ)⁻¹) :
    ∃ (w : FinitePlace F) (θ : ℝ), 0 < θ ∧ θ ≤ 1 ∧ (∀ x, w.1 x ^ θ = v x) ∧ w.1 p < 1 ∧ (∀ x, w.1 x < 1 → w.1 x ≤ (p : ℝ)⁻¹) ∧
      ∃ ϖ ≠ 0, w.1 ϖ < 1 ∧ ∀ z ≠ 0, ∃ k : ℤ, w.1 z = w.1 ϖ ^ k := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have vp : v p < 1 := hWitness ▸ inv_lt_one_of_one_lt₀ p1
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have le : ∀ x : 𝓞 F, v (algebraMap _ F x) ≤ 1 := fun x => hI v n _ x.isIntegral_coe
  let I : Ideal (𝓞 F) :=
    { carrier := {x | v (algebraMap _ F x) < 1}
      add_mem' := fun {a b} h h' => by
        show v _ < 1
        rw [map_add]
        exact (n _ _).trans_lt (max_lt h h')
      zero_mem' := by
        show v _ < 1
        rw [map_zero, map_zero]
        exact one_pos
      smul_mem' := fun a b h => by
        show v _ < 1
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) (le a)).trans_lt h }
  have mem : ∀ x, x ∈ I ↔ v (algebraMap _ F x) < 1 := fun _ => Iff.rfl
  have hFactorPos2 : (p : 𝓞 F) ∈ I := by rwa [mem, map_natCast]
  have pr : I.IsPrime := ⟨(Ideal.ne_top_iff_one I).2 (by rw [mem, map_one, v.map_one]; exact lt_irrefl _), fun {a b} h => by
    rw [mem, map_mul, map_mul] at h
    by_contra g
    rw [not_or, mem, mem, not_lt, not_lt] at g
    exact h.not_ge (one_le_mul_of_one_le_of_one_le g.1 g.2)⟩
  have tailIndices : I ≠ ⊥ := fun e => hp.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (e ▸ hFactorPos2)))
  let P : HeightOneSpectrum (𝓞 F) := ⟨I, pr, tailIndices⟩
  obtain ⟨w, hw⟩ : ∃ w : FinitePlace F, ∀ x, w.1 x = ‖FinitePlace.embedding P x‖ := ⟨FinitePlace.mk P, FinitePlace.mk_apply P⟩
  have N : (p : ℝ) ≤ Ideal.absNorm I := by
    have := (mem _).1 (Ideal.absNorm_mem I)
    rw [map_natCast] at this
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 tailIndices)) (prime_dvd_of_abs_values_lt_one hI n hp vp this)
  have hNPos4 := p1.trans_le N
  have val : ∀ x (k : ℤ), P.valuation F x = WithZero.exp k → w.1 x = (Ideal.absNorm I : ℝ) ^ k := fun x k e => by
    rw [hw, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def, e]
    show ((WithZeroMulInt.toNNReal _ ((Multiplicative.ofAdd k : Multiplicative ℤ) : WithZero _) : NNReal) : ℝ) = _
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  have evalCoeffs : ∀ x ≠ 0, ∃ k : ℤ, w.1 x = (Ideal.absNorm I : ℝ) ^ k := fun x h =>
    ⟨_, val x _ (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)).symm⟩
  have hValGap : ∀ x, w.1 x < 1 → w.1 x ≤ (p : ℝ)⁻¹ := fun x h => by
    by_cases z : x = 0
    · rw [z, map_zero]
      positivity
    · obtain ⟨k, e⟩ := evalCoeffs x z
      rw [e, zpow_lt_one_iff_right₀ hNPos4] at h
      refine (e.trans_le (zpow_le_zpow_right₀ hNPos4.le (show k ≤ -1 by omega))).trans ?_
      rw [zpow_neg_one]
      exact inv_anti₀ (one_pos.trans p1) N
  have hWidthBound : ∀ x : 𝓞 F, w.1 (algebraMap _ F x) = 1 ↔ x ∉ I := fun x => by rw [hw, FinitePlace.norm_eq_one_iff_notMem]
  have wl : ∀ x : 𝓞 F, w.1 (algebraMap _ F x) ≤ 1 := fun x => by rw [hw]; exact FinitePlace.norm_le_one F P x
  have wp : w.1 p < 1 := by
    have := (wl p).lt_of_ne fun e => (hWidthBound p).1 e hFactorPos2
    rwa [map_natCast] at this
  obtain ⟨θ, t0, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 (AbsoluteValue.isEquiv_of_lt_one_imp (v := w.1) (w := v) ⟨p, p0, wp.ne⟩ fun x h => by
    obtain ⟨a, ⟨d, hd⟩, e | e⟩ := P.exists_primeCompl_mul_eq_or_mul_eq x
    · have a1 : a ∈ I := by
        by_contra g
        rw [← hWidthBound, ← e, map_mul, (hWidthBound d).2 hd, mul_one] at g
        exact h.ne g
      rw [mem, ← e, map_mul] at a1
      exact (le_mul_of_one_le_right (v.nonneg _) (not_lt.1 hd)).trans_lt a1
    · have := (hWidthBound d).2 hd
      rw [← e, map_mul] at this
      exact absurd this ((mul_le_of_le_one_right (w.1.nonneg _) (wl a)).trans_lt h).ne)
  replace e := congrFun e
  obtain ⟨ϖ, hϖ⟩ := P.valuation_exists_uniformizer F
  have hVarpiVal2 := val ϖ _ hϖ
  refine ⟨w, θ, t0, not_lt.1 fun g => ?_, e, wp, hValGap, ϖ, fun z => ?_, ?_, fun z h => ?_⟩
  · have := rpow_lt_rpow_of_exponent_gt (w.1.pos p0) wp g
    rw [rpow_one, e, hWitness] at this
    exact this.not_ge (hValGap _ wp)
  · rw [z, map_zero] at hVarpiVal2
    exact (zpow_pos (one_pos.trans hNPos4) _).ne hVarpiVal2
  · rw [hVarpiVal2, zpow_lt_one_iff_right₀ hNPos4]
    omega
  · obtain ⟨k, e⟩ := evalCoeffs z h
    exact ⟨-k, by rw [e, hVarpiVal2, ← zpow_mul, neg_mul_neg, one_mul]⟩
def HasPlaceSum (Φ : AbsoluteValue F ℝ → ℝ) (H : ℝ) : Prop := (Function.support fun w : FinitePlace F => Φ w.1).Finite ∧
  H = ∑ v : InfinitePlace F, v.mult * Φ v.1 + ∑ᶠ w : FinitePlace F, Φ w.1
theorem HasPlaceSum.sub2 {Φ Ψ : AbsoluteValue F ℝ → ℝ} {H H' : ℝ} (h : HasPlaceSum Φ H) (h' : HasPlaceSum Ψ H') : HasPlaceSum (fun u => Φ u - Ψ u) (H - H') := by
  refine ⟨(h.1.union h'.1).subset (Function.support_sub _ _), ?_⟩
  rw [finsum_sub_distrib h.1 h'.1, h.2, h'.2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
theorem HasPlaceSum.zero10 : HasPlaceSum (fun _ : AbsoluteValue F ℝ => 0) 0 := ⟨by simp, by simp⟩
theorem HasPlaceSum.add {Φ Ψ : AbsoluteValue F ℝ → ℝ} {H H' : ℝ} (h : HasPlaceSum Φ H) (h' : HasPlaceSum Ψ H') : HasPlaceSum (fun u => Φ u + Ψ u) (H + H') := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub2 (HasPlaceSum.zero10.sub2 h')
theorem HasPlaceSum.finset_sum {ι : Type} (s : Finset ι) {Φ : ι → AbsoluteValue F ℝ → ℝ} {H : ι → ℝ} (h : ∀ i, HasPlaceSum (Φ i) (H i)) :
    HasPlaceSum (fun u => ∑ i ∈ s, Φ i u) (∑ i ∈ s, H i) := by
  induction s using Finset.cons_induction with
  | empty => exact HasPlaceSum.zero10
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a).add ih
theorem HasPlaceSum.finite_sum_and_infinite_value_le {Φ : AbsoluteValue F ℝ → ℝ} {H c : ℝ} (h : HasPlaceSum Φ H) (c0 : 0 ≤ c) (h0 : ∀ w : FinitePlace F, 0 ≤ Φ w.1)
    (h1 : ∀ v : InfinitePlace F, -c ≤ Φ v.1) : (∀ s : Finset (FinitePlace F), ∑ w ∈ s, Φ w.1 ≤ H + finrank ℚ F * c) ∧
      ∀ v : InfinitePlace F, Φ v.1 ≤ H + finrank ℚ F * c := by
  classical
  have e : H + finrank ℚ F * c = ∑ v : InfinitePlace F, v.mult * (Φ v.1 + c) + ∑ᶠ w : FinitePlace F, Φ w.1 := by
    rw [h.2, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have a : ∀ v : InfinitePlace F, 0 ≤ Φ v.1 + c := fun v => by linarith [h1 v]
  have b : ∀ v ∈ (Finset.univ : Finset (InfinitePlace F)), 0 ≤ v.mult * (Φ v.1 + c) := fun v _ => mul_nonneg (Nat.cast_nonneg _) (a v)
  rw [e]
  refine ⟨fun s => le_add_of_nonneg_of_le (Finset.sum_nonneg b) ?_, fun v => le_add_of_le_of_nonneg ?_ (finsum_nonneg h0)⟩
  · rw [finsum_eq_sum_of_support_subset (s := s ∪ h.1.toFinset) _ (by simp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w
  · refine le_trans ?_ (Finset.single_le_sum b (Finset.mem_univ v))
    exact (le_add_of_nonneg_right c0).trans (le_mul_of_one_le_left (a v) (by exact_mod_cast v.mult_pos))
def LogHeightPlaceSum (F : Type) [Field F] [NumberField F] : Prop := ∀ (k : ℕ) (x : Fin k → F), x ≠ 0 → HasPlaceSum (fun u => log (⨆ i, u (x i))) (logHeight x)
theorem pairing5 (hL : LogHeightPlaceSum F) {z : F} (h : z ≠ 0) : HasPlaceSum (fun u => log (u z)) 0 := by
  have := hL 1 (z • 1) (smul_ne_zero h one_ne_zero)
  rw [logHeight_smul_eq_logHeight _ h, logHeight_one] at this
  simpa using this
theorem sum_normalized_prime_values_le (hI : IntegralNonarchimedeanBound F) {Φ : AbsoluteValue F ℝ → ℝ} {M : ℝ} (h0 : ∀ w : FinitePlace F, 0 ≤ Φ w.1) (h : ∀ s : Finset (FinitePlace F), ∑ w ∈ s, Φ w.1 ≤ M)
    (hθ : ∀ (u w : AbsoluteValue F ℝ) (θ : ℝ), 0 < θ → (∀ x, w x ^ θ = u x) → Φ u ≤ θ * Φ w) (P : Finset ℕ) (v : ℕ → AbsoluteValue F ℝ)
    (hWitness : ∀ p ∈ P, p.Prime ∧ IsNonarchimedean (v p) ∧ v p p = (p : ℝ)⁻¹) : ∑ p ∈ P, Φ (v p) ≤ M := by
  classical
  choose w θ t0 t1 e wp _ using fun p : P => exists_finite_place_of_normalized_abs hI (hWitness p p.2).1 (hWitness p p.2).2.1 (hWitness p p.2).2.2
  refine le_trans ?_ (h (Finset.univ.image w))
  rw [Finset.sum_image (g := w) fun p _ q _ g => Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hWitness p p.2).1 (hWitness q q.2).1).1
    (prime_dvd_of_abs_values_lt_one hI (w p).add_le (hWitness p p.2).1 (wp p) (by rw [show w p = w q from g]; exact wp q))), ← Finset.sum_coe_sort P]
  exact Finset.sum_le_sum fun p _ => (hθ _ _ _ (t0 p) (e p)).trans (mul_le_of_le_one_left (h0 _) (t1 p))
variable {L : Type} [Field L] (f : F →+* L)
omit [NumberField F] in
theorem normalized_nonarchimedean_comp {p : ℕ} {v : AbsoluteValue L ℝ} (h : p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹) :
    p.Prime ∧ IsNonarchimedean (v.comp f.injective) ∧ v.comp f.injective p = (p : ℝ)⁻¹ :=
  ⟨h.1, fun a b => by show v (f (a + b)) ≤ _; rw [map_add]; exact h.2.1 _ _, by show v (f p) = _; rw [map_natCast, h.2.2]⟩
theorem matrix_construction_of_height_formula (hI : IntegralNonarchimedeanBound F) (hL : LogHeightPlaceSum F) {r : ℕ} {B : Matrix (Fin r) (Fin r) F} (h : B.det ≠ 0) :
    (∀ (P : Finset ℕ) (v : ℕ → AbsoluteValue L ℝ), (∀ p ∈ P, p.Prime ∧ IsNonarchimedean (v p) ∧ v p p = (p : ℝ)⁻¹) →
      ∑ p ∈ P, logDetDefect (v p) (B.map f) ≤ ∑ i, logHeight (B i) + finrank ℚ F * (r * log r)) ∧
    ∀ (φ : L →+* ℂ) (v : AbsoluteValue L ℝ), (∀ z, v z = ‖φ z‖) → logDetDefect v (B.map f) ≤ ∑ i, logHeight (B i) + finrank ℚ F * (r * log r) := by
  have t : HasPlaceSum (fun u => logDetDefect u B) _ := (HasPlaceSum.finset_sum Finset.univ fun i => hL r (B i) (row_ne_zero_of_det_ne_zero h i)).sub2 (pairing5 hL h)
  have z : ∀ w : FinitePlace F, 0 ≤ logDetDefect w.1 B := fun w => defect_nonneg_of_nonarchimedean w.add_le h
  have k := t.finite_sum_and_infinite_value_le (mul_nonneg r.cast_nonneg (log_natCast_nonneg r)) z fun v => neg_rank_log_rank_le_defect v.1 h
  rw [sub_zero] at k
  simp only [defect_map]
  refine ⟨fun P v hWitness => sum_normalized_prime_values_le hI (Φ := fun u => logDetDefect u B) z k.1 (fun u w θ t e => defect_le_of_abs_value_pow t e h) P _ fun p m => normalized_nonarchimedean_comp f (hWitness p m), fun φ v hWitness => ?_⟩
  rw [show v.comp f.injective = (InfinitePlace.mk (φ.comp f)).1 from AbsoluteValue.ext fun x => hWitness (f x)]
  exact k.2 _
theorem val (hI : IntegralNonarchimedeanBound F) (hL : LogHeightPlaceSum F) {D : ℕ} (hD : finrank ℚ F ≤ D) {p : ℕ} {v : AbsoluteValue L ℝ} (h : p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹) :
    (∀ z, v (f z) < 1 → v (f z) ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ ϖ ≠ 0, v (f ϖ) < 1 ∧ ∀ z ≠ 0, ∃ k : ℤ, v (f z) = v (f ϖ) ^ k := by
  obtain ⟨w, θ, t0, -, e, -, hValGap, ϖ, uniformizer2, hUniformizerSpec, hϖ⟩ := exists_finite_place_of_normalized_abs hI h.1 (normalized_nonarchimedean_comp f h).2.1 (normalized_nonarchimedean_comp f h).2.2
  replace e : ∀ x, v (f x) = w.1 x ^ θ := fun x => (e x).symm
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne_zero
  have pp : (0 : ℝ) < p := by exact_mod_cast h.1.pos
  refine ⟨fun z g => (pow_le_pow_of_le_one (v.nonneg _) g.le hD).trans ?_, ϖ, uniformizer2, ?_, fun z z0 => ?_⟩
  · have k := ((HasPlaceSum.zero10.sub2 (pairing5 hL p0)).finite_sum_and_infinite_value_le (log_natCast_nonneg p) (fun w => ?_) fun u => ?_).1 {w}
    · rw [Finset.sum_singleton, sub_zero, zero_add, zero_sub, neg_le, ← mul_neg, ← log_inv, ← log_pow,
        log_le_log_iff (by positivity) (w.1.pos p0)] at k
      rw [← map_pow, ← map_pow, ← h.2.2, ← map_natCast f, e, e, map_pow]
      refine rpow_le_rpow (pow_nonneg (w.1.nonneg _) _) (le_trans (pow_le_pow_left₀ (w.1.nonneg _) (hValGap z (not_le.1 fun q => ?_)) _) k) t0.le
      exact g.not_ge (e z ▸ one_le_rpow q t0.le)
    · exact sub_nonneg.2 (log_nonpos (w.1.nonneg _) (hI _ w.add_le _ (by exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := F) (x := p))))
    · obtain ⟨_, φ, rfl⟩ := u
      show _ ≤ 0 - log ‖φ p‖
      rw [map_natCast, Complex.norm_natCast, zero_sub]
  · rw [e]
    exact rpow_lt_one (w.1.nonneg _) hUniformizerSpec t0
  · obtain ⟨k, g⟩ := hϖ z z0
    exact ⟨k, by rw [← map_zpow₀, ← map_zpow₀, e, e, g, map_zpow₀]⟩
theorem sum_abs_log_le_twice_height (hI : IntegralNonarchimedeanBound F) (hL : LogHeightPlaceSum F) {z : F} (h : z ≠ 0) (P : Finset ℕ) (v : ℕ → AbsoluteValue L ℝ)
    (hWitness : ∀ p ∈ P, p.Prime ∧ IsNonarchimedean (v p) ∧ v p p = (p : ℝ)⁻¹) : ∑ p ∈ P, |log (v p (f z))| ≤ 2 * logHeight ![1, z] := by
  have a := hL 2 ![1, z] fun e => one_ne_zero (congrFun e 0)
  have t := (a.add a).sub2 (pairing5 hL h)
  have e : ∀ u : AbsoluteValue F ℝ, log (⨆ i, u (![1, z] i)) + log (⨆ i, u (![1, z] i)) - log (u z) = |log (u z)| := fun u => by
    have s : ⨆ i, u (![1, z] i) = max 1 (u z) := le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_of_le_left u.map_one.le, le_max_right _ _⟩))
      (max_le (u.map_one.ge.trans (le_ciSup (f := fun i => u (![1, z] i)) (Set.finite_range _).bddAbove 0))
        (le_ciSup (f := fun i => u (![1, z] i)) (Set.finite_range _).bddAbove 1))
    rw [s]
    rcases le_total 1 (u z) with q | q
    · rw [max_eq_right q, abs_of_nonneg (log_nonneg q)]
      ring
    · rw [max_eq_left q, abs_of_nonpos (log_nonpos (u.nonneg _) q), log_one]
      ring
  simp only [e] at t
  have k := (t.finite_sum_and_infinite_value_le le_rfl (fun _ => abs_nonneg _) fun _ => neg_zero.le.trans (abs_nonneg _)).1
  rw [mul_zero, add_zero, sub_zero, ← two_mul] at k
  refine sum_normalized_prime_values_le hI (Φ := fun u => |log (u z)|) (fun _ => abs_nonneg _) k (fun u w θ t e => ?_) P _ fun p m => normalized_nonarchimedean_comp f (hWitness p m)
  rw [← e, log_rpow (w.pos h), abs_mul, abs_of_pos t]
end CanonicalHeights2.P.LocalDeterminantDefects
