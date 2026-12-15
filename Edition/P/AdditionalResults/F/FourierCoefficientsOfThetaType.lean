/- Reading edition
Uses partial Fourier coefficients of quasi-periodic theta-type functions to prove the
theta function is nonzero, bound dimensions of level-k spaces, show uniqueness and recover
the period matrix.
-/

import P.AdditionalResults.T.ThetaAnalyticityAndTranslations
import P.AdditionalResults.P.PeriodicFourierIntegralsAndGaussianSums

namespace Transcendence.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace QuasiPeriodic

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in ResidueVector 0, ex (-(k * (hcLe2 a ⬝ᵥ hcLe2 x) + 2 * (intVecToComplex l ⬝ᵥ hcLe2 x))) * F (a, x)

structure IsPolarizationForm2 (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + progression2 m) = ex (k * (hcLe2 a ⬝ᵥ intVecToComplex m)) * F (a, x)
  p₂ : ∀ x m, F (progression2 m, x) = ex (-(k * (intVecToComplex m ⬝ᵥ hcLe2 x))) * F (0, x)

omit [DecidableEq n] in
theorem ofReal_dotProduct (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = hcLe2 a ⬝ᵥ hcLe2 b := by simp [dotProduct, hcLe2]

omit [DecidableEq n] in
theorem product_relation_of_torsion {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, translateWitt k (localShiftPoint l) F = (-1 : ℂ) ^ e l • F) : IsPolarizationForm2 k F := by
  have l1 (m : n → ℤ) : localShiftPoint (0, m) = (0, progression2 m) := by ext i <;> simp [localShiftPoint, progression2]
  have hMapPair (m : n → ℤ) : localShiftPoint (m, 0) = (progression2 m, 0) := by ext i <;> simp [localShiftPoint, progression2]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, translateWitt, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, ofReal_dotProduct, realVecToComplex_intVec, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← ex_add, dotProduct_comm]
    simp [ex_zero]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, translateWitt, hMapPair, sym] at this
    simp only [zero_dotProduct, sub_zero, ofReal_dotProduct, realVecToComplex_intVec, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← ex_add]
    simp [ex_zero]

theorem hExpansion7 (h : CellAssignment Ω) (hF : IsHolomorphicAtIdentity Ω k F) (hi : IsPolarizationForm2 k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (hcLe2 a ⬝ᵥ Ω *ᵥ hcLe2 a) + 2 * (intVecToComplex l ⬝ᵥ Ω *ᵥ hcLe2 a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have p (z : n → ℂ) (m : n → ℤ) : f (z + intVecToComplex m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, remaining_condition, realVecToComplex_add, realVecToComplex_intVec, ← add_assoc] at this
    rw [dotProduct_add _ _ (intVecToComplex m), mul_add, ex_add, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, remaining_condition] using mul_left_cancel₀ (ex_ne_zero _) (mul_left_cancel₀ (ex_ne_zero _) this)
  have c := const (h := fun z => ex (-(2 * (intVecToComplex l ⬝ᵥ z))) * f z)
    (analyticOnNhd_of_differentiableOn2 isOpen_univ (Differentiable.differentiableOn (by
      refine (differentiable_ex2.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, ex_add, ← mul_neg _ (_ ⬝ᵥ intVecToComplex m),
        ← dotProduct_neg, show -intVecToComplex m = intVecToComplex (-m) from funext fun i => by simp [intVecToComplex], ex_two_mul_int_dot_eq_one, mul_one])
    (Ω *ᵥ hcLe2 a)
  simp only [co, e, remaining_condition, realVecToComplex_zero, mulVec_zero, zero_dotProduct, mul_zero, zero_add, ex_zero, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add]
  simp only [dotProduct_add]
  ring_nf

theorem eq_zero_of_fourierCoeff_zero {k : ℕ} (hk : k ≠ 0) (h : CellAssignment Ω) (hF : IsHolomorphicAtIdentity Ω k F) (hi : IsPolarizationForm2 k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have hKPos : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) hKPos
      have := Int.emod_nonneg (l i) hKPos.ne'
      omega⟩
    have e : intVecToComplex l = intVecToComplex (fun i => r i) + (k : ℂ) • intVecToComplex fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) hKPos.ne'), Int.emod_add_mul_ediv]
      simp only [intVecToComplex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := hExpansion7 h hF hi (progression2 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← ex_add, e, realVecToComplex_intVec, realVecToComplex_zero]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous2
  have := eq_zero2 (g := fun x => ex (-(k * (hcLe2 a ⬝ᵥ hcLe2 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, realVecToComplex_add, realVecToComplex_intVec, dotProduct_add, ← mul_assoc, ← ex_add, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := hExpansion7 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← ex_add, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (ex_ne_zero _)

omit [DecidableEq n] in
theorem coeff_linear_combination {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem IsPolarizationForm2.sum2 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, IsPolarizationForm2 k (F i)) (g : α → ℂ) :
    IsPolarizationForm2 k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem isThetaType_sum {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, IsHolomorphicAtIdentity Ω k (F i)) (g : α → ℂ) :
    IsHolomorphicAtIdentity Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (IsHolomorphicAtIdentity Ω k) (fun _ _ => IsHolomorphicAtIdentity.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem thetaChar_quasiPeriodic (h : CellAssignment Ω) : IsPolarizationForm2 1 (thetaChar Ω) := product_relation_of_torsion (fun _ => id) h.translate_lattice_thetaChar

theorem fourierCoeff_thetaChar_zero (h : CellAssignment Ω) (a : n → ℝ) : co 1 (thetaChar Ω) a 0 = ex (hcLe2 a ⬝ᵥ Ω *ᵥ hcLe2 a) := by
  have z : intVecToComplex (0 : n → ℤ) = 0 := funext fun i => by simp [intVecToComplex]
  have e (l : n → ℤ) (x : n → ℝ) : ex (intVecToComplex l ⬝ᵥ (Ω *ᵥ intVecToComplex l + 2 • hcLe2 x)) =
      ex (intVecToComplex l ⬝ᵥ Ω *ᵥ intVecToComplex l) * ex (2 * (intVecToComplex l ⬝ᵥ hcLe2 x)) := by
    rw [dotProduct_add, ex_add, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (intVecToComplex l ⬝ᵥ hcLe2 x))‖ = 1 := by
    rw [← realVecToComplex_intVec, ← ofReal_dotProduct, ex, norm_exp]
    simp
  have hNormEq (l : n → ℤ) : ‖ex (intVecToComplex l ⬝ᵥ Ω *ᵥ intVecToComplex l)‖ =
      Real.exp (-(Real.pi * (progression2 l ⬝ᵥ Ω.map im *ᵥ progression2 l))) := by
    rw [ex, norm_exp]
    simp [intVecToComplex, progression2, dotProduct, mulVec]
  have h1 : co 1 (thetaChar Ω) 0 0 = 1 := by
    simp only [co, thetaChar, doubleLowerThreshold, remaining_condition, realVecToComplex_zero, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, ex_zero, one_mul]
    change ∫ x in ResidueVector 0, ∑' l : n → ℤ, ex (intVecToComplex l ⬝ᵥ (Ω *ᵥ intVecToComplex l + 2 • hcLe2 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, hNormEq, measureReal_def, volume_unitCube2] using summable_lattice_gaussian h.2)]
    simp only [integral_const_mul, character_orthogonality]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, ex_zero]
  rw [hExpansion7 h h.holomorphic (thetaChar_quasiPeriodic h), h1]
  simp [z]

theorem hasDerivAt_ex {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end QuasiPeriodic

open QuasiPeriodic

theorem CellAssignment.thetaChar_ne_zero (h : CellAssignment Ω) : thetaChar Ω ≠ 0 := by
  intro e
  have := fourierCoeff_thetaChar_zero h 0
  rw [e] at this
  exact ex_ne_zero _ (this.symm.trans (by simp [co]))

theorem CellAssignment.ring_krull_dim_le_of_trdeg_le (h : CellAssignment Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, IsHolomorphicAtIdentity Ω k (F i))
    (hl : ∀ i l, translateWitt k (localShiftPoint l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have hSeries := fun i => product_relation_of_torsion (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (eq_zero_of_fourierCoeff_zero hk h (isThetaType_sum hF g) (IsPolarizationForm2.sum2 hSeries g) fun r => by
        rw [coeff_linear_combination fun i => (hF i).continuous2]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem CellAssignment.uniqueness2 (h : CellAssignment Ω) {F : V n → ℂ} (hF : IsHolomorphicAtIdentity Ω 1 F)
    (hl : ∀ l, translateWitt 1 (localShiftPoint l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • thetaChar Ω := by
  have h1 : ∀ i : Fin 2, IsHolomorphicAtIdentity Ω 1 (![F, thetaChar Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.holomorphic⟩
  have h2 : ∀ i : Fin 2, IsPolarizationForm2 1 (![F, thetaChar Ω] i) :=
    Fin.forall_fin_two.2 ⟨product_relation_of_torsion (fun _ => id) hl, thetaChar_quasiPeriodic h⟩
  have := eq_zero_of_fourierCoeff_zero (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, thetaChar Ω] i)
    (by rw [Nat.cast_one]; exact isThetaType_sum h1 _) (by rw [Nat.cast_one]; exact IsPolarizationForm2.sum2 h2 _) fun r => by
      rw [Nat.cast_one, coeff_linear_combination fun i => (h1 i).continuous2,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [fourierCoeff_thetaChar_zero h, realVecToComplex_zero, ex_zero]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem CellAssignment.eq_of_thetaChar_proportional (h : CellAssignment Ω) (h' : CellAssignment Ω') {c : ℂ} (k : thetaChar Ω = c • thetaChar Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (hcLe2 a ⬝ᵥ Ω *ᵥ hcLe2 a) = c * ex (hcLe2 a ⬝ᵥ Ω' *ᵥ hcLe2 a) := by
    rw [← fourierCoeff_thetaChar_zero h, ← fourierCoeff_thetaChar_zero h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [realVecToComplex_zero, ex_zero] using (e 0).symm
  refine sub_eq_zero.1 (normalize_to_quadric (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = hcLe2 a ⬝ᵥ (Ω - Ω') *ᵥ hcLe2 a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show hcLe2 (t • a) = (t : ℂ) • hcLe2 a from funext fun i => by simp [hcLe2]] at this
    refine mul_right_cancel₀ (ex_ne_zero (((t : ℂ) • hcLe2 a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • hcLe2 a))) ?_
    rw [one_mul, ← ex_add, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (hasDerivAt_ex (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem deriv_period_eq_zero_of_heat {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, CellAssignment (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => thetaChar (W u) a) τ = c * thetaChar (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * doubleLowerThreshold (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have hDiff : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have hAnalyticPhi : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analyticOnNhd_of_differentiableOn2 o (differentiable_ex2.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 hDiff j)))).mul (analyticOnNhd_riemannTheta o w hDiff fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, hcLe2 a.1, hcLe2 a.2) (1, 0)) = fun a => c * thetaChar (W τ) a :=
    Continuous.ext_on dense_isRat ((continuousOn_first_deriv hAnalyticPhi).comp_continuous
      (f := fun a : V n => (τ, hcLe2 a.1, hcLe2 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).holomorphic.continuous2)
      fun a ha => (hasDerivAt_first_variable hAnalyticPhi hτ (hcLe2 a.1, hcLe2 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (hcLe2 a ⬝ᵥ D *ᵥ hcLe2 a) = c := by
    have d1 := hasDerivAt_weighted_cube_integral hU hAnalyticPhi (p := fun x => (hcLe2 a, hcLe2 x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (hcLe2 a ⬝ᵥ hcLe2 x) + 2 * (intVecToComplex 0 ⬝ᵥ hcLe2 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => hcLe2 a ⬝ᵥ W u *ᵥ hcLe2 a) (hcLe2 a ⬝ᵥ D *ᵥ hcLe2 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((hasDerivAt_ex d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => fourierCoeff_thetaChar_zero (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (thetaChar (W τ)) a 0 = _ at d3
    rw [fourierCoeff_thetaChar_zero (h τ hτ)] at d3
    exact (mul_right_cancel₀ (ex_ne_zero _) d3).symm
  have c0 : c = 0 := by simpa [realVecToComplex_zero] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (normalize_to_quadric s fun a => by simpa [c0] using e2 a) i) j

end Transcendence.K
