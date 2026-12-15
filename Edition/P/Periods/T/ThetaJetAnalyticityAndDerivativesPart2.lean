/- Reading edition
Establishes absolute convergence, analyticity, and translation laws for theta jets, then
computes directional derivatives with respect to period matrices and translated
characteristics.
-/

import P.ExplicitBounds.A.AnalyticityFromComplexLineDerivatives
import P.ExplicitBounds.T.ThetaSeriesBoundsAndShiftedProductLaws
import P.AdditionalResults.Z.ZilberPinkMathlibWrapperPart2

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def thetaNullValue (M : ℕ) (Ω : Matrix ν ν ℂ) (b : BoundedCoordinatePair ν M) : ℂ :=
  theta7 Ω (boundedToRealPair b)

noncomputable def jets2 (Ω : Matrix ν ν ℂ) (a : RealCoordinatePair ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    expPiI ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i =>
      2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexifyVector a.2)

noncomputable def thetaJetMatrix (N : ℕ) (Ω : Matrix ν ν ℂ) (a : RealCoordinatePair ν) :
    Matrix (BoundedCoordinatePair ν N) (Option ν) ℂ :=
  of fun b j => expPiI (symplecticPairing3 (boundedToRealPair b) a) * jets2 Ω
    (a + boundedToRealPair b) j

noncomputable def thetaCoordinate2 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : RealCoordinatePair ν) (b : BoundedCoordinatePair ν N) : ℂ :=
  thetaJetMatrix N Ω a b none

noncomputable def jetMinor (N : ℕ) (Ω : Matrix ν ν ℂ) (a : RealCoordinatePair ν) (I : Option ν →
    BoundedCoordinatePair ν N) : ℂ :=
  ((thetaJetMatrix N Ω a).submatrix I id).det

noncomputable def scaledLatticePoint (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : RealCoordinatePair ν :=
  (M : ℝ)⁻¹ • integerToRealPair l

end

def RepresentsPoint3 {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure AlgebraicThetaPoint (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : BoundedCoordinatePair (Fin g) M → L
  isPeriodMatrix : IsPeriodMatrix Ω
  root : ∃ ζ, i ζ = expPiI (1 / M ^ 2)
  hMatches : RepresentsPoint3 i y (thetaNullValue M Ω)

def ThetaHeightBound2 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def UniformThetaHeightBound (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ThetaHeightBound2 g (M g) (C g)

def JetMinorsNonvanishing (g N : ℕ) : Prop :=
  ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsPeriodMatrix Ω → ∀ a, jetMinor N Ω a ≠ 0

def TangentHeightComparison (g N M c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) l w,
  RepresentsPoint3 z.i w (jetMinor N z.Ω (scaledLatticePoint M l)) →
    (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def ComputableTangentComparison : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ JetMinorsNonvanishing g (N g) ∧ ∀ M ≠ 0, N g ∣ M → TangentHeightComparison g (N g) M (c g M)

def VanishingDerivativeRelation : Prop :=
  ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (BoundedCoordinatePair (Fin g) N) ℂ),
  IsPeriodMatrix Ω →
  Q.IsHomogeneous k → (∀ a, eval (thetaCoordinate2 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (thetaCoordinate2 N Ω a) (pderiv b Q) * thetaJetMatrix N Ω a b j = 0

def TorsionValueHeightBound : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, RepresentsPoint3 z.i x (thetaCoordinate2 N z.Ω (scaledLatticePoint M l)) ∧ logHeight x ≤ logHeight z.y

def LatticeNonvanishingProperty : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × BoundedCoordinatePair (Fin g) N) ℂ)), IsPeriodMatrix Ω → Even N → M ≠ 0 →
    N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → RealCoordinatePair (Fin g), eval (fun v => thetaCoordinate2 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => thetaCoordinate2 N Ω (scaledLatticePoint M (l v.1)) v.2) H ≠ 0

def HasComputableDerivativeWitness (k : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L),
  Even N → JetMinorsNonvanishing g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → BoundedCoordinatePair (Fin g) N) (d : ℕ) (ρ : BoundedCoordinatePair (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (thetaCoordinate2 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (thetaCoordinate2 N z.Ω a) Q = 0) ∧ ∃ a, eval (thetaCoordinate2 N z.Ω a) (pderiv b Q) ≠ 0

def ComputableHeightBound : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, HeightFunctions.EliminationBound e C →
    VanishingDerivativeRelation →
    TorsionValueHeightBound → LatticeNonvanishingProperty → HasComputableDerivativeWitness k → ∀ g N c, N ≠ 0 → Even N → JetMinorsNonvanishing g N →
      TangentHeightComparison g N (N * (m g N + 1)) c →
        ThetaHeightBound2 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def MainStatement6 : Prop := ∀ e C, HeightFunctions.EliminationBound e C →
  (∃ M C', UniformThetaHeightBound M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ UniformThetaHeightBound M C')

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def shiftedIndex3 (a : RealCoordinatePair ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : RealCoordinatePair ν) (l : ν → ℤ) : ℂ :=
  expPiI (shiftedIndex3 a l ⬝ᵥ Ω *ᵥ shiftedIndex3 a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexifyVector a.2)

omit [DecidableEq ν] in
theorem jets_eq_tsum (a : RealCoordinatePair ν) (j : Option ν) :
    jets2 Ω a j = ∑' l, j.elim 1 (shiftedIndex3 a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem norm_term (a : RealCoordinatePair ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i =>
      (l i : ℝ) + a.1 i))) := by
  have e : shiftedIndex3 a l = complexifyVector fun i => (l i : ℝ) + a.1 i := by
    funext i; simp [shiftedIndex3, complexifyVector]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = complexifyVector fun i => 2 * (l i : ℝ) + a.1 i := by
    funext i; simp [complexifyVector]
  rw [term, norm_exp_pi_i, e, e', dot_product_complexify, add_im, ofReal_im, add_zero,
    im_complexify_dot_product, im_mul_vec_complexify]

omit [DecidableEq ν] in
theorem exists_term_exp_bound (h : (Ω.map im).PosDef) (a : RealCoordinatePair ν) (R : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := exists_pos_def_l1_lower_bound h
  refine ⟨c / 2, by
    positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [norm_term, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine abs_dot_product_le_l1_mul _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_dot_product_le_l1_mul _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have hPiMulBound := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have hMulLeAbsMul := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem norm_le_exp_bound2 (a : RealCoordinatePair ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (shiftedIndex3 a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖shiftedIndex3 a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ,
      add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem summable_norm_prod_mul_term (h : (Ω.map im).PosDef) (a : RealCoordinatePair ν) (m : List ν) :
    Summable fun l => ‖(m.map (shiftedIndex3 a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := norm_le_exp_bound2 a m
  obtain ⟨ε, ε0, K', hK'⟩ := exists_term_exp_bound h a m.length
  refine (summable_exp_neg_lattice_l1.mul_left (|K| * K')).of_nonneg_of_le (fun _ =>
    norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by
    simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem summable_norm_jet_terms (h : (Ω.map im).PosDef) (a : RealCoordinatePair ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (shiftedIndex3 a l) * term Ω a l‖ := by
  simpa using summable_norm_prod_mul_term h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem jets_none_eq_theta_char (h : Ω.IsSymm) (a : RealCoordinatePair ν) : jets2 Ω a none = theta7 Ω a := by
  rw [jets_eq_tsum, theta7, thetaSeries3, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : shiftedIndex3 a l = (fun i => (l i : ℂ)) + complexifyVector a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i =>
    (l i : ℂ)) + complexifyVector a.1 := by
    funext i; simp [complexifyVector, two_mul]
  rw [Option.elim_none, one_mul, term, ← exp_pi_i_add, e, e']
  simp only [periodMap, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dot_product_mul_vec_comm_of_symm h (complexifyVector a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem jets_add_integral (a : RealCoordinatePair ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    jets2 Ω (a + integerToRealPair l) j = expPiI ((l.1 ⬝ᵥ l.2 : ℤ) + symplecticPairing3 a
      (integerToRealPair l)) * jets2 Ω a j := by
  rw [jets_eq_tsum, jets_eq_tsum, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    j.elim 1 (shiftedIndex3 a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : shiftedIndex3 (a + integerToRealPair l) n = shiftedIndex3 a (n + l.1) := by
    funext i; simp [shiftedIndex3, integerToRealPair]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + integerToRealPair l).1 i) ⬝ᵥ complexifyVector
    (a + integerToRealPair l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + symplecticPairing3 a (integerToRealPair l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ complexifyVector a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, symplecticPairing3, complexifyVector, integerToRealPair, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← exp_pi_i_add, ← add_assoc,
    exp_pi_i_add _ (2 * _),
    exp_pi_i_two_mul_int, mul_one, add_left_comm]

end Reduction24

end

section

open ArithBounds.HolomorphicDivision ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem analyticOnNhd_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : RealCoordinatePair ν) (j : Option ν) :
      AnalyticOnNhd ℂ (fun u => jets2 (W u) a j) U := by
  simp only [jets_eq_tsum]
  refine analyticOnNhd_tsum_of_local_bound2 hU (fun l =>
    DifferentiableOn.const_mul (differentiable_exp_pi_i.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := exists_term_exp_bound (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := norm_le_exp_bound2 a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt
        (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)),
      (summable_exp_neg_lattice_l1.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (shiftedIndex3 a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem hasDerivAt_tsum_linear_twist {ι : Type} {c t : ι → ℂ} {u : ι →
    ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖expPiI (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, expPiI (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => expPiI (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((differentiable_exp_pi_i.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => expPiI (s * c l) * t l) 0 = Real.pi * I * (c l * t l) :=
    fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const
      (t l)).deriv
    simpa [expPiI, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem hasDerivAt_jets_none_matrix (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : RealCoordinatePair ν) :
    HasDerivAt (fun s : ℂ => jets2 (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (shiftedIndex3 a l ⬝ᵥ D *ᵥ shiftedIndex3 a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exists_term_exp_bound h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = expPiI (s * (shiftedIndex3 a l ⬝ᵥ D *ᵥ shiftedIndex3 a l)) * term
    Ω a l := fun s l => by
    rw [term, term, ← exp_pi_i_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [jets_eq_tsum, Option.elim, one_mul, e]
  refine hasDerivAt_tsum_linear_twist (div_pos hε h0) (summable_exp_neg_lattice_l1.mul_left K) fun l s hs =>
    ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem translate_theta_char_eq_twisted_sum (h : Ω.IsSymm) (c a : RealCoordinatePair ν) :
    twisted_translate 1 c (theta7 Ω) a =
    expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a) * ∑' l,
      expPiI (2 * (shiftedIndex3 c l ⬝ᵥ periodMap Ω a)) * term Ω c l := by
  rw [twisted_translate, ← jets_none_eq_theta_char h, jets_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : shiftedIndex3 (a + c) l = complexifyVector a.1 + shiftedIndex3 c l :=
    funext fun i => by simp [shiftedIndex3, complexifyVector]; ring
  have e₂ : ∀ b : RealCoordinatePair ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • shiftedIndex3 b l - complexifyVector b.1 := fun b =>
    funext fun i => by simp [shiftedIndex3, complexifyVector]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← exp_pi_i_add, symplecticPairing3, periodMap, ofReal_sub,
    ← dot_product_complexify, ofReal_one,
    Prod.fst_add, Prod.snd_add, complexify_vector_add, mulVec_add, add_dotProduct, dotProduct_add,
      two_smul, sub_dotProduct,
    dot_product_mul_vec_comm_of_symm h (complexifyVector a.1) (shiftedIndex3 c l),
      dotProduct_comm (complexifyVector c.2)]
  congr 1
  ring

theorem hasDerivAt_thetaSeries (h : (Ω.map im).PosDef) (c : RealCoordinatePair ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, expPiI (s * (2 * (shiftedIndex3 c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => jets2 Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exists_term_exp_bound h c (Real.pi * (2 * ‖z‖))
  have h1 := hasDerivAt_tsum_linear_twist (c := fun l => 2 * (shiftedIndex3 c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((summable_exp_neg_lattice_l1.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i,
      |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
        simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_exp_pi_i, ← mul_add,
        ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖shiftedIndex3 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by
          simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, shiftedIndex3 c l i * term Ω c l * z i) ((fun i =>
    jets2 Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (summable_norm_jet_terms h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem hasDerivAt_translate_theta_char2 (h : IsPeriodMatrix Ω) (c a : RealCoordinatePair ν) :
    HasDerivAt (fun t : ℝ => twisted_translate 1 c (theta7 Ω) (t • a))
    (2 * Real.pi * I * ((fun i => jets2 Ω c (some i)) ⬝ᵥ periodMap Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => expPiI (s * s * (complexifyVector a.1 ⬝ᵥ periodMap Ω a))) 0
    0 := by
    simpa [expPiI] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (complexifyVector a.1 ⬝ᵥ periodMap Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (hasDerivAt_thetaSeries h.2 c (periodMap Ω a)))
  convert h2 using 1
  · funext t
    simp only [translate_theta_char_eq_twisted_sum h.1, period_map_smul, Prod.smul_fst, complexify_vector_smul,
      smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [expPiI]

end Reduction24

end
