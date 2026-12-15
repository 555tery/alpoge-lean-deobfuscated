/- Reading edition
Defines the product of coordinate differences as a bounded homogeneous integer polynomial,
links its valuations to collision places, and derives height inequalities with prime sum
and discriminant error terms.
-/

import P.GeometricBounds.C.CoordinatePairFromGeodesicProfile
import P.Arithmetic.V.ValuationAdaptedLogJacobianTuples
import P.Arithmetic.J.JacobianCoordinateSizeEstimates
import P.Arithmetic.P.PairHeightTransferPreliminaries
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open StatementData MvPolynomial NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
open ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness (log_jacobian_coords_eq_prod_inv pairBounded_n_le_and_M_lt)

variable {d : ℕ}

private def zeroConsVariable (a : Fin (d + 2)) : MvPolynomial (Fin (d + 1)) ℤ := Fin.cases 0 X a

variable (d) in
private def offDiagDifferenceProduct : MvPolynomial (Fin (d + 1)) ℤ := ∏ p ∈ Finset.univ.offDiag, (zeroConsVariable p.1 - zeroConsVariable p.2)

private theorem boundary_poly_is_homogeneous :
    (offDiagDifferenceProduct d).IsHomogeneous (∑ _ ∈ (Finset.univ : Finset (Fin (d + 2))).offDiag, 1) :=
  have h : ∀ a : Fin (d + 2), (zeroConsVariable a).IsHomogeneous 1 :=
    Fin.cases (isHomogeneous_zero _ _ _) fun b => isHomogeneous_X _ b
  IsHomogeneous.prod _ _ _ fun p _ => (h p.1).sub (h p.2)

private theorem aeval_boundary_poly_eq_prod_diff {F : Type} [CommRing F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) :
    aeval (y ∘ Fin.succ) (offDiagDifferenceProduct d) = ∏ p ∈ Finset.univ.offDiag, (y p.1 - y p.2) := by
  have h : ∀ a, aeval (y ∘ Fin.succ) (zeroConsVariable a) = y a := Fin.cases (by simp [zeroConsVariable, h₀]) fun b => by simp [zeroConsVariable]
  simp [offDiagDifferenceProduct, h]

private theorem boundary_poly_bounded : Bounded2 ((d + 2) * (d + 2) * 2) (offDiagDifferenceProduct d) := by
  have h : ∀ a : Fin (d + 2), Bounded2 1 (zeroConsVariable a) :=
    Fin.cases (polynomial_bound_properties2 _ Unit 1 1 0 0).2.1 (polynomial_bound_properties2 _ Unit 1 1 0 0).2.2.1
  refine polynomial_bound_mono ?_ ((polynomial_bound_properties2 _ _ 2 2 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun p _ => ?_).2
  · simp [Finset.offDiag_card]
  · rw [sub_eq_add_neg]
    exact (polynomial_bound_properties2 _ Unit 1 1 _ _).2.2.2.2.2.1 (h _) ((polynomial_bound_properties2 _ Unit 1 1 _ 0).2.2.2.2.1 (h _))

private theorem aeval_boundary_poly_ne_zero (X : DifferentialFieldPresentation d) : aeval (X.y ∘ Fin.succ) (offDiagDifferenceProduct d) ≠ 0 := by
  rw [aeval_boundary_poly_eq_prod_diff X.zero]
  exact Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (X.injective.ne (Finset.mem_offDiag.1 hp).2.2)

private theorem good_of_boundary_valuation_one (X : DifferentialFieldPresentation d) (O : ValuationSubring X.K) (hO : ∀ q : ℚ, (q : X.K) ∈ O) (c : X.K)
    (hx : ∀ i : Fin (d + 1), X.y i.succ / c ∈ O)
    (h : O.valuation (aeval (fun i : Fin (d + 1) => X.y i.succ / c) (offDiagDifferenceProduct d)) = 1) : X.Good O := by
  have mem : ∀ a, X.y a / c ∈ O := Fin.cases (by simp [X.zero]) hx
  rw [show (fun i : Fin (d + 1) => X.y i.succ / c) = (fun a => X.y a / c) ∘ Fin.succ from rfl,
    aeval_boundary_poly_eq_prod_diff (by simp [X.zero]), map_prod, Finset.prod_eq_one_iff_of_le_one' fun p _ =>
      (O.valuation_le_one_iff _).2 (O.toSubring.sub_mem (mem _) (mem _))] at h
  have hc : O.valuation c = 1 := by simpa [X.zero, X.one] using h (1, 0) (by simp)
  refine ⟨⟨hO, fun a => ?_⟩, fun a b hab => ?_⟩
  · have := (O.valuation_le_one_iff _).2 (mem a)
    rwa [map_div₀, hc, div_one, O.valuation_le_one_iff] at this
  · simpa [← sub_div, hc] using h (a, b) (by simpa using hab)

private theorem mem_collision_places_of_lt {F : Type} [Field F] [NumberField F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) (h₁ : y 1 = 1)
    (w : FinitePlace F) (b : Fin (d + 1)) (e : ℕ) (h : w (aeval (y ∘ Fin.succ) (offDiagDifferenceProduct d)) < w (y b.succ) ^ e) :
    w ∈ collisionPlaces y := by
  by_contra hw
  simp only [collisionPlaces, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hw
  have one : ∀ i j, i ≠ j → w (y i - y j) = 1 := fun i j hij => le_antisymm
    (by simpa [h₀, h₁] using hw 1 0 i j one_ne_zero) (by simpa [h₀, h₁] using hw i j 1 0 hij)
  have hb : w (y b.succ) = 1 := by simpa [h₀] using one b.succ 0 (Fin.succ_ne_zero b)
  rw [aeval_boundary_poly_eq_prod_diff h₀, map_prod, Finset.prod_eq_one fun p hp => one _ _ (Finset.mem_offDiag.1 hp).2.2, hb] at h
  simp at h

private theorem exceptional_or_height_le_collision_sum (count : importedCharts.TruncatedCountProperties) (hFacts : ArithmeticModel.FinitePlaceFacts) {G : ℕ → ℕ} (hG : Good G)
    (additionLawsExistIff : Size2.BoxEstimates G) (small : BoundedAuxiliaryFormExists G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (periodBounds_simplify : ProofSteps.DivisorialFormHeightBound e err)
    {g : ℕ} (X : DifferentialFieldPresentation d) (hy : X.StructuralData g X.y) : ∃ m : ℕ, 0 < m ∧ ∀ (F : Type) [Field F] [NumberField F]
      (y : Fin (d + 2) → F), Function.Injective y → Specialises2 X.y y →
      Exceptional2 (e (G^[5] g) (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        primeSum2 (collisionPlaces y) / finrank ℚ F + err (G^[5] g) m (finrank ℚ F) (Real.log |(discr F : ℝ)|) / m := by
  classical
  obtain ⟨m, j, f, hm, hMJ, hgm, hf, hsize, hEvalEq6⟩ := small g d X hy
  refine ⟨m, hm, fun F _ _ y hinj hspec => ?_⟩
  set P := X.toPair2 boundary_poly_is_homogeneous (aeval_boundary_poly_ne_zero X) with hPEq
  have hd : d + 2 ≤ G^[0] g := hy.1
  have hP : ∀ i, 2 ≤ i → PairBounded2 (G^[i] g) P X.index := fun i hi => X.pair_bounded_of_graded_family _ _
    ⟨hG.up hd (Nat.zero_le i), fun a => alg_of_size_mono2 (hG.le_growth_iterate i g) (hy.2 a)⟩ (polynomial_bound_mono
      (hG.up (hG.val_prod_le_add (hG.val_prod_le_add hd hd) (hG.up (le_trans (by omega) hd) (Nat.zero_le 1))) hi) boundary_poly_bounded)
  have hm₁ : m + j ≤ G^[1] g := hMJ
  have bounded_X7 := fun {σ : Type} (i : σ) => (polynomial_bound_properties2 σ Unit 1 1 0 0).2.2.1 i
  have bounded_pow5 := fun {σ : Type} {s : ℕ} {p : MvPolynomial σ ℤ} => (polynomial_bound_properties2 σ Unit s s p 0).2.2.2.2.2.2.2.1
  have bounded_mul49 := fun {σ : Type} {s t : ℕ} {p q : MvPolynomial σ ℤ} => (polynomial_bound_properties2 σ Unit s t p q).2.2.2.2.2.2.1
  let E : IndependentParameterField := ⟨X.K, Fin X.n, P.x ∘ X.index, (hP 2 le_rfl).2.1⟩
  have hquot : ∀ i, QuotOfSize2 (G^[5] g) P.x (P.x i ^ j * f / P.logJacobian2 (P.x ∘ X.index) ^ m) := fun i => by
    have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp
    have h₄ : AlgOfSize2 (G (G^[3] g)) E.y (P.x i ^ j * f / P.logJacobian2 (P.x ∘ X.index) ^ m) := by
      refine (additionLawsExistIff.2.1 E _ (Option (Fin (d + 1)))).1 (fun o => o.elim f P.x) _ ?_
        ⟨MvPolynomial.X (some i) ^ j * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.index c))) ^ m, 1,
          ?_, ?_, by simp, ?_⟩
      · rintro (_ | b)
        · change AlgOfSize2 _ ((X.y ∘ Fin.succ) ∘ X.index) f
          rw [X.succ_comp_index_eq_basis]
          exact alg_of_size_mono2 (hG.up (i := 1) le_rfl (by norm_num)) hsize
        · exact (hP 3 (by norm_num)).2.2.1 b
      · refine polynomial_bound_mono ?_ (bounded_mul49 (bounded_mul49 (bounded_pow5 (bounded_X7 _) j) (bounded_X7 _)) (bounded_pow5
          ((polynomial_bound_properties2 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => bounded_X7 _).2 m))
        refine hG.val_add_le (hG.up (le_trans (by omega) hm₁) (by norm_num)) (hG.val_prod_le_add (le_trans (by omega) hm₁) ?_)
        simpa using hG.up (hn.trans hd) (Nat.zero_le 1)
      · exact polynomial_bound_mono (Nat.zero_le _) (by simpa using bounded_pow5 (bounded_X7 none) 0)
      · simp [log_jacobian_coords_eq_prod_inv (X.to_pair_dual_to_coordinates _ (aeval_boundary_poly_ne_zero X)), P]
    rw [Function.iterate_succ_apply' G 4]
    rw [← Function.iterate_succ_apply' G 3] at h₄
    exact additionLawsExistIff.2.2.2.2.1 E _ _ P.x _ ⟨by simpa [E] using (pairBounded_n_le_and_M_lt (hP 4 (by norm_num))).1,
      by simpa using (pairBounded_n_le_and_M_lt (hP 4 (by norm_num))).2, (hP 4 (by norm_num)).2.2.1⟩ h₄ (P.auxProof.ge trivial)
  have hDivEq2 : ∀ i, ProofSteps.IsDivisorialForm2 P m 0 (P.x i ^ j * f) := fun i O b hO hx => by
    obtain ⟨u, hu, hle⟩ := hEvalEq6 i.succ O hO
    have hNonzero : placeVolumeSum X.D u ≠ 0 := fun h => by
      simp [DifferentialFieldPresentation.Le, h, hm.ne', hf, X.succ_coordinate_ne_zero] at hle
    refine ⟨u, by rwa [X.to_pair_log_jacobian_eq2], ?_, fun ⟨_, h⟩ => hu (good_of_boundary_valuation_one X O hO.1 _ hx h)⟩
    rw [X.to_pair_log_jacobian_eq2, pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  have h₀ : y 0 = 0 := by simpa using hspec (MvPolynomial.X 0) (by simp [X.zero])
  have h₁ : y 1 = 1 := by
    have h := hspec (MvPolynomial.X 1 - 1) (by simp [X.one])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  refine (periodBounds_simplify (G^[5] g) P X.index m 0 (d + 1) _ (fun i => MvPolynomial.X i ^ j) f⁻¹
    ⟨hP 5 (by norm_num), hG.up (hG.val_add_le (i := 1) (by omega) (hG.up (le_trans (by omega) hd) (by norm_num)))
      (by norm_num), hquot⟩ hDivEq2
    (fun i => polynomial_bound_mono (hG.up (le_trans (by omega) hm₁) (by norm_num)) (bounded_pow5 (bounded_X7 i) j))
    (fun i => by simp [mul_comm, hf]) F (y ∘ Fin.succ)
    (fun p hp => by simpa [aeval_rename] using hspec (rename Fin.succ p) (by rwa [aeval_rename]))).imp
    (by rw [X.succ_comp_index_eq_basis]; exact id) fun h => ?_
  have htail : logHeight (y ∘ Fin.succ) = logHeight y := by
    rw [← logHeight_cons_zero]
    congr 1
    exact funext (Fin.cases h₀.symm fun _ => rfl)
  have hPowBound8 : logHeight (fun i => aeval (y ∘ Fin.succ) (MvPolynomial.X i ^ j : MvPolynomial (Fin (d + 1)) ℤ)) =
      j * logHeight y := by
    rw [← htail, ← logHeight_pow]
    congr 1
    ext i
    simp
  have hr : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hCount : P.truncCount2 (y ∘ Fin.succ) ≤ primeSum2 (collisionPlaces y) / finrank ℚ F := by
    rw [(count P F _).1]
    refine div_le_div_of_nonneg_right ((hFacts.1 F {w | importedCharts.IsBadFinitePlace P (y ∘ Fin.succ) w} _).2
      (hFacts.2.1 F _ y hinj) fun w hw => ?_) hr.le
    obtain ⟨b, hb⟩ := hw 0
    exact mem_collision_places_of_lt h₀ h₁ w b _ hb
  rw [hPowBound8, htail, mul_div_assoc] at h
  have ht : 0 ≤ logHeight y / finrank ℚ F := div_nonneg (logHeight_nonneg y) hr.le
  generalize logHeight y / finrank ℚ F = t at h ht
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hj : m * (1 - 1 / (g + 1) : ℝ) ≤ j := by
    have : (g : ℝ) * m ≤ (g + 1) * j := by exact_mod_cast hgm
    rw [one_sub_div hg.ne', ← mul_div_assoc, div_le_iff₀ hg]
    linarith
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ m * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le hg (by exact_mod_cast Nat.succ_le_succ (hG.le_growth_iterate 5 g))).trans
      (le_mul_of_one_le_left (by positivity) hm')
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), show (2 / (g + 1) : ℝ) = 2 * (1 / (g + 1)) by ring]
  have a₁ := mul_le_mul_of_nonneg_right hj ht
  have a₂ := mul_le_mul_of_nonneg_right hε ht
  have a₃ := mul_le_mul_of_nonneg_left hCount (zero_le_one.trans hm')
  push_cast at h
  nlinarith

theorem derive_truncated_height_bounds : AuxiliaryFormPeriodReduction := by
  intro count hFacts G₀ G G' le hL additionLawsExistIff small
  have hG := hL.1
  refine ⟨fun v g d X hy F _ _ y hinj hspec => ?_, fun v g d X hy F _ _ y hinj hspec => ?_⟩ <;>
    obtain ⟨m, hm, h⟩ := exceptional_or_height_le_collision_sum count hFacts hG additionLawsExistIff small v X hy <;>
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  · have hb : G₀ (G^[5] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := (le _).trans (hL.le (hG.growth_le_step (hG.val_add_le
      (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 5 _)))) (by norm_num))
    refine (h F y hinj hspec).imp (exceptional_mono hb) fun h => h.trans (add_le_add le_rfl ?_)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    exact add_le_add le_rfl ((div_le_self (by positivity) hm').trans (Nat.cast_le.2 hb))
  · have hb : G₀ (G^[5] g) ≤ G' g := (le _).trans (hL.le (hG.growth_le_step le_rfl) (by norm_num))
    refine (h F y hinj hspec).imp (exceptional_mono hb) fun h => h.trans (add_le_add le_rfl ?_)
    have hLogEstimate := log_abs_discr_nonneg36 F
    have hr : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    refine (div_le_self (by positivity) hm').trans ?_
    exact mul_le_mul (Nat.cast_le.2 hb) (add_le_add le_rfl (pow_le_pow_right₀ hr hb)) (by positivity) (by positivity)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
