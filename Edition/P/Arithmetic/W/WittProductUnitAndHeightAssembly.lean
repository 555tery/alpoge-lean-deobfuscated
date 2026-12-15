/- Reading edition
Shows that Witt vectors whose product is an integer prime to p have nonzero leading
coefficients, compares vanishing weights with norm heights, and combines these to prove
the main height statement.
-/

import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.ExplicitBounds.T.TorusConjugateNormBounds

section

noncomputable section
namespace ArithmeticCore.HeightElimination
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

theorem ev_frobenius_lift_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : CoordinateFamily p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [wittFrobeniusSubstitution, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_zero_ne_zero_of_prod_eq_int {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem FactorizationData.importedHeightGapProof {s m κ d t : ℕ} {h o : ℝ} {z : AuxVar2 (exponentR d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : FactorizationData d (exponentR d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : exponentR d t * o ≤ h) (j : ℕ) :
    indicatorWeight d (exponentR d t) s (certificateScaleIndex s d t) m κ (fun x => logHouse (z x)) j + h ≤
      vanishingOrders d s (certificateScaleIndex s d t) m κ j * integerLogHeight (Algebra.norm ℤ (z
          (sum_product_of_injective_placement (exponentR d t) j))) := by
  exact ArithBounds.torus_conjugate_add_le hd fd ho hr j

theorem exists_pow_eval_lower_bound : mainHeightStatement := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ hField x h0 h1
  by_contra hcon
  have hL := ArithBounds.one_le_onePlusLogAbsDiscriminant F
  have hN := logarithmic_radical_nonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := two_le_deg_param d t
  have hr' : (2 : ℝ) ≤ exponentR d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * StatementData.logarithmicRadical2 x +
      (exponentR d t * (cF d (exponentR d t) * onePlusLogAbsDiscriminant F) + J₀ * onePlusLogAbsDiscriminant F +
          Q * onePlusLogAbsDiscriminant F + onePlusLogAbsDiscriminant F) < StatementData.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [heightThreshold2, onePlusLogAbsDiscriminant]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (exponentR d t) * onePlusLogAbsDiscriminant F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have hONonneg : 0 ≤ o := by rw [ho]; positivity
  have hJLeJMulLD : (J₀ : ℝ) ≤ J₀ * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hQLeQMulLD : (Q : ℝ) ≤ Q * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hJNonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ exponentR d t * o := mul_le_mul_of_nonneg_right hr' hONonneg
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * StatementData.logarithmicRadical2 x := by positivity
  have hδ : StatementData.logarithmicRadical2 x ≤ (1 - 1 / (t + 2)) * StatementData.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (exponentR d t) hField hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hOneLeH : 1 ≤ h := by linarith
  have hHLeDMulH : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, hJEq⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have hJPos : 0 < J := by linarith
  obtain ⟨boundExponent, hExponentLower, hExponentUpper⟩ := ArithBounds.encode_lower_bounds s (certificateScaleIndex s d t) m κ hd hr
  have hFiftyDLeBound : (50 * d : ℝ) ≤ requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) m
      κ := by exact_mod_cast hExponentLower
  have hHeightDivJNonneg : ∀ y, 0 ≤ logHouse (z y) / J := fun y => div_nonneg (ArithBounds.logHouse_nonneg _) hJPos.le
  have hNormHeightBound : ∀ y, integerLogHeight (Algebra.norm ℤ (z y)) ≤ d * logHouse (z y) := fun y =>
      hField ▸ ArithBounds.integerLogHeight_norm_le (z y)
  have hNormHeightCBound : integerLogHeight (Algebra.norm ℤ (z AuxVar2.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show logHouse (z AuxVar2.c) ≤ 2 * h by linarith [fd.hundred_le_lam AuxVar2.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [hNormHeightBound AuxVar2.c]
  have nm : integerLogHeight (Algebra.norm ℤ (z AuxVar2.m)) ≤ d * h :=
    (hNormHeightBound AuxVar2.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, hPNotDvdProduct, hkp, hσ, hSigmaBound⟩ := hO F hField J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (exponentR d t) i)) (sum_product_of_injective_placement _)
        (vanishingOrders d s (certificateScaleIndex s d t) m κ)
    (fun y => logHouse (z y) / J) (indicatorWeight d (exponentR d t) s (certificateScaleIndex s d t) m κ fun y => logHouse (z y) / J)
    (Algebra.norm ℤ (z AuxVar2.c) * Algebra.norm ℤ (z AuxVar2.m)) (by linarith) (by change Q * onePlusLogAbsDiscriminant F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ hJPos.ne').ge, by
      rw [div_le_iff₀ hJPos]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((ArithBounds.relation_polynomial_bounds hr
        i).1.trans boundExponent), fun a => by
      have := mul_le_mul_of_nonneg_left (ArithBounds.logHouse_intCast_le_two (F :=
          F) ((ArithBounds.relation_polynomial_bounds hr i).2 a)) hQNonneg
      rw [coeff_map, eq_intCast]
      change Q * logHouse _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨hExponentUpper j hj, by
      cases j with
      | zero => have := fd.hi; simp only [sum_product_of_injective_placement]; linarith
      | succ j => simp only [sum_product_of_injective_placement]; linarith,
          ArithBounds.torus_conjugate_nonneg hd _ _ _ _ _ hHeightDivJNonneg j, by
      have h2 := fd.importedHeightGapProof (s := s) (m := m) (κ := κ) hd hONonneg (by linarith) j
      have h3 : 1 / (requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) hJPos]
        nlinarith
      rw [ArithBounds.torus_conjugate_div _ _ _ _ _ _ _ hJPos, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hJPos.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((ArithBounds.integerLogHeight_mul_le _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (certificateScaleIndex s d t) m κ d (exponentR d t) _ hc hd hr
      (ArithBounds.two_mul_add_one_le_level_param s d t) le_rfl p hkp _ hHeightDivJNonneg
  have hPolynomialEval : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (AuxVar2 (exponentR d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => wittVariables p (fun _ : AuxVar2 (exponentR d t) × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => wittVariables p (fun _ : AuxVar2 (exponentR d t) × Fin d =>
          m + 1) (PrimeCoordinates.PrimeFieldClosure p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [hPolynomialEval] at hSigmaBound
  have hz := hSigmaBound _ hmem
  have hSigmaCNeZero := coeff_zero_ne_zero_of_prod_eq_int (hσ (z AuxVar2.c)) fun hdvd => hPNotDvdProduct (hdvd.mul_right _)
  have hSigmaMNeZero := coeff_zero_ne_zero_of_prod_eq_int (hσ (z AuxVar2.m)) fun hdvd => hPNotDvdProduct (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, ev_frobenius_lift_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hSigmaCNeZero i)))
    (pow_ne_zero _ (pow_ne_zero _ (hSigmaMNeZero i)))) hz

theorem integer_log_height_nonneg (x : ℤ) : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)

end ArithmeticCore.HeightElimination
