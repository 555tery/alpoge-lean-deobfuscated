/- Reading edition
Constructs a monic lift of a minimal vanishing divisor using fresh coefficient variables
and bounds its size to establish bounded adjunction under admissible growth.
-/

import P.Arithmetic.P.PointBoundsVariantAssembly
import P.Vojta.I.IntegerPolynomialBoundProperties
import P.Arithmetic.B.BoundedPolynomialGridAvoidance

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.BoundedPolynomialGridAvoidance (split bounded_coeff_split totalDegree_split_le total_degree_map_le16)
open Fintype (card)

namespace BoundedStablyMinimalRelation

private theorem bounded_mono122 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_zero {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.1

private theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem bounded_add2 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (polynomial_bound_properties2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul33 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename24 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum16 {σ ι : Type} {g : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, Bounded2 g (f i)) : Bounded2 (g + t.card) (∑ i ∈ t, f i) :=
  ((polynomial_bound_properties2 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem bounded_monomial_one3 {σ : Type} {D : ℕ} (α : σ →₀ ℕ) (h : (α.sum fun _ e => e) ≤ D) :
    Bounded2 D (monomial α (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial α one_ne_zero).le.trans h, ?_⟩
  simp [support_monomial, Nat.one_le_two_pow]

private theorem exponent_le_sum_exponents {σ : Type} (α : σ →₀ ℕ) (i : σ) : α i ≤ α.sum fun _ e => e := by
  classical
  by_cases hi : α i = 0
  · rw [hi]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)

private theorem sum_option_elim_exponents {σ : Type} (n : ℕ) (μ : σ →₀ ℕ) :
    ((Finsupp.optionElim n μ).sum fun _ e => e) = n + μ.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

private theorem card_support_le_pow_of_degree_bound {R : Type} [CommSemiring R] {s D : ℕ} (p : MvPolynomial (Fin s) R)
    (h : ∀ α ∈ p.support, (α.sum fun _ e => e) ≤ D) : p.support.card ≤ (D + 1) ^ s := by
  classical
  have hlt : ∀ α ∈ p.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((exponent_le_sum_exponents α i).trans (h α hα))
  calc p.support.card ≤ (Finset.univ : Finset (Fin s → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => (⟨α i % (D + 1), Nat.mod_lt _ (Nat.succ_pos D)⟩ : Fin (D + 1)))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ hαβ => Finsupp.ext fun i => ?_
        have := congrArg (fun f : Fin s → Fin (D + 1) => (f i : ℕ)) hαβ
        simp only at this
        rwa [Nat.mod_eq_of_lt (hlt α hα i), Nat.mod_eq_of_lt (hlt β hβ i)] at this
    _ = (D + 1) ^ s := by simp

variable {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}

def spec {ε : Type} (e : ε → F) : MvPolynomial (ε ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  (map (aeval e).toRingHom).comp ((sumAlgEquiv ℤ (Fin s) ε).toRingHom.comp (rename Sum.swap).toRingHom)

theorem spec_eq_map_split {ε : Type} (e : ε → F) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    spec e q = map (aeval e).toRingHom (split q) := rfl

theorem spec_X_inl {ε : Type} (e : ε → F) (v : ε) : spec (s := s) e (X (.inl v)) = C (e v) := by
  simp [spec]

theorem spec_X_inr {ε : Type} (e : ε → F) (i : Fin s) : spec e (X (.inr i)) = X i := by
  simp [spec]

theorem eval_params_vars_eq_aeval_spec {ε : Type} (e : ε → F) (T : Fin s → K) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    evaluationHom2 (algebraMap F K ∘ e) T q = aeval T (spec e q) := by
  have h : evaluationHom2 (algebraMap F K ∘ e) T = (aeval T).toRingHom.comp (spec e) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun v => ?_
    cases v with
    | inl v => simp [evaluationHom2, spec_X_inl]
    | inr i => simp [evaluationHom2, spec_X_inr]
  rw [h]
  rfl

theorem eval_univariate_eq_eval_map_spec {ε : Type} (e : ε → F) (T : Fin s → K) (Θ : K)
    (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) :
    evalCoeffPoly (algebraMap F K ∘ e) T Θ w = (w.map (spec e)).eval₂ (aeval T).toRingHom Θ := by
  rw [evalCoeffPoly, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun q => eval_params_vars_eq_aeval_spec e T q

theorem exists_minimal_subadditive_minorant {T : Fin s → K} (hT : AlgebraicIndependent F T) {Θ : K}
    {P : Polynomial (MvPolynomial (Fin s) F)} (hP : P.Monic) (hEvalZero33 : P.eval₂ (aeval T).toRingHom Θ = 0) :
    ∃ W₀ : Polynomial (MvPolynomial (Fin s) F), W₀.Monic ∧ W₀ ∣ P ∧ W₀.eval₂ (aeval T).toRingHom Θ = 0 ∧
      ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
        q = 0 := by
  let _ : Algebra (MvPolynomial (Fin s) F) K := (aeval T).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) F) K) := hT
  have : FaithfulSMul (MvPolynomial (Fin s) F) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hint : IsIntegral (MvPolynomial (Fin s) F) Θ := ⟨P, hP, hEvalZero33⟩
  refine ⟨minpoly _ Θ, minpoly.monic hint, minpoly.isIntegrallyClosed_dvd hint hEvalZero33, minpoly.aeval _ Θ,
    fun q hq hlt => ?_⟩
  by_contra h0
  exact absurd (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero h0 hq) (not_le.2 hlt)

theorem coeff_eval_zero_of_degree_lt_min {T : Fin s → K} {Θ : K} {W₀ : Polynomial (MvPolynomial (Fin s) F)}
    (hBelowFind : ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
      q = 0)
    {ε : Type} (e : ε → F) (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) (hw : w.degree < W₀.degree)
    (hScaleAux6 : evalCoeffPoly (algebraMap F K ∘ e) T Θ w = 0) (k : ℕ) : evaluationHom2 (algebraMap F K ∘ e) T (w.coeff k) = 0 := by
  have h0 := hBelowFind _ (by rwa [← eval_univariate_eq_eval_map_spec]) (Polynomial.degree_map_le.trans_lt hw)
  rw [eval_params_vars_eq_aeval_spec, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero, map_zero]

abbrev Index2 (W₀ : Polynomial (MvPolynomial (Fin s) F)) : Type := Σ k : Fin W₀.natDegree, (W₀.coeff k).support

def indexedCoeff2 (W₀ : Polynomial (MvPolynomial (Fin s) F)) : Index2 W₀ → F := fun p => (W₀.coeff p.1).coeff p.2

def liftCoeff2 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    MvPolynomial ((γ ⊕ Index2 W₀) ⊕ Fin s) ℤ :=
  ∑ α ∈ (W₀.coeff k).support.attach, X (.inl (.inr ⟨k, α⟩)) * rename Sum.inr (monomial α.1 1)

def lift {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) :
    Polynomial (MvPolynomial ((γ ⊕ Index2 W₀) ⊕ Fin s) ℤ) :=
  Polynomial.X ^ W₀.natDegree + ∑ k : Fin W₀.natDegree, Polynomial.C (liftCoeff2 W₀ k) * Polynomial.X ^ (k : ℕ)

theorem spec_liftCoeff {γ : Type} (c : γ → F) (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    spec (Sum.elim c (indexedCoeff2 W₀)) (liftCoeff2 (γ := γ) W₀ k) = W₀.coeff k := by
  have hr : (spec (Sum.elim c (indexedCoeff2 W₀))).comp
      (rename (R := ℤ) (Sum.inr : Fin s → (γ ⊕ Index2 W₀) ⊕ Fin s)).toRingHom = map (Int.castRingHom F) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp [spec_X_inr]
  have hr' : ∀ p, spec (Sum.elim c (indexedCoeff2 W₀)) (rename (Sum.inr : Fin s → (γ ⊕ Index2 W₀) ⊕ Fin s) p) =
      map (Int.castRingHom F) p := fun p => by rw [← hr]; rfl
  simp only [liftCoeff2, map_sum, map_mul, spec_X_inl, hr', map_monomial, Sum.elim_inr, indexedCoeff2, C_mul_monomial,
    map_one, mul_one]
  conv_rhs => rw [← support_sum_monomial_coeff (W₀.coeff k)]
  exact Finset.sum_attach _ (fun α => monomial α ((W₀.coeff k).coeff α))

theorem lift_monic {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) : (lift (γ := γ) W₀).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem map_spec_lift_eq {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (hMonic10 : W₀.Monic) :
    (lift (γ := γ) W₀).map (spec (Sum.elim c (indexedCoeff2 W₀))) = W₀ := by
  simp only [lift, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, spec_liftCoeff]
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (W₀.coeff i) * Polynomial.X ^ i)]
  exact hMonic10.as_sum.symm

theorem lift_specialization_degree {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (hMonic10 : W₀.Monic) :
    (lift (γ := γ) W₀).degree = W₀.degree := by
  conv_rhs => rw [← map_spec_lift_eq c hMonic10]
  exact ((lift_monic W₀).degree_map _).symm

theorem bounded_lift_coeff {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) {D N : ℕ}
    (hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ D) (hN : ∀ k, (W₀.coeff k).support.card ≤ N)
    (j : ℕ) : Bounded2 (1 + D + N + W₀.natDegree + 1) ((lift (γ := γ) W₀).coeff j) := by
  have hCoeffBound : ∀ k, Bounded2 (1 + D + N) (liftCoeff2 (γ := γ) W₀ k) := by
    intro k
    refine bounded_mono122 (by have := hN k; simp only [Finset.card_attach]; omega)
      (bounded_sum16 _ _ fun α _ => bounded_mul33 (bounded_X _) (bounded_rename24 (bounded_monomial_one3 α.1 (hD k α.1 α.2)) _))
  simp only [lift, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  refine bounded_add2 (bounded_mono122 le_rfl ?_) ?_
  · split_ifs
    · exact bounded_one _
    · exact bounded_zero _
  · simpa using bounded_sum16 (g := 1 + D + N) Finset.univ
      (fun k : Fin W₀.natDegree => if j = (k : ℕ) then liftCoeff2 (γ := γ) W₀ k else 0) fun k _ => by
        split_ifs
        · exact hCoeffBound k
        · exact bounded_zero _

theorem total_degree_option_equiv_left_symm_le {R : Type} [CommSemiring R] (V : Polynomial (MvPolynomial (Fin s) R)) {D₁ D₂ : ℕ}
    (h1 : V.natDegree ≤ D₁) (h2 : ∀ j, (V.coeff j).totalDegree ≤ D₂) :
    ((optionEquivLeft R (Fin s)).symm V).totalDegree ≤ D₁ + D₂ := by
  refine Finset.sup_le fun β hβ => ?_
  rw [← Finsupp.optionElim_some β] at hβ ⊢
  rw [← mem_support_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply] at hβ
  rw [sum_option_elim_exponents]
  have hn : V.coeff (β none) ≠ 0 := fun h0 => by simp [h0] at hβ
  exact Nat.add_le_add ((Polynomial.le_natDegree_of_ne_zero hn).trans h1) ((le_totalDegree hβ).trans (h2 _))

theorem total_degree_le_of_dvd {σ : Type} {p q : MvPolynomial σ F} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private theorem add_two_cubed_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : (b + 2) ^ 3 ≤ G b :=
  calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private theorem support_and_size_bounds_le_growth {a g s m : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (hs : s ≤ a) (hm : m ≤ g) :
    m * (2 * g + 1) ^ s ≤ G g ∧ 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ G g := by
  obtain ⟨X, hXEq⟩ : ∃ X, X = a + g + 2 := ⟨_, rfl⟩
  have hX : 2 ≤ X := by omega
  have hGAddTwoLeX : g + 2 ≤ X := by omega
  have h1 : 2 * g + 1 ≤ X ^ 2 := by
    have := Nat.mul_le_mul hGAddTwoLeX hGAddTwoLeX
    rw [sq]; nlinarith
  have hY : (2 * g + 1) ^ s ≤ X ^ (2 * a) :=
    calc (2 * g + 1) ^ s ≤ (X ^ 2) ^ s := Nat.pow_le_pow_left h1 _
      _ = X ^ (2 * s) := by rw [← pow_mul]
      _ ≤ X ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have hXPowPos : 0 < X ^ (2 * a) := Nat.pow_pos (by omega)
  have ha : 2 * a + 3 ≤ (a + 10) ^ 2 := by
    have := Nat.mul_le_mul_left (a + 10) (show 2 ≤ a + 10 by omega)
    rw [sq]; linarith
  have hXPowLeG : X ^ (2 * a + 3) ≤ G g := by
    refine le_trans (Nat.pow_le_pow_right (by omega) ha) ?_
    rw [hXEq]; exact hG.2 g
  have hXPowSplit : X ^ (2 * a + 3) = X ^ 3 * X ^ (2 * a) := by rw [pow_add, mul_comm]
  have h4 : 4 * X ≤ X ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right X (Nat.pow_le_pow_left hX 2)
  constructor
  · calc m * (2 * g + 1) ^ s ≤ X * X ^ (2 * a) := Nat.mul_le_mul (by omega) hY
      _ ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ (2 * a + 3) := hXPowSplit.symm
      _ ≤ G g := hXPowLeG
  · have e1 : 3 * X ≤ 3 * X * X ^ (2 * a) := Nat.le_mul_of_pos_right _ hXPowPos
    have e2 : X ^ (2 * a) ≤ X * X ^ (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
    have hExpEqPow2 : 4 * X * X ^ (2 * a) ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ h4
    calc 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ 3 * X + X ^ (2 * a) := by omega
      _ ≤ 4 * X * X ^ (2 * a) := by rw [show 4 * X * X ^ (2 * a) = 3 * X * X ^ (2 * a) + X * X ^ (2 * a) by ring]; omega
      _ ≤ X ^ 3 * X ^ (2 * a) := hExpEqPow2
      _ = X ^ (2 * a + 3) := hXPowSplit.symm
      _ ≤ G g := hXPowLeG

private theorem height_bound_le_growth_iterate_three_mul {a g : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) {H : ℝ} (hH : 1 ≤ H) :
    (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ (G^[3] g : ℕ) * H := by
  have hFourMulAddTwoLeG : ∀ b, 4 * (b + 2) ≤ G b := fun b => by
    refine le_trans ?_ (add_two_cubed_le_growth hG b)
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2)
  have h2g : 2 * g ≤ G g := le_trans (show 2 * g ≤ 4 * (g + 2) by omega) (hFourMulAddTwoLeG g)
  have hB : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgA : g + 2 ≤ G g := le_trans (show g + 2 ≤ 4 * (g + 2) by omega) (hFourMulAddTwoLeG g)
  have hAC : G g ≤ G (G g) := le_trans (show G g ≤ 4 * (G g + 2) by omega) (hFourMulAddTwoLeG (G g))
  have hCE : G (G g) ^ 3 ≤ G (G (G g)) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (add_two_cubed_le_growth hG (G (G g)))
  have hGProdLeIterate : G (2 * g) * (G g * G g) ≤ G^[3] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc G (2 * g) * (G g * G g) ≤ G (G g) * (G (G g) * G (G g)) := Nat.mul_le_mul hB (Nat.mul_le_mul hAC hAC)
      _ = G (G g) ^ 3 := by ring
      _ ≤ _ := hCE
  have hGProdLeIterateReal : (G (2 * g) : ℝ) * ((G g : ℝ) * G g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hGProdLeIterate
  have hAddTwoLeG : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgA
  have hB0 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have hGRealNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have e1 : (G g : ℝ) * (g + 2) ≤ G g * G g := mul_le_mul_of_nonneg_left hAddTwoLeG hGRealNonneg
  have e2 : (G g : ℝ) * (g + 2) * H ≤ G g * G g * H := mul_le_mul_of_nonneg_right e1 (by linarith)
  have hExpEqPow2 : (G g : ℝ) * 1 ≤ G g * H := mul_le_mul_of_nonneg_left hH hGRealNonneg
  have hinner : 1 + (G g : ℝ) * (1 + g * H) ≤ (G g * G g) * H := by nlinarith
  calc (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ G (2 * g) * ((G g * G g) * H) :=
        mul_le_mul_of_nonneg_left hinner hB0
    _ = (G (2 * g) * (G g * G g)) * H := by ring
    _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right hGProdLeIterateReal (by linarith)

end BoundedStablyMinimalRelation

open BoundedStablyMinimalRelation in
theorem growth_implies_bounded_adjunction : GrowthImpliesBoundedAdjunction := by
  intro a G hG hQ hF F K γ _ _ _ _ _ s g c T Θ W H hs hγ hGAux hB hH hc hT hRoot _
  classical
  set P₀ := W.map (spec c) with hP₀
  have hPZeroMonic : P₀.Monic := hGAux.map _
  have hPZeroEval : P₀.eval₂ (aeval T).toRingHom Θ = 0 := by rw [← eval_univariate_eq_eval_map_spec]; exact hRoot
  obtain ⟨W₀, hWZeroAux2, hdvd, hWZeroAux, hBelowFind⟩ := exists_minimal_subadditive_minorant hT hPZeroMonic hPZeroEval
  have hPZeroDegree : P₀.natDegree ≤ g := Polynomial.natDegree_map_le.trans hB.1
  have hm : W₀.natDegree ≤ g := (Polynomial.natDegree_le_of_dvd hdvd hPZeroMonic.ne_zero).trans hPZeroDegree
  set P := (optionEquivLeft F (Fin s)).symm P₀ with hP
  set V := (optionEquivLeft F (Fin s)).symm W₀ with hV
  have hP0 : P ≠ 0 := by
    intro h0
    exact hPZeroMonic.ne_zero ((optionEquivLeft F (Fin s)).symm.injective (h0.trans (map_zero _).symm))
  have hVDvdP : V ∣ P := map_dvd _ hdvd
  have hPdeg : P.totalDegree ≤ 2 * g := by
    refine (total_degree_option_equiv_left_symm_le P₀ hPZeroDegree (D₂ := g) fun j => ?_).trans (by omega)
    rw [hP₀, Polynomial.coeff_map, spec_eq_map_split]
    exact (total_degree_map_le16 _ _).trans ((totalDegree_split_le _).trans (hB.2 j).1)
  have hVCoeffEq : ∀ k α, V.coeff (Finsupp.optionElim k α) = (W₀.coeff k).coeff α := by
    intro k α
    rw [← optionEquivLeft_coeff_coeff, hV, AlgEquiv.apply_symm_apply]
  have hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ 2 * g := by
    intro k α hα
    have hα' : Finsupp.optionElim k α ∈ V.support := by
      rw [mem_support_iff, hVCoeffEq]; exact mem_support_iff.1 hα
    have := (le_totalDegree hα').trans ((total_degree_le_of_dvd hVDvdP hP0).trans hPdeg)
    rw [sum_option_elim_exponents] at this
    omega
  have hN : ∀ k, (W₀.coeff k).support.card ≤ (2 * g + 1) ^ s := fun k => card_support_le_pow_of_degree_bound _ (hD k)
  obtain ⟨hGrowthBound, hsize⟩ := support_and_size_bounds_le_growth hG hs hm
  have hSumHeightLe : ∑ l, ht (c l) ≤ g * H := by
    calc ∑ l, ht (c l) ≤ (Finset.univ : Finset γ).card • H := Finset.sum_le_card_nsmul _ _ _ fun l _ => hc l
      _ = card γ * H := by rw [nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have hPCoeffHeightBound : ∀ β, ht (P.coeff β) ≤ G g * (1 + g * H) := by
    intro β
    rw [← Finsupp.optionElim_some β, ← optionEquivLeft_coeff_coeff, hP, AlgEquiv.apply_symm_apply, hP₀,
      Polynomial.coeff_map, spec_eq_map_split, coeff_map]
    refine (hQ g F γ c _ ⟨(split (W.coeff (β none))).coeff β.some, 1, bounded_coeff_split (hB.2 _) _,
      bounded_one g, by simp, by simp⟩).trans ?_
    have hGRealNonneg2 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    gcongr
  have hVFactorBound := hF (2 * g) F (Option (Fin s)) P V (G g * (1 + g * H)) (by simp; omega) hP0 hPdeg hPCoeffHeightBound hVDvdP
    ⟨Finsupp.optionElim W₀.natDegree 0, by rw [hVCoeffEq, hWZeroAux2.coeff_natDegree]; simp⟩
  refine ⟨Index2 W₀, inferInstance, indexedCoeff2 W₀, lift W₀, lift_monic W₀, ?_, ⟨?_, fun j => ?_⟩, fun p => ?_, ?_,
    fun w hw hScaleAux6 k => ?_, fun δ' d' w hw hScaleAux6 k => ?_⟩
  · calc card (Index2 W₀) = ∑ k : Fin W₀.natDegree, (W₀.coeff k).support.card := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ _k : Fin W₀.natDegree, (2 * g + 1) ^ s := Finset.sum_le_sum fun k _ => hN k
      _ = W₀.natDegree * (2 * g + 1) ^ s := by simp
      _ ≤ G g := hGrowthBound
  · rw [Polynomial.natDegree_eq_of_degree_eq (lift_specialization_degree c hWZeroAux2)]
    omega
  · exact bounded_mono122 (by omega) (bounded_lift_coeff W₀ hD hN j)
  · rw [indexedCoeff2, ← hVCoeffEq]
    exact (hVFactorBound _).trans (height_bound_le_growth_iterate_three_mul hG hH)
  · rw [eval_univariate_eq_eval_map_spec, map_spec_lift_eq c hWZeroAux2]; exact hWZeroAux
  · exact coeff_eval_zero_of_degree_lt_min hBelowFind _ w (hw.trans_eq (lift_specialization_degree c hWZeroAux2)) hScaleAux6 k
  · refine coeff_eval_zero_of_degree_lt_min hBelowFind _ w (hw.trans_eq ?_) hScaleAux6 k
    rw [(lift_monic W₀).degree_map, lift_specialization_degree c hWZeroAux2]

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
