/- Reading edition
Combines polynomial size bounds, complementary exponent identities and substitution
formulas to establish evaluation identities for stage matrices, Jacobians and chart
equations.
-/

import P.Arithmetic.C.ClearedStageSectionPolynomials

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ClearedStageSections

namespace StageCoordinateProductBound

variable {σ : Type}

theorem bounded_mono162 (hL : PolynomialBoundProperties) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem bounded_X (hL : PolynomialBoundProperties) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem bounded_mul38 (hL : PolynomialBoundProperties) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem bounded_pow (hL : PolynomialBoundProperties) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, hLProp2, -⟩ := hL σ σ g 0 P 0
  exact hLProp2 hP k

theorem bounded_prod_of_card_le2 {τ : Type} (hL : PolynomialBoundProperties) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, Bounded2 1 (F i)) : Bounded2 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hLProp, -⟩ := hL σ τ 1 1 0 0
  have h := (hLProp t F hF).2
  rw [mul_one] at h
  exact bounded_mono162 hL ht h

theorem weighted_exponent_sum_le_fourth_power {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end StageCoordinateProductBound

open StageCoordinateProductBound in
theorem stage_coordinate_product_bound : StageCoordinateProductBound := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : Bounded2 (s + r) (∏ l, coord2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    bounded_prod_of_card_le2 hL Finset.univ _ (by simp) fun l _ => bounded_X hL _
  have hd : Bounded2 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, triangular (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    bounded_prod_of_card_le2 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [triangular, le_refl, ↓reduceIte]
      exact bounded_X hL _
  unfold stageProductPoly
  exact bounded_mono162 hL (weighted_exponent_sum_le_fourth_power (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (bounded_mul38 hL (bounded_pow hL hc D) (bounded_pow hL hd _))

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

theorem section_polynomial_bounds : ClearedStageNumeratorBounds := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs hStepError hra hl hi productConfig hcol hAux5
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (hStepError j f q)
  · rcases o with _ | j
    · exact hF _ _ (productConfig f)
    · exact hF _ _ (hAux5 j f)

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

private theorem prod_pow_complement_mul_prod_pow {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem cancel_complementary_power_product : ComplementaryPowerCancellation := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prod_pow_complement_mul_prod_pow F N k hk, hE, mul_one]

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

namespace StageFactorEvaluation

theorem eval_stage_factor_entry {s r : ℕ} {φ γ R : Type} [CommRing R] (P : Wiring s r φ) (c : γ → R)
    (x : SectionInputIndex s r φ → R) (z : SystemData2 s r φ R)
    (hν : ∀ l k, z.ν l k = evalParamsVars c x (tangentVariable l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    evalParamsVars c x (P.eventual_base_mem (genericRepresentatives (γ := γ)) j l k) = P.eventual_base_mem z j l k := by
  unfold Wiring.eventual_base_mem
  split_ifs <;> simp [genericRepresentatives, hν]

end StageFactorEvaluation

theorem stage_factor_and_det_evaluation : StageFactorEvaluation := by
  intro s r φ γ R _ P c x z hν
  refine ⟨StageFactorEvaluation.eval_stage_factor_entry P c x z hν, fun j => ?_⟩
  rw [stageMinorDet, RingHom.map_det]
  congr 1
  ext a b
  simp [StageFactorEvaluation.eval_stage_factor_entry P c x z hν]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ClearedStageSections
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

namespace DependentJacobianSpecialization

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev stageFactor : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ SectionInputIndex s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem subst_add2 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem subst_mul3 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_subst_eq_eval_rename_stage_factor2 (c : γ → R) (x : SectionInputIndex s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => evalParamsVars c x (coord2 l)) (subst c P) =
      evalParamsVars c x (rename stageFactor (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, evalParamsVars]
  | add p q hp hq => simp only [subst_add2, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [subst_mul3, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, evalParamsVars, coord2, stageFactor]

theorem eval_pderiv_subst_eq_eval_rename (c : γ → R) (x : SectionInputIndex s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => evalParamsVars c x (coord2 l)) (pderiv (Sum.inr j) (subst c P)) =
      evalParamsVars c x (rename stageFactor (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst_add2, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => evalParamsVars c x (coord2 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        evalParamsVars c x (rename stageFactor (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, evalParamsVars, coord2, stageFactor, pderiv_X, Pi.single_apply]
    simp only [subst_mul3, map_mul, pderiv_mul, map_add, hp, hX, eval_subst_eq_eval_rename_stage_factor2]

end DependentJacobianSpecialization

open DependentJacobianSpecialization in
theorem dependent_jacobian_specialization : DependentJacobianSpecialization := by
  intro s r φ R _ 𝓛 c x
  simp only [jacobianDet9, jacobianDetPoly]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact eval_pderiv_subst_eq_eval_rename c x j (𝓛.ρ i)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ClearedStageSections
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

namespace DifferenceChartEquationEvaluation

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_subst_eq_eval_rename_stage_factor2 (c : γ → R) (x : SectionInputIndex s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = evalParamsVars c x (coord2 (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = evalParamsVars c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (evalParamsVars c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → SectionInputIndex s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [evalParamsVars]) fun i => by
      rcases i with g | l
      · simp [evalParamsVars]
      · simp [hw l, coord2, evalParamsVars]
  exact RingHom.congr_fun h Q

theorem pderiv_subst_X [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderiv_subst [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderiv_subst_X c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end DifferenceChartEquationEvaluation

open DifferenceChartEquationEvaluation in
theorem difference_chart_equation_evaluation : DifferenceChartEquationEvaluation := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_subst_eq_eval_rename_stage_factor2 c x z.x hx (𝓛.ρ i)
  · simp only [differenceChartEquations, tangentEquation, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderiv_subst, eval_subst_eq_eval_rename_stage_factor2 c x z.x hx]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ClearedStageSections

namespace ShapeDenominatorClearing

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_pow_indicator {α : Type} [CommMonoid α] (F : FactorIndex s r φ → α) (a : FactorIndex s r φ)
    (n : ℕ) : ∏ x, F x ^ of_single a n x = F a ^ n := by
  simp [of_single, pow_ite]

theorem prod_pow_shape_exponent {α : Type} [CommMonoid α] (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ)
    (F : FactorIndex s r φ → α) :
    ∏ x, F x ^ numeratorExponents P j f x = F (unitFactorIndex (P.shape f).real) * ∏ i, F (radialFactorIndex j f i) := by
  simp only [numeratorExponents, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_pow_indicator]
  rw [Finset.prod_comm]
  simp only [prod_pow_indicator, pow_one]

omit [Fintype φ] in
theorem shapeExponent_le (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ) (x : FactorIndex s r φ) :
    numeratorExponents P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : FactorIndex s r φ, of_single a 1 x ≤ 1 := fun a => by
    unfold of_single; split_ifs <;> simp
  simp only [numeratorExponents, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end ShapeDenominatorClearing

open ShapeDenominatorClearing in
theorem shape_denominator_clearing : ShapeDenominatorClearing := by
  intro hFractionRing hFApplied s r D W T θ e t g φ _ _ P 𝓛 hLevelSet R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * evalParamsVars c x (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)) = 0
    simp [scaledPoly, kindOneTerm, hk']
  · show evalParamsVars c x (triangular j f q) = 0
    simp [triangular, not_le.mpr hq]
  set F : FactorIndex s r φ → R := fun i => evalParamsVars c x (stageFactorPoly P 𝓛 i)
  have hE : E * ∏ i, F i ^ denominatorExponent4 g = 1 := by
    rw [← hden, mul_comm]
    simp [boundaryFactor, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := hLevelSet; omega
  have hk : ∀ i, numeratorExponents P j f i ≤ denominatorExponent4 g := fun i =>
    (shapeExponent_le P j f i).trans (by unfold denominatorExponent4; nlinarith)
  have hfr : ∀ (k : FactorIndex s r φ → ℕ) a,
      evalParamsVars c x (scaledPoly P 𝓛 g k a) = evalParamsVars c x a * ∏ i, F i ^ (denominatorExponent4 g - k i) := by
    intro k a
    simp only [scaledPoly, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (triangularMatrix 𝓛 j f).map (evalParamsVars c x)
  set M := (scaledWiringMatrix P 𝓛 j f).map (evalParamsVars c x)
  have hDetAux4 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show evalParamsVars c x (triangular j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [triangular, hki']
  have hDenom : ∏ i, F i ^ numeratorExponents P j f i = evalParamsVars c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * B.det := by
    rw [prod_pow_shape_exponent, hDetAux4]; rfl
  set w := E * ∏ i, F i ^ (denominatorExponent4 g - numeratorExponents P j f i) with hw
  have hwu : w * (evalParamsVars c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * B.det) = 1 := by
    have := hFractionRing R (FactorIndex s r φ) F (denominatorExponent4 g) (numeratorExponents P j f) E 1 hk hE
    rwa [one_mul, hDenom] at this
  have hAddBound2 : (scaledWiringMatrix P 𝓛 j f * (triangularMatrix 𝓛 j f).adjugate).map (evalParamsVars c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (evalParamsVars c x) _
  have hcol : ∀ i, evalParamsVars c x (shapeNumeratorPoly P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * evalParamsVars c x (kindOneTerm P j f i) * B.det := by
    intro i
    rw [shapeNumeratorPoly, map_sub, map_mul, map_mul, map_intCast, map_prod, hDetAux4, ← hAddBound2]
    rfl
  have hY : ∀ i, E * evalParamsVars c x (scaledPoly P 𝓛 g (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l i)) =
      w * evalParamsVars c x (shapeNumeratorPoly P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have hMemRadical : ∀ i, E * evalParamsVars c x (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)) =
      evalParamsVars c x (kindOneTerm P j f i) := by
    intro i
    have := hFractionRing R (FactorIndex s r φ) F (denominatorExponent4 g) 0 E (evalParamsVars c x (kindOneTerm P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have hMatrixEntry : M l k = evalParamsVars c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * evalParamsVars c x (size (P.shape f).real) ^
      P.σ j k * P.eventual_base_mem (clearedRepresentatives P 𝓛 D W T e t g c x E) j l k := by
    show evalParamsVars c x (scaledWiringMatrix P 𝓛 j f l k) = _
    simp only [scaledWiringMatrix, map_mul, map_pow]
    rw [(hFApplied s r φ 𝓛.γ R P c x (clearedRepresentatives P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show evalParamsVars c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * evalParamsVars c x (size (P.shape f).real) ^ P.σ j k *
      P.eventual_base_mem (clearedRepresentatives P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (evalParamsVars c x (exists_uniform_multiplier_of_lifts (P.shape f).real) *
      (E * evalParamsVars c x (scaledPoly P 𝓛 g (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * evalParamsVars c x (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)))) * B i k
  simp only [hY, hMemRadical, hcol, ← hMatrixEntry]
  have key : ∀ i, (evalParamsVars c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * evalParamsVars c x (kindOneTerm P j f i) * B.det)) +
      ((P.shape f).e l : R) * evalParamsVars c x (kindOneTerm P j f i)) * B i k =
      evalParamsVars c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * evalParamsVars c x (kindOneTerm P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end ArithmeticCore.FixedDegree2

end
