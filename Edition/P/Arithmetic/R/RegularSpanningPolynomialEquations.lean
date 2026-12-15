/- Reading edition
Encodes regularity of a scaled tangent point plus spanning of chosen tangent directions as
solvability of explicit integer polynomial equations in witness variables, with explicit
coefficient size bounds feeding the specialisation estimate.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfaces
public import P.Arithmetic.B.BorderedDeterminantsAndSurjectivity
public import P.Arithmetic.L.LogDerivativeLinearityAndSize
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta.PolynomialBoundProperties
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SumLift (log_deriv_direction_sum_elim_eq_add_sum log_deriv_left_linear_comb liftedLogDerivNumerator eval_log_deriv_numerator sized_log_deriv_numerator
  eval_coeff_poly_lift sized_lift)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic (Sized2 sized_derivative)
open Fintype (card)
open scoped Matrix

namespace SpanningEquations

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem aeval_subst_eq_eval_coeff_poly {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = evalCoeffPoly q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalCoeffPoly]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [evaluationHom2]) fun i => ?_
    rcases i with k | j <;> simp [evaluationHom2]
  · simp

theorem bounded_subst_of_sized (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : Sized2 d b f) : Bounded2 (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := bounded_sum14 (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      polynomial_bound_mono (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (bounded_mul44 (bounded_rename25 (hf.2 k) _) (bounded_pow (bounded_X θ) k))
  rw [Finset.card_range] at this
  exact polynomial_bound_mono (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem regular_iff_eval_zero_and_prod_ne_zero2 : 𝒮.Regular2 c t ϑ ↔ evalCoeffPoly c t ϑ 𝒮.W = 0 ∧
    evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (evalCoeffPoly c t ϑ (𝒮.A l) * evalCoeffPoly c t ϑ 𝒮.B) ≠ 0 := by
  simp only [ScaledEmbedding.Regular2, ScaledEmbedding.coord2, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def directionMatrixEntry (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.logDeriv4 c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem log_deriv_direction_eq_matrix_sum (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, directionMatrixEntry 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [log_deriv_direction_sum_elim_eq_add_sum, log_deriv_left_linear_comb, Fintype.sum_sum_type]
  simp only [directionMatrixEntry, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem spanning_iff_mul_vec_surjective (z : Fin (card σ) → γ → S) : 𝒮.TangentDirectionsSpan c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => directionMatrixEntry 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, log_deriv_direction_eq_matrix_sum]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [log_deriv_direction_eq_matrix_sum, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem surjective_iff_row_scaled {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev SpanWitnessVars (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev SpanSystemVars (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (IntegralVars γ σ s r n ⊕ SpanWitnessVars σ s)

def paramVar : Fin s → SpanSystemVars γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def thetaVar : SpanSystemVars γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def directionPoly : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (SpanSystemVars γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def int_matrix_ext_of_mod_mul_vec [Fintype γ] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (SpanSystemVars γ σ s r n) ℤ :=
  subst paramVar thetaVar (liftedLogDerivNumerator 𝒮 Sum.inl (directionPoly p) (.inl i))

def regularityGuard (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) : MvPolynomial (SpanSystemVars γ σ s r n) ℤ :=
  subst paramVar thetaVar (SumLift.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (SumLift.lift Sum.inl (𝒮.A l) * SumLift.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (SpanSystemVars γ σ s r n) ℤ
  | .inl _ => subst paramVar thetaVar (SumLift.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * regularityGuard 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, int_matrix_ext_of_mod_mul_vec 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (u : IntegralVars γ σ s r n → S)
  (w : SpanWitnessVars σ s → S)

omit [Field S] in
theorem elim_comp_paramVar : Sum.elim c (Sum.elim u w) ∘ paramVar = basePointCoords u := rfl

omit [Field S] in
theorem elim_rootVariable : Sum.elim c (Sum.elim u w) thetaVar = rootValue u := rfl

theorem aeval_subst_lift (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst paramVar thetaVar (SumLift.lift Sum.inl f)) =
      evalCoeffPoly c (basePointCoords u) (rootValue u) f := by
  rw [aeval_subst_eq_eval_coeff_poly, eval_coeff_poly_lift]
  rfl

theorem aeval_guardPoly : aeval (Sum.elim c (Sum.elim u w)) (regularityGuard 𝒮) =
    evalCoeffPoly c (basePointCoords u) (rootValue u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalCoeffPoly c (basePointCoords u) (rootValue u) (𝒮.A l) * evalCoeffPoly c (basePointCoords u) (rootValue u) 𝒮.B) := by
  simp only [regularityGuard, map_mul, map_prod, aeval_subst_lift]

theorem aeval_matrixEntry [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : evalCoeffPoly c (basePointCoords u) (rootValue u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : evalCoeffPoly c (basePointCoords u) (rootValue u) (𝒮.A (.inl i)) ≠ 0) (hB : evalCoeffPoly c (basePointCoords u) (rootValue u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (int_matrix_ext_of_mod_mul_vec 𝒮 i p) =
      evalCoeffPoly c (basePointCoords u) (rootValue u) (Polynomial.derivative 𝒮.W) *
        evalCoeffPoly c (basePointCoords u) (rootValue u) (𝒮.A (.inl i)) * evalCoeffPoly c (basePointCoords u) (rootValue u) 𝒮.B *
          directionMatrixEntry 𝒮 c (basePointCoords u) (rootValue u) (directionVectors u) p (.inl i) := by
  have h := eval_log_deriv_numerator 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (basePointCoords u) (rootValue u) (directionPoly p) (.inl i) hW hA hB
  rw [int_matrix_ext_of_mod_mul_vec, aeval_subst_eq_eval_coeff_poly, elim_comp_paramVar, elim_rootVariable, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [directionMatrixEntry, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [directionPoly, evaluationHom2, directionVectors]
  · simp only [directionMatrixEntry, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [directionPoly, evaluationHom2, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (u : IntegralVars γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem regular_factors_ne_zero {t : Fin s → S} {ϑ : S} (h : 𝒮.Regular2 c t ϑ) :
    evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, evalCoeffPoly c t ϑ (𝒮.A l) ≠ 0 ∧ evalCoeffPoly c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem regular_spanning_iff_exists_witness : (𝒮.Regular2 c (basePointCoords u) (rootValue u) ∧ 𝒮.TangentDirectionsSpan c (basePointCoords u) (rootValue u) (directionVectors u)) ↔
    ∃ w : SpanWitnessVars σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, hRegAux⟩
    have hRegEquiv := (regular_iff_eval_zero_and_prod_ne_zero2 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := regular_factors_ne_zero 𝒮 c hreg
    rw [spanning_iff_mul_vec_surjective, surjective_iff_row_scaled _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, BorderedMatrixIdentities.mul_vec_surjective_iff_right_inverse] at hRegAux
    obtain ⟨R, hR⟩ := hRegAux
    refine ⟨Sum.elim (fun _ => (evalCoeffPoly c (basePointCoords u) (rootValue u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalCoeffPoly c (basePointCoords u) (rootValue u) (𝒮.A l) * evalCoeffPoly c (basePointCoords u) (rootValue u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, aeval_subst_lift]
      exact hRegEquiv.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_guardPoly, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ hRegEquiv.2, sub_self]
    · have e := fun p => aeval_matrixEntry 𝒮 c u (Sum.elim (fun _ => (evalCoeffPoly c (basePointCoords u) (rootValue u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (evalCoeffPoly c (basePointCoords u) (rootValue u) (𝒮.A l) *
          evalCoeffPoly c (basePointCoords u) (rootValue u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have hEntry := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
      simp only [Matrix.of_apply] at hEntry
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, hEntry]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, aeval_subst_lift] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_guardPoly, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (regular_iff_eval_zero_and_prod_ne_zero2 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := regular_factors_ne_zero 𝒮 c hreg
    rw [spanning_iff_mul_vec_surjective, surjective_iff_row_scaled _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, BorderedMatrixIdentities.mul_vec_surjective_iff_right_inverse]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => aeval_matrixEntry 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section TranscendenceBasisAlgSize
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem bounded_sub {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q) :
    Bounded2 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add2 hP (bounded_neg2 hQ)

omit [Fintype γ] [Fintype σ] in
theorem bounded_one {τ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial τ ℤ) := by
  simpa using bounded_c_of_nat_abs_le (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem bounded_directionPoly (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    Bounded2 (g + 1) (directionPoly (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact polynomial_bound_mono (by omega) (bounded_X _)
  · exact bounded_zero _
  · exact bounded_zero _
  · simp only [directionPoly, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact bounded_one _
    · exact bounded_zero _

omit [Fintype γ] in
theorem bounded_subst_lift {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized2 g g f) :
    Bounded2 (4 * g + 1) (subst (paramVar (σ := σ) (r := r) (n := n)) thetaVar (SumLift.lift Sum.inl f)) :=
  polynomial_bound_mono (by omega) (bounded_subst_of_sized _ _ (sized_lift Sum.inl_injective hf))

omit [Fintype γ] in
theorem bounded_subst_lift_of_sized {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized2 g g f) :
    Bounded2 (4 * g + 1)
      (subst (paramVar (σ := σ) (r := r) (n := n)) thetaVar (SumLift.lift Sum.inl (Polynomial.derivative f))) :=
  polynomial_bound_mono (by omega) (bounded_subst_of_sized _ _ (sized_lift Sum.inl_injective (sized_derivative hf)))

omit [Fintype γ] in
theorem bounded_guardPoly (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) :
    Bounded2 ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (regularityGuard (n := n) 𝒮) := by
  rw [regularityGuard, map_mul, map_prod]
  simp_rw [map_mul]
  have := bounded_prod17 Finset.univ _ fun l _ =>
    bounded_mul44 (bounded_subst_lift (σ := σ) (r := r) (n := n) (hA l)) (bounded_subst_lift hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact bounded_mul44 (bounded_subst_lift_of_sized hW) this

theorem bounded_matrixEntry (hγ : card γ ≤ g) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : Bounded2 (16 * g + s + 21) (int_matrix_ext_of_mod_mul_vec (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, Sized2 g g f → Sized2 (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => polynomial_bound_mono (by omega) (hf.2 k)⟩
  have h := bounded_subst_of_sized (paramVar (σ := σ) (r := r) (n := n)) thetaVar
    (sized_log_deriv_numerator 𝒮 Sum.inl_injective (bounded_directionPoly p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact polynomial_bound_mono (by omega) h

variable [DecidableEq σ]

theorem bounded_spanning_equations (hγ : card γ ≤ g) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : Bounded2 (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine polynomial_bound_mono ?_ (bounded_subst_lift (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := bounded_sub
      (bounded_mul44 (bounded_X (.inr (.inr (.inl ())) : SpanSystemVars γ σ s r n)) (bounded_guardPoly 𝒮 hW hB hA))
      (bounded_one _)
    refine polynomial_bound_mono ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := bounded_sum14 Finset.univ _ fun p _ =>
      bounded_mul44 (bounded_matrixEntry 𝒮 hγ hW hB hA i p) (bounded_X (.inr (.inr (.inr (p, i'))) : SpanSystemVars γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : Bounded2 (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (SpanSystemVars γ σ s r n) ℤ) := by
      split_ifs
      · exact bounded_one _
      · exact bounded_zero _
    refine polynomial_bound_mono ?_ (bounded_sub hs hc)
    nlinarith

end TranscendenceBasisAlgSize

end SpanningEquations

open SpanningEquations in
theorem regular_spanning_definable : regularSpanningDefinable := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨SpanWitnessVars σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => polynomial_bound_mono (hN.trans hX) (bounded_spanning_equations 𝒮 hγ hW hB hA j), fun S _ _ c u => regular_spanning_iff_exists_witness 𝒮 c u⟩
  simp only [SpanWitnessVars, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
