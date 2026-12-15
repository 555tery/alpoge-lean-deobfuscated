/- Reading edition
Computes how the Witt derivation acts on embedded trivariate polynomials and first Witt
coordinates in characteristic p, then relates homogeneous scaling and dehomogenized
evaluations to prove a Witt lift nonvanishing criterion.
-/

import P.Arithmetic.W.WittSystemEmbeddingCompatibility
import P.Arithmetic.W.WeightedHomogeneityOfWittProjection
import P.Arithmetic.B.BivariateHomogeneousBezoutSplit

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem isWeightedHomogeneous_rename {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra hNonzero
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact hNonzero (by rw [← hu, weight_map_domain4]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem injective_pair_zero : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem isWeightedHomogeneous_embedZero {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (hMul7 a j : ℤ)) e) :
    (renameToZerothCoordinates K h).IsWeightedHomogeneous (fun v => (hWidth a p v : ℤ)) e :=
  isWeightedHomogeneous_rename (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [hWidth])

theorem pderiv_zero_embedZero (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (renameToZerothCoordinates K h) = renameToZerothCoordinates K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename injective_pair_zero i h

theorem pderiv_one_embedZero (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (renameToZerothCoordinates K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (renameToZerothCoordinates K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [renameToZerothCoordinates]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [renameToZerothCoordinates, MvPolynomial.pderiv_X]

theorem pderiv_pow_prime (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : hInitialBound3 K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem wittDeriv_embedZero (p : ℕ) (h : MvPolynomial (Fin 3) K) : twistedDerivation p K (renameToZerothCoordinates K h) = renameToZerothCoordinates K (MvPolynomial.pderiv 1 h) := by
  rw [wittDeriv_apply, pderiv_zero_embedZero, pderiv_one_embedZero, mul_zero, sub_zero]

theorem wittDeriv_first_witt_coord (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (hPderiv3 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    twistedDerivation p K (∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0) =
      -(renameToZerothCoordinates K f ^ (p - 1) * twistedDerivation p K (renameToZerothCoordinates K f)) := by
  rw [wittDeriv_embedZero, wittDeriv_apply]
  simp only [map_add, Derivation.leibniz, pderiv_zero_embedZero, pderiv_one_embedZero, hPderiv3, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, pderiv_pow_prime]
  simp [renameToZerothCoordinates]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem isHomogeneous_coeff_derivative {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : BinaryPolynomial K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_derivative_eq_zero_of_lt {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem eval_homogeneous_factor_fst {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (weight_one_fin_two d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem eval2_weighted_factor_fst {H : (BinaryPolynomial K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [eval_homogeneous_factor_fst hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem evalRingHom_comp_dehomog (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem dehomogenize_eval (Δ : BinaryPolynomial K) (t0 : K) : (dehomogenize2 Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (evalRingHom_comp_dehomog t0) Δ

theorem eval2_dehomogPoly (H : (BinaryPolynomial K)[X]) (t0 s0 : K) :
    evalBivariate8 (dehomogenizePermuted H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [evalBivariate8, dehomogenizePermuted, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    evalRingHom_comp_dehomog, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem eval_embedZero_toTrivariate (ξ : Fin 3 × Fin 2 → K) (H : (BinaryPolynomial K)[X]) :
    MvPolynomial.eval ξ (renameToZerothCoordinates K (embedCurveThreeVars H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [renameToZerothCoordinates, MvPolynomial.eval_rename, embedCurveThreeVars, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem pderiv_one_rename_zero_two (c : BinaryPolynomial K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem pderiv_one_toTrivariate (H : (BinaryPolynomial K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (embedCurveThreeVars H) = embedCurveThreeVars (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [embedCurveThreeVars, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [embedCurveThreeVars, embedCurveThreeVars, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_one_rename_zero_two, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem polynomial_identities : PolynomialIdentities := by
  intro p _ K _ _ a N latticePoly C0 b ξ hLift hhom hCover hFormAux
  obtain ⟨α, β, lam, hD⟩ := hLift.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hMapConstCoeff := map_embed_curve_three_vars (wittConstCoeff (p := p) (K := K)) latticePoly
  have hf : (MvPolynomial.map wittConstCoeff (embedCurveThreeVars latticePoly)).IsWeightedHomogeneous (fun j => (hMul7 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (weighted_homogeneous_intCast_iff _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have hPderivSum : ternaryWittCoeff p K latticePoly 1 = ∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff (embedCurveThreeVars latticePoly)) ^ p) *
      MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0 := hLift.hWLowerBound
  have h1 : (hMul7 a 1 : ℤ) = a := by simp [hMul7]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hMapConstCoeff, hPderivSum]
    exact wittDeriv_first_witt_coord p _ C0 hLift.hPderivC
  · rw [← hMapConstCoeff, wittDeriv_embedZero, ← weighted_homogeneous_intCast_iff]
    have h := isWeightedHomogeneous_embedZero (p := p) (pderiv_is_weighted_homogeneous hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← hMapConstCoeff, ← weighted_homogeneous_intCast_iff]
    exact isWeightedHomogeneous_embedZero hf
  · rw [hPderivSum, ← weighted_homogeneous_intCast_iff]
    refine MvPolynomial.IsWeightedHomogeneous.add (weighted_homogeneous_sum _ _ fun j _ => ?_) ?_
    · have h := (isWeightedHomogeneous_embedZero (p := p) ((pderiv_is_weighted_homogeneous hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (hWidth a p v : ℤ)) (j, 1))
      convert h using 1
      simp [hWidth]
      ring
    · exact isWeightedHomogeneous_embedZero ((weighted_homogeneous_intCast_iff _ _ _).2 hLift.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have hMappedCoeffCond : ∀ i, (latticePoly.map (MvPolynomial.map wittConstCoeff)).coeff i ≠ 0 →
        ((latticePoly.map (MvPolynomial.map wittConstCoeff)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have hILeN : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a hILeN⟩
      rw [← Nat.mul_sub]
      exact hG.hom i hILeN
    have hDerivativeCoeffCond : ∀ i, (derivative (latticePoly.map (MvPolynomial.map wittConstCoeff))).coeff i ≠ 0 →
        ((derivative (latticePoly.map (MvPolynomial.map wittConstCoeff))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨isHomogeneous_coeff_derivative hG i, not_lt.1 fun h => hi (coeff_derivative_eq_zero_of_lt hG i h)⟩
    have hat : evalBivariate8 (dehomogenizePermuted (latticePoly.map (MvPolynomial.map wittConstCoeff))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_embedZero_toTrivariate, hy, eval2_weighted_factor_fst hMappedCoeffCond hx] at h0
      rw [eval2_dehomogPoly]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (dehomogenize2 (normInAdjoinRoot (latticePoly.map (MvPolynomial.map wittConstCoeff)) (derivative (latticePoly.map (MvPolynomial.map wittConstCoeff))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [dehomogenize_eval]
      rw [eval_homogeneous_factor_fst hFormAux hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [wittDeriv_embedZero, pderiv_one_toTrivariate, eval_embedZero_toTrivariate, hy, eval2_weighted_factor_fst hDerivativeCoeffCond hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← eval2_dehomogPoly, dehomogenizePermuted, ← Polynomial.derivative_map, ← dehomogenizePermuted]
    obtain ⟨q, hq⟩ := hCover.hb
    have hE := congrArg (fun u : K[X][X] => evalBivariate8 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [evalBivariate8, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end ArithmeticCore.D
