/- Reading edition
Constructs polynomial formulas for Witt coordinate inversion by clearing powers of the
reduced Jacobian determinant from Newton solutions and bounding their degrees.
-/

import P.Vojta.P.PolynomialAndFractionFieldFiltrations
import P.Vojta.F.FilteredWittNewtonRecursion

section

noncomputable section

namespace ArithmeticCore.V.FourPointHypotheses

open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.AuxVar.ImplicitWittCoordinateExpansion
open ArithmeticCore.UniformSelection.WittPolynomialInputs (evalWittPolynomial)
open ArithmeticCore.V.FourPointHypotheses.FiltrationTools

section HeightEstimates2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem map_jacobian_det_eq_reduced_jacobian_det (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (residueJacobian p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem chart_weight_pos {m : ℕ} (v : Fin s × Fin m) : 0 < chartVariableWeight p v := by
  unfold chartVariableWeight
  have := (Fact.out : p.Prime).pos
  positivity

private theorem total_degree_reduced_jacobian_le {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (residueJacobian p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((totalDegree_pderiv_le13 l (f i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem algebra_map_pre_of_exists {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem pre_zero_of_injective {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebra_map_pre_of_exists ⟨0, map_zero _⟩, map_zero])

end HeightEstimates2

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem newton_solution_coeff_bound {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (residueJacobian p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    inverseWittCoeff (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (weightedPolynomialFiltration2 (trivialFiltration (FractionRing (MvPolynomial (Fin (t + 1)) K))) (chartVariableWeight p) 1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      inverseWittCoeff (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (weightedPolynomialFiltration2 (denominatorFiltration (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (residueJacobian p f).det)
          (chartVariableWeight p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      inverseWittCoeff (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (weightedPolynomialFiltration2 (weightFiltration (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (residueJacobian p f).det hΔ)
          (chartVariableWeight p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (residueJacobian p f).det with hDeltaDef2
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hDNeZero : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (ChartPolynomial F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (ChartPolynomial F (t + 1) m)).injective p
  set S := ChartPolynomial F (t + 1) m with hS
  have hAlgebraMapEqC : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have hMemOfNonneg : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (trivialFiltration F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((residueJacobian p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using total_degree_adjugate_le (residueJacobian p f) (total_degree_reduced_jacobian_le f hf) i l
  have hinv : ∀ k i l, frobeniusInverseJacobianEntry p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((residueJacobian p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [frobeniusInverseJacobianEntry, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hDNeZero, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), truncatedCoeffVar (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [truncatedCoeffVar, hk, dite_true]
  have hIntPowPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hMemOfMulPowToNat : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (denominatorFiltration (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have hMemOfMulPow : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (weightFiltration (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have hAlgebraMapTower : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have hOneMulPowCast : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨inverse_witt_coeff_mem_filtration (F := F) p f g hf m _ (weighted_polynomial_filtration_monotone (trivial_filtration_monotone F) _ _)
    (fun r => by rw [hAlgebraMapEqC]; exact C_mem_weighted_polynomial_filtration _ _ (hMemOfNonneg _ le_rfl)) 0 1 0 0
    (fun l => C_mem_weighted_polynomial_filtration _ _ (hMemOfNonneg _ le_rfl))
    (fun k i l => C_mem_weighted_polynomial_filtration _ _ (hMemOfNonneg _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert X_mem_weighted_polynomial_filtration (trivialFiltration F) (chartVariableWeight p) 1 (l, ⟨k, hk⟩) using 2
      simp [chartVariableWeight])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine inverse_witt_coeff_mem_filtration (F := F) p f g hf m _ (weighted_polynomial_filtration_monotone (denominator_filtration_monotone Δ) _ _)
      (fun r => by
        rw [hAlgebraMapEqC]
        exact C_mem_weighted_polynomial_filtration _ _ (hMemOfMulPowToNat _ (algebraMap K R r) le_rfl (by simp [hAlgebraMapTower])))
      0 2 1 1
      (fun l => C_mem_weighted_polynomial_filtration _ _ (hMemOfMulPowToNat _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => C_mem_weighted_polynomial_filtration _ _ (by
        rw [hOneMulPowCast]
        exact hMemOfMulPowToNat _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine weighted_polynomial_filtration_monotone (denominator_filtration_monotone Δ) _ _ ?_
          (X_mem_weighted_polynomial_filtration (denominatorFiltration (L := F) Δ) (chartVariableWeight p) 0 _)
        have := hIntPowPos k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine inverse_witt_coeff_mem_filtration (F := F) p f g hf m _ (weighted_polynomial_filtration_monotone (weight_filtration_monotone2 Δ hΔ) _ _)
      (fun r => by
        rw [hAlgebraMapEqC]
        exact C_mem_weighted_polynomial_filtration _ _ (hMemOfMulPow _ 0 (algebraMap K R r) (by simp [hAlgebraMapTower])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => C_mem_weighted_polynomial_filtration _ _ (hMemOfMulPow _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => C_mem_weighted_polynomial_filtration _ _ (hMemOfMulPow _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((residueJacobian p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((residueJacobian p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [hIntPowPos k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine weighted_polynomial_filtration_monotone (weight_filtration_monotone2 Δ hΔ) _ _ ?_
          (X_mem_weighted_polynomial_filtration (weightFiltration (L := F) Δ hΔ) (chartVariableWeight p) 0 _)
        have := hIntPowPos k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section AuxiliaryLemmas7

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem cleared_newton_solution_properties {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (residueJacobian p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → ChartPolynomial (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (residueJacobian p f).det ^ (2 * chartVariableWeight p v)) *
        inverseWittCoeff (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (residueJacobian p f).det ^ (2 * chartVariableWeight p v) * (x v.1).coeff (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (evalWittPolynomial p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (residueJacobian p f).det with hDeltaDef2
  obtain ⟨hι, hgen⟩ := inverse_witt_coeff_of_det_ne_zero p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let wittCoeffs : Fin (t + 1) × Fin m → U := fun v' =>
    (evalWittPolynomial p K (universalWittFamily p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have hRenameEq : rename (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * chartVariableWeight p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ wittCoeffs (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun coordIndex2 : Fin (t + 1) × ℕ => (x coordIndex2.1).coeff coordIndex2.2
  have hPsiX : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have hPsiCompRho : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun coordIndex2 : Fin (t + 1) × ℕ => (x coordIndex2.1).coeff coordIndex2.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, hPsiX, aeval_X]
  have hPsiEval : ∀ v', ψ (wittCoeffs v') = (evalWittPolynomial p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have hMapWittEval := map_eval_witt_polynomial2 p ψ (universalWittFamily p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (universalWittFamily p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact hPsiX l n
    rw [hx] at hMapWittEval
    rw [← hMapWittEval, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun coordIndex2 : Fin (t + 1) × ℕ => (x coordIndex2.1).coeff coordIndex2.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← hPsiX, ← map_pow, ← map_mul, hRenameEq, ← AlgHom.coe_toRingHom, eval₂_comp_left, hPsiCompRho]
  congr 1
  funext v'
  exact hPsiEval v'

end AuxiliaryLemmas7

theorem bounded_witt_jacobian_inversion : NewtonLiftPolynomialsExist := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hUniversalEval : ∀ (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin (t + 1)) A),
      (evalWittPolynomial p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (residueJacobian p f).det := by
    intro A _ _ x
    rw [coeff_zero_eval_witt_polynomial, map_jacobian_det_eq_reduced_jacobian_det]
  by_cases hΔ : (residueJacobian p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [hUniversalEval, hΔ, map_zero, zero_pow (by have := chart_weight_pos (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (residueJacobian p f).det with hDeltaDef2
  set d : F := algebraMap R F Δ with hd
  have hIntPowPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := total_degree_det_le_sum_row_bounds2 (residueJacobian p f) (fun _ => g) (total_degree_reduced_jacobian_le f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hHomogDegree : ∀ v : Fin (t + 1) × Fin m,
      ((chartVariableWeight p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := fun v => by
    simp [chartVariableWeight]
  let ξ : Fin (t + 1) × Fin m → ChartPolynomial F (t + 1) m := fun v => inverseWittCoeff (F := F) p f m v.2 v.1
  let scaledXi : Fin (t + 1) × Fin m → ChartPolynomial F (t + 1) m := fun v => C (d ^ (2 * chartVariableWeight p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have hToNatLeN : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' hToNatLeN, pow_add, Nat.add_sub_cancel' hToNatLeN]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (scaledXi v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (newton_solution_coeff_bound f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * chartVariableWeight p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * chartVariableWeight p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := hIntPowPos v.2
      have hw := hHomogDegree v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → ChartPolynomial R (t + 1) m := fun v =>
    ∑ b ∈ (scaledXi v).support, monomial b (pre ((scaledXi v).coeff b))
  have hEtaCoeff : ∀ v b, (η v).coeff b = pre ((scaledXi v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, pre_zero_of_injective hinj]
  have hMapEta : ∀ v, map (algebraMap R F) (η v) = scaledXi v := fun v => by
    ext b
    rw [coeff_map, hEtaCoeff, algebra_map_pre_of_exists (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, hEtaCoeff] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * chartVariableWeight p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, pre_zero_of_injective hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((newton_solution_coeff_bound f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [hHomogDegree] at h1
    push_cast at h1 ⊢
    linarith
  · rw [hEtaCoeff]
    have hr := (newton_solution_coeff_bound f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * chartVariableWeight p v) = algebraMap R F (pre ((scaledXi v).coeff b)) := by
      rw [algebra_map_pre_of_exists (hexists v b)]
      change _ = (C (d ^ (2 * chartVariableWeight p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases numerator_degree_le_or_eq_zero Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((scaledXi v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * chartVariableWeight p v : ℕ) : ℤ) := by
        have hw := hHomogDegree v
        have hq := hIntPowPos v.2
        have hScaledDeltaBound := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * chartVariableWeight p v ≤ 4 * (t + 1 + 1) * (g + 1) * chartVariableWeight p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [hUniversalEval]
    exact cleared_newton_solution_properties f m hΔ η hMapEta A x v

end ArithmeticCore.V.FourPointHypotheses
