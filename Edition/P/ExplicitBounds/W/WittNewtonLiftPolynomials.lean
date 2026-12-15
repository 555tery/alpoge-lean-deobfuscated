/- Reading edition
Constructs polynomials expressing higher Witt coordinates of solutions to square
polynomial systems over Witt vectors, using the reduced Jacobian determinant, its
adjugate, preimage choices and degree bounds on Newton iterates.
-/

import P.ExplicitBounds.P.PolynomialFiltrationConstructions
import P.ExplicitBounds.W.WittNewtonIterationFiltration

section

noncomputable section

namespace ArithBounds.ProjectiveEstimates.OrderedLevels

open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ProjectiveEstimates.WittDegree
  ProjectiveEstimates.WittDegree.DegreeBounds2
open ProjectiveEstimates.OrderedLevels.FiltrationTools

section Preliminaries9

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem det_jacobian_map_constantCoeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (reducedJacobian p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem coordWeight_pos {m : ℕ} (v : Fin s × Fin m) : 0 < Construction6.chartLevelWeight p v := by
  unfold Construction6.chartLevelWeight
  have := (Fact.out : p.Prime).pos
  positivity

private theorem jacobian_entry_totalDegree_le {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (reducedJacobian p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((WittDegree.DegreeBounds2.totalDegree_pderiv_le3 l (f
      i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem algebraMap_pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem pre_zero {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebraMap_pre ⟨0, map_zero _⟩, map_zero])

end Preliminaries9

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem newtonSolution_cleared_degree_le {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (reducedJacobian p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    newtonSolution (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (weightedPolynomialFiltration (trivialFiltration (FractionRing (MvPolynomial (Fin (t + 1)) K))) (Construction6.chartLevelWeight p)
            1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      newtonSolution (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (weightedPolynomialFiltration (denominatorFiltration (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (reducedJacobian p f).det)
          (Construction6.chartLevelWeight p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k +
              1)) ∧
      newtonSolution (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (weightedPolynomialFiltration (FiltrationTools.weightFiltration (L := FractionRing (MvPolynomial (Fin (t +
            1)) K)) (reducedJacobian p
            f).det hΔ)
          (Construction6.chartLevelWeight p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (reducedJacobian p f).det with hDeltaDef2
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hDNeZero : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (Construction6.WittChartPoly F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (Construction6.WittChartPoly F (t + 1) m)).injective p
  set S := Construction6.WittChartPoly F (t + 1) m with hS
  have hAlgebraMapEqC : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have hMemOfNonneg : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (trivialFiltration F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((reducedJacobian p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using adjugate_totalDegree_le (reducedJacobian p f) (jacobian_entry_totalDegree_le f hf) i l
  have hinv : ∀ k i l, inverseJacobianPower p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((reducedJacobian p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [inverseJacobianPower, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hDNeZero, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), coordinateVariable (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [coordinateVariable, hk, dite_true]
  have hIntPowPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hMemOfMulPowToNat : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (denominatorFiltration (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have hMemOfMulPow : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (FiltrationTools.weightFiltration (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have hAlgebraMapTower : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have hOneMulPowCast : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨newtonSolution_mem_filtration (F := F) p f g hf m _ (weighted_polynomial_filtration_mono (trivialFiltration_monotone F) _ _)
    (fun r => by rw [hAlgebraMapEqC]; exact C_mem_coeffwiseFiltration _ _ (hMemOfNonneg _ le_rfl)) 0 1 0 0
    (fun l => C_mem_coeffwiseFiltration _ _ (hMemOfNonneg _ le_rfl))
    (fun k i l => C_mem_coeffwiseFiltration _ _ (hMemOfNonneg _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert X_mem_coeffwiseFiltration (trivialFiltration F) (Construction6.chartLevelWeight p) 1 (l, ⟨k, hk⟩) using 2
      simp [Construction6.chartLevelWeight])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine newtonSolution_mem_filtration (F := F) p f g hf m _ (weighted_polynomial_filtration_mono
      (denominatorFiltration_monotone Δ) _ _)
      (fun r => by
        rw [hAlgebraMapEqC]
        exact C_mem_coeffwiseFiltration _ _ (hMemOfMulPowToNat _ (algebraMap K R r) le_rfl (by simp [hAlgebraMapTower])))
      0 2 1 1
      (fun l => C_mem_coeffwiseFiltration _ _ (hMemOfMulPowToNat _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => C_mem_coeffwiseFiltration _ _ (by
        rw [hOneMulPowCast]
        exact hMemOfMulPowToNat _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine weighted_polynomial_filtration_mono (denominatorFiltration_monotone Δ) _ _ ?_
          (X_mem_coeffwiseFiltration (denominatorFiltration (L := F) Δ) (Construction6.chartLevelWeight p) 0 _)
        have := hIntPowPos k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine newtonSolution_mem_filtration (F := F) p f g hf m _ (weighted_polynomial_filtration_mono (filtration_mono Δ hΔ) _ _)
      (fun r => by
        rw [hAlgebraMapEqC]
        exact C_mem_coeffwiseFiltration _ _ (hMemOfMulPow _ 0 (algebraMap K R r) (by simp [hAlgebraMapTower])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => C_mem_coeffwiseFiltration _ _ (hMemOfMulPow _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => C_mem_coeffwiseFiltration _ _ (hMemOfMulPow _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((reducedJacobian p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((reducedJacobian p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [hIntPowPos k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine weighted_polynomial_filtration_mono (filtration_mono Δ hΔ) _ _ ?_
          (X_mem_coeffwiseFiltration (FiltrationTools.weightFiltration (L := F) Δ hΔ) (Construction6.chartLevelWeight p) 0 _)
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

private theorem cleared_newton_solution_spec {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (reducedJacobian p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → Construction6.WittChartPoly (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (reducedJacobian p f).det ^ (2 *
          Construction6.chartLevelWeight p v)) *
        newtonSolution (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (reducedJacobian p f).det ^ (2 * Construction6.chartLevelWeight p v) * (x v.1).coeff
        (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (Construction6.wittEval p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (reducedJacobian p f).det with hDeltaDef2
  obtain ⟨hι, hgen⟩ := newtonSolution_lift_spec p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let coeffFamily : Fin (t + 1) × Fin m → U := fun v' =>
    (Construction6.wittEval p K (genericWittVector p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have hRenamedDeltaMulX : rename
      (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * Construction6.chartLevelWeight p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ coeffFamily (η v) := by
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
  have hPsiCoeff : ∀ v', ψ (coeffFamily v') = (Construction6.wittEval p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have hMapWittEval := map_witt_eval3 p ψ (genericWittVector p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (genericWittVector p (t + 1) l)) = x := by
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
  rw [← e1, ← hPsiX, ← map_pow, ← map_mul, hRenamedDeltaMulX, ← AlgHom.coe_toRingHom, eval₂_comp_left, hPsiCompRho]
  congr 1
  funext v'
  exact hPsiCoeff v'

end AuxiliaryLemmas7

theorem newton_lift_polynomials_exist : boundedWittJacobianInversion := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hUniversalEval : ∀ (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin (t + 1)) A),
      (Construction6.wittEval p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (reducedJacobian p f).det := by
    intro A _ _ x
    rw [coeff_zero_witt_eval, det_jacobian_map_constantCoeff]
  by_cases hΔ : (reducedJacobian p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [hUniversalEval, hΔ, map_zero, zero_pow (by have := coordWeight_pos (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (reducedJacobian p f).det with hDeltaDef2
  set d : F := algebraMap R F Δ with hd
  have hIntPowPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := total_degree_det_le_sum_row_bounds (reducedJacobian p f) (fun _ => g) (jacobian_entry_totalDegree_le f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hExponentCast : ∀ v : Fin (t + 1) × Fin m,
      ((Construction6.chartLevelWeight p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) :=
          fun v => by
    simp [Construction6.chartLevelWeight]
  let ξ : Fin (t + 1) × Fin m → Construction6.WittChartPoly F (t + 1) m :=
      fun v => newtonSolution (F := F) p f m v.2 v.1
  let polyFamily : Fin (t + 1) × Fin m → Construction6.WittChartPoly F (t + 1) m :=
      fun v => C (d ^ (2 * Construction6.chartLevelWeight p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have hToNatLeN : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' hToNatLeN, pow_add, Nat.add_sub_cancel' hToNatLeN]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (polyFamily v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (newtonSolution_cleared_degree_le f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * Construction6.chartLevelWeight p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * Construction6.chartLevelWeight p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := hIntPowPos v.2
      have hw := hExponentCast v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → Construction6.WittChartPoly R (t + 1) m := fun v =>
    ∑ b ∈ (polyFamily v).support, monomial b (pre ((polyFamily v).coeff b))
  have hEtaCoeff : ∀ v b, (η v).coeff b = pre ((polyFamily v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, pre_zero hinj]
  have hMapEta : ∀ v, map (algebraMap R F) (η v) = polyFamily v := fun v => by
    ext b
    rw [coeff_map, hEtaCoeff, algebraMap_pre (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, hEtaCoeff] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * Construction6.chartLevelWeight p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, pre_zero hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((newtonSolution_cleared_degree_le f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [hExponentCast] at h1
    push_cast at h1 ⊢
    linarith
  · rw [hEtaCoeff]
    have hr := (newtonSolution_cleared_degree_le f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * Construction6.chartLevelWeight p v) = algebraMap R F (pre ((polyFamily v).coeff
        b)) := by
      rw [algebraMap_pre (hexists v b)]
      change _ = (C (d ^ (2 * Construction6.chartLevelWeight p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases degree_bound_of_mem_weightFiltration Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((polyFamily v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * Construction6.chartLevelWeight p v : ℕ) : ℤ) := by
        have hw := hExponentCast v
        have hq := hIntPowPos v.2
        have hScaledDeltaBound := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * Construction6.chartLevelWeight p v ≤ 4 * (t + 1 + 1) * (g + 1) *
          Construction6.chartLevelWeight p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [hUniversalEval]
    exact cleared_newton_solution_spec f m hΔ η hMapEta A x v

end ArithBounds.ProjectiveEstimates.OrderedLevels
