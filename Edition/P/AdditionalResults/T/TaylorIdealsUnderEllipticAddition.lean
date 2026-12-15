/- Reading edition
Uses commuting derivations and elliptic addition formulas to identify the ideal generated
by specialized Taylor expansions with the corresponding ideal of translated derivatives.
-/

import Mathlib
import P.AdditionalResults.D.DividedDerivationTaylorHom
import P.AdditionalResults.S.ShiftedCubicsAndStabilizerCoordinates
import P.AdditionalResults.A.AnalyticStabilizerTranslation
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem iterated_deriv_intertwine {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    multiDeriv δ μ (φ b) = φ (multiDeriv δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TaylorSeries2.multi_deriv_fin_succ, TaylorSeries2.multi_deriv_fin_succ,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem iterated_deriv_add_single {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    multiDeriv δ (μ + Finsupp.single j 1) b = multiDeriv δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [TaylorSeries2.multi_deriv_fin_succ, TaylorSeries2.multi_deriv_fin_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        iterated_deriv_intertwine (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem prod_factorial_add_single2 {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have hFactorialProd : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [hFactorialProd]
  simp [Nat.factorial_succ]
  ring

theorem pderiv_taylor_series {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (formalTaylorSeries2 δ α b) = formalTaylorSeries2 δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show formalTaylorSeries2 δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = formalTaylorSeries2 δ α (δ j b) μ
  unfold formalTaylorSeries2
  rw [iterated_deriv_add_single δ hc, prod_factorial_add_single2]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem iterate_intertwine {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem constant_coeff_taylor_series4 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (formalTaylorSeries2 δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show formalTaylorSeries2 δ α b 0 = α b
  unfold formalTaylorSeries2 multiDeriv
  simp

theorem iterated_deriv_of_annihilated {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : multiDeriv δ μ g = g ∨ multiDeriv δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [TaylorSeries2.multi_deriv_fin_succ]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem taylor_zero_of_annihilated {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : formalTaylorSeries2 δ α g = 0 := by
  ext μ
  show formalTaylorSeries2 δ α g μ = 0
  unfold formalTaylorSeries2
  rcases iterated_deriv_of_annihilated δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem series_eq_of_pderiv_and_constant {n : ℕ} {X : Type} (δ : Fin n → X → X) (seriesF seriesG : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (seriesF b) = seriesF (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (seriesG b) = seriesG (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (seriesF b) = MvPowerSeries.constantCoeff (seriesG b))
    (b : X) : seriesF b = seriesG b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (seriesF b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (seriesG b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t ih4 =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have hNonzero : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((ih4 (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ hNonzero this
    exact key k

end Gen

section Res

variable {k : ℕ}

def setFirstVariableZero (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def setFirstVariableZeroHom (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := setFirstVariableZero f
  map_one' := by
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) 1 = MvPowerSeries.coeff μ 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have : (Finsupp.cons 0 μ = 0) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have := congrArg (fun s => s i.succ) h
        simpa [Finsupp.cons_succ] using this
      · intro h; rw [h, Finsupp.cons_zero_zero]
    simp only [this]
  map_mul' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f * g) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_nbij' (fun p => (Finsupp.cons 0 p.1, Finsupp.cons 0 p.2))
      (fun q => (q.1.tail, q.2.tail)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal, TaylorSeries2.finsupp_cons_add_cons, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← TaylorSeries2.finsupp_tail_add, hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have hFirstZero : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← hFirstZero, Finsupp.cons_tail]
    · intro p _
      rfl
  map_zero' := by
    ext μ
    rfl
  map_add' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f + g) = _
    rw [map_add]
    rfl

theorem coeff_set_first_variable_zero (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (setFirstVariableZeroHom k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

namespace CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z MvPolynomial

noncomputable section

theorem fin_eight_cases (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem derivations_commute_of_commute_X {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem derivation_two_mul {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section LocalLemmas3

variable {l : ℂ} (Λ : PeriodData l)

def leftCurveDerivation (i : Fin 4) : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial :=
  (2 * fixCoord i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (hFixX i) (Polynomial.derivative (Λ.toPoint2 i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def leftDirectionalDerivation (v : Fin 4 → ℂ) : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial := ∑ i, v i • leftCurveDerivation Λ i

theorem left_deriv_left_x (v : Fin 4 → ℂ) (i : Fin 4) : leftDirectionalDerivation Λ v (hFixX i) = v i • (2 * fixCoord i) := by
  simp only [leftDirectionalDerivation, leftCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, hFixX,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, fixCoord]

theorem left_deriv_left_y (v : Fin 4 → ℂ) (i : Fin 4) :
    leftDirectionalDerivation Λ v (fixCoord i) = v i • Polynomial.aeval (hFixX i) (Polynomial.derivative (Λ.toPoint2 i)) := by
  simp only [leftDirectionalDerivation, leftCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, fixCoord,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, hFixX]

theorem left_deriv_right_x (v : Fin 4 → ℂ) (i : Fin 4) : leftDirectionalDerivation Λ v (secondVariable i) = 0 := by
  simp only [leftDirectionalDerivation, leftCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, secondVariable,
    MvPolynomial.pderiv_X]
  simp

theorem left_deriv_right_y (v : Fin 4 → ℂ) (i : Fin 4) : leftDirectionalDerivation Λ v (fourthVariable i) = 0 := by
  simp only [leftDirectionalDerivation, leftCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, fourthVariable,
    MvPolynomial.pderiv_X]
  simp

theorem right_deriv_right_x (v : Fin 4 → ℂ) (i : Fin 4) : rightDirectionalDerivation Λ v (secondVariable i) = v i • (2 * fourthVariable i) := by
  simp only [rightDirectionalDerivation, rightCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, secondVariable,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, fourthVariable]

theorem right_deriv_right_y (v : Fin 4 → ℂ) (i : Fin 4) :
    rightDirectionalDerivation Λ v (fourthVariable i) = v i • Polynomial.aeval (secondVariable i) (Polynomial.derivative (Λ.toPoint2 i)) := by
  simp only [rightDirectionalDerivation, rightCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, fourthVariable,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, secondVariable]

theorem right_deriv_left_x (v : Fin 4 → ℂ) (i : Fin 4) : rightDirectionalDerivation Λ v (hFixX i) = 0 := by
  simp only [rightDirectionalDerivation, rightCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, hFixX,
    MvPolynomial.pderiv_X]
  simp

theorem right_deriv_left_y (v : Fin 4 → ℂ) (i : Fin 4) : rightDirectionalDerivation Λ v (fixCoord i) = 0 := by
  simp only [rightDirectionalDerivation, rightCurveDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, fixCoord,
    MvPolynomial.pderiv_X]
  simp

def IsCurveDerivation (D : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (hFixX i) = c (Sum.inl i) • (2 * fixCoord i) ∧
    D (fixCoord i) = c (Sum.inl i) • Polynomial.aeval (hFixX i) (Polynomial.derivative (Λ.toPoint2 i)) ∧
    D (secondVariable i) = c (Sum.inr i) • (2 * fourthVariable i) ∧
    D (fourthVariable i) = c (Sum.inr i) • Polynomial.aeval (secondVariable i) (Polynomial.derivative (Λ.toPoint2 i))

theorem left_is_curve_derivation (v : Fin 4 → ℂ) : IsCurveDerivation Λ (leftDirectionalDerivation Λ v) (Sum.elim v 0) := fun i =>
  ⟨left_deriv_left_x Λ v i, left_deriv_left_y Λ v i, by rw [left_deriv_right_x]; simp, by rw [left_deriv_right_y]; simp⟩

theorem right_is_curve_derivation (v : Fin 4 → ℂ) : IsCurveDerivation Λ (rightDirectionalDerivation Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [right_deriv_left_x]; simp, by rw [right_deriv_left_y]; simp, right_deriv_right_x Λ v i, right_deriv_right_y Λ v i⟩

theorem curve_derivations_commute {D1 D2 : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : IsCurveDerivation Λ D1 c1) (h2 : IsCurveDerivation Λ D2 c2) (p : PairedCoordinatePolynomial) : D1 (D2 p) = D2 (D1 p) := by
  refine derivations_commute_of_commute_X D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (hFixX i)) = D2 (D1 (hFixX i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, derivation_two_mul, derivation_two_mul, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (fixCoord i)) = D2 (D1 (fixCoord i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (secondVariable i)) = D2 (D1 (secondVariable i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, derivation_two_mul, derivation_two_mul, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (fourthVariable i)) = D2 (D1 (fourthVariable i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem curve_deriv_left_relation {D : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c)
    (i : Fin 4) : D (fixCoord i ^ 2 - Polynomial.aeval (hFixX i) (Λ.toPoint2 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem curve_deriv_right_relation {D : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c)
    (i : Fin 4) : D (fourthVariable i ^ 2 - Polynomial.aeval (secondVariable i) (Λ.toPoint2 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem coordWeight_comm (v w : Fin 4 → ℂ) (p : ArithmeticCompatibleForms) : Λ.coordWeight v (Λ.coordWeight w p) = Λ.coordWeight w (Λ.coordWeight v p) := by
  refine derivations_commute_of_commute_X _ _ (fun k => ?_) p
  rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.coordWeight v (Λ.coordWeight w (periodVariable i)) = Λ.coordWeight w (Λ.coordWeight v (periodVariable i))
    rw [MultiplicityGeometry.directional_deriv_x, MultiplicityGeometry.directional_deriv_x, Derivation.map_smul, Derivation.map_smul, derivation_two_mul, derivation_two_mul,
      MultiplicityGeometry.directional_deriv_y, MultiplicityGeometry.directional_deriv_y]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.coordWeight v (Λ.coordWeight w (conicParam i)) = Λ.coordWeight w (Λ.coordWeight v (conicParam i))
    rw [MultiplicityGeometry.directional_deriv_y, MultiplicityGeometry.directional_deriv_y, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, MultiplicityGeometry.directional_deriv_x, MultiplicityGeometry.directional_deriv_x]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem directional_deriv_curve_relation (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.coordWeight v (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, MultiplicityGeometry.directional_deriv_x, MultiplicityGeometry.directional_deriv_y]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem spec_left_x (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (hFixX i) = periodVariable i := by simp [spec, hFixX, periodVariable]
theorem spec_left_y (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (fixCoord i) = conicParam i := by simp [spec, fixCoord, conicParam]
theorem spec_right_x (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (secondVariable i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, secondVariable]
theorem spec_right_y (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (fourthVariable i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, fourthVariable]

theorem spec_left_deriv_X (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (leftDirectionalDerivation Λ v (X k)) = Λ.coordWeight v (spec Q (X k)) := by
  rcases k with k | k <;> rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (leftDirectionalDerivation Λ v (hFixX i)) = Λ.coordWeight v (spec Q (hFixX i))
    rw [left_deriv_left_x, spec_left_x, MultiplicityGeometry.directional_deriv_x, map_smul, map_mul, spec_left_y, map_ofNat]
  · show spec Q (leftDirectionalDerivation Λ v (fixCoord i)) = Λ.coordWeight v (spec Q (fixCoord i))
    rw [left_deriv_left_y, spec_left_y, MultiplicityGeometry.directional_deriv_y, map_smul, ← Polynomial.aeval_algHom_apply, spec_left_x]
  · show spec Q (leftDirectionalDerivation Λ v (secondVariable i)) = Λ.coordWeight v (spec Q (secondVariable i))
    rw [left_deriv_right_x, spec_right_x, map_zero, MvPolynomial.derivation_C]
  · show spec Q (leftDirectionalDerivation Λ v (fourthVariable i)) = Λ.coordWeight v (spec Q (fourthVariable i))
    rw [left_deriv_right_y, spec_right_y, map_zero, MvPolynomial.derivation_C]

theorem spec_left_deriv (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : PairedCoordinatePolynomial) :
    spec Q (leftDirectionalDerivation Λ v h) = Λ.coordWeight v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, spec_left_deriv_X, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def evalPair (P Q : Fin 8 → ℂ) : PairedCoordinatePolynomial →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem aeval_spec_eq_eval_pair (P Q : Fin 8 → ℂ) (h : PairedCoordinatePolynomial) :
    MvPolynomial.aeval P (spec Q h) = evalPair P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = evalPair P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, evalPair]
  exact DFunLike.congr_fun e h

theorem aeval_shifted_cubic {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.toPoint2 i) = (t + algebraMap ℂ A (legendreA2Coeff l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.matrixBlock i).g₂ / 4) * (t + algebraMap ℂ A (legendreA2Coeff l / 3)) -
        algebraMap ℂ A ((Λ.matrixBlock i).g₃ / 4) := by
  simp [PeriodData.toPoint2, ad_cube_zero_real_cast]

theorem aeval_shifted_cubic_derivative {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.toPoint2 i)) =
      3 * (t + algebraMap ℂ A (legendreA2Coeff l / 3)) ^ 2 - algebraMap ℂ A ((Λ.matrixBlock i).g₂ / 4) := by
  simp only [PeriodData.toPoint2, ad_cube_zero_real_cast, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def hInvol (i : Fin 4) : PairedCoordinatePolynomial := hFixX i - secondVariable i

def addYNumerator (l : ℂ) (i : Fin 4) : PairedCoordinatePolynomial :=
  -(fixCoord i * hInvol i ^ 3 + (fixCoord i - fourthVariable i) * (additionXNumerator l i - hFixX i * hInvol i ^ 2))

theorem constant_eq_three_mul_third : (C (legendreA2Coeff l) : PairedCoordinatePolynomial) = 3 * C (legendreA2Coeff l / 3) := by
  rw [← map_ofNat (C : ℂ →+* PairedCoordinatePolynomial) 3, ← map_mul]
  congr 1
  ring

theorem add_x_deriv_error_identity {D : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c) (i : Fin 4) :
    hInvol i * D (additionXNumerator l i) - 2 * additionXNumerator l i * D (hInvol i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * addYNumerator l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (fourthVariable i - fixCoord i)) *
          (fixCoord i ^ 2 - Polynomial.aeval (hFixX i) (Λ.toPoint2 i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (fourthVariable i - fixCoord i)) *
          (fourthVariable i ^ 2 - Polynomial.aeval (secondVariable i) (Λ.toPoint2 i)) := by
  simp only [additionXNumerator, hInvol, addYNumerator, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [aeval_shifted_cubic, aeval_shifted_cubic_derivative, MvPolynomial.algebraMap_eq, constant_eq_three_mul_third, map_add]
  ring

theorem add_y_deriv_error_identity {D : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c) (i : Fin 4) :
    hInvol i * D (addYNumerator l i) - 3 * addYNumerator l i * D (hInvol i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (additionXNumerator l i + C (legendreA2Coeff l / 3) * hInvol i ^ 2) ^ 2 - C ((Λ.matrixBlock i).g₂ / 4) * hInvol i ^ 4) =
      ((-3) * (C ((Λ.matrixBlock i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (secondVariable i)^3 + (-3) * (C (c (Sum.inr i))) * (fixCoord i)^2 + (3) * (C ((Λ.matrixBlock i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (hFixX i)^3 + (3) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3))^3 + (3) * (C (c (Sum.inl i))) * (fixCoord i)^2 + (-9) * (C (c (Sum.inr i))) * (secondVariable i) * (C (legendreA2Coeff l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i)^2 + (-6) * (C (c (Sum.inr i))) * (secondVariable i) * (hFixX i)^2 + (-6) * (C (c (Sum.inl i))) * (fourthVariable i) * (fixCoord i) + (-3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) + (-3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inl i))) * (secondVariable i) + (-3) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) * (hFixX i)^2 + (-3) * (C (c (Sum.inl i))) * (secondVariable i) * (hFixX i)^2 + (3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) + (3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inr i))) * (secondVariable i) + (3) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) * (hFixX i)^2 + (3) * (C (c (Sum.inr i))) * (hFixX i) * (secondVariable i)^2 + (6) * (C (c (Sum.inr i))) * (fourthVariable i) * (fixCoord i) + (6) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i)^2 + (6) * (C (c (Sum.inl i))) * (hFixX i) * (secondVariable i)^2 + (9) * (C (c (Sum.inl i))) * (secondVariable i) * (C (legendreA2Coeff l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i) * (hFixX i) + (6) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i) * (hFixX i)) * (fixCoord i ^ 2 - Polynomial.aeval (hFixX i) (Λ.toPoint2 i)) +
        ((-3) * (C ((Λ.matrixBlock i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (hFixX i)^3 + (-3) * (C (c (Sum.inl i))) * (fourthVariable i)^2 + (3) * (C ((Λ.matrixBlock i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3))^3 + (3) * (C (c (Sum.inr i))) * (fourthVariable i)^2 + (3) * (C (c (Sum.inl i))) * (secondVariable i)^3 + (-9) * (C (c (Sum.inl i))) * (hFixX i) * (C (legendreA2Coeff l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (fourthVariable i) * (fixCoord i) + (-6) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) * (hFixX i)^2 + (-6) * (C (c (Sum.inl i))) * (hFixX i) * (secondVariable i)^2 + (-3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) + (-3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inr i))) * (hFixX i) + (-3) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i)^2 + (-3) * (C (c (Sum.inr i))) * (hFixX i) * (secondVariable i)^2 + (3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) + (3) * (C ((Λ.matrixBlock i).g₂ / 4)) * (C (c (Sum.inl i))) * (hFixX i) + (3) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i)^2 + (3) * (C (c (Sum.inl i))) * (secondVariable i) * (hFixX i)^2 + (6) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) * (hFixX i)^2 + (6) * (C (c (Sum.inr i))) * (secondVariable i) * (hFixX i)^2 + (6) * (C (c (Sum.inl i))) * (fourthVariable i) * (fixCoord i) + (9) * (C (c (Sum.inr i))) * (hFixX i) * (C (legendreA2Coeff l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i) * (hFixX i) + (6) * (C (c (Sum.inr i))) * (C (legendreA2Coeff l / 3)) * (secondVariable i) * (hFixX i)) * (fourthVariable i ^ 2 - Polynomial.aeval (secondVariable i) (Λ.toPoint2 i)) := by
  simp only [additionXNumerator, hInvol, addYNumerator, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [aeval_shifted_cubic, aeval_shifted_cubic_derivative, MvPolynomial.algebraMap_eq, constant_eq_three_mul_third, map_add]
  ring

end LocalLemmas3

theorem shifted_weierstrass_add (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (hNonzero : U.hxPowPos L c a ≠ U.hxPowPos L c b) :
    U.hxPowPos L c (a + b) = ((U.weierstrassY2 L a - U.weierstrassY2 L b) / (U.hxPowPos L c a - U.hxPowPos L c b)) ^ 2 - c -
        U.hxPowPos L c a - U.hxPowPos L c b ∧
      U.weierstrassY2 L (a + b) = -((U.weierstrassY2 L a - U.weierstrassY2 L b) / (U.hxPowPos L c a - U.hxPowPos L c b) *
        (U.hxPowPos L c (a + b) - U.hxPowPos L c a) + U.weierstrassY2 L a) := by
  have key := (uniformization_group_properties L c).1 a b
  rw [WeierstrassUniformization.uniformization_eq_affine_of_off_lattice L c ha, WeierstrassUniformization.uniformization_eq_affine_of_off_lattice L c hb, WeierstrassUniformization.uniformization_eq_affine_of_off_lattice L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne hNonzero] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨hSlopeFirst, hSlopeSecond⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne hNonzero] at hSlopeFirst hSlopeSecond
  have k1' : U.hxPowPos L c (a + b) = ((U.weierstrassY2 L a - U.weierstrassY2 L b) / (U.hxPowPos L c a - U.hxPowPos L c b)) ^ 2 - c -
      U.hxPowPos L c a - U.hxPowPos L c b := by
    rw [hSlopeFirst]; simp only [WeierstrassCurve.Affine.addX, U.shiftedWeierstrassCurve]; ring
  refine ⟨k1', ?_⟩
  rw [hSlopeSecond, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← hSlopeFirst,
    WeierstrassCurve.Affine.negY]
  simp only [U.shiftedWeierstrassCurve]; ring

section specializationData4

variable {l : ℂ} (Λ : PeriodData l)

theorem shiftedWeierstrassX_add (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.matrixBlock i).lattice) (hb : b ∉ (Λ.matrixBlock i).lattice)
    (hab : a + b ∉ (Λ.matrixBlock i).lattice) (hNonzero : Λ.shiftedWeierstrassX3 i a ≠ Λ.shiftedWeierstrassX3 i b) :
    Λ.shiftedWeierstrassX3 i (a + b) = ((Λ.weierstrassY3 i a - Λ.weierstrassY3 i b) ^ 2 - (legendreA2Coeff l + Λ.shiftedWeierstrassX3 i a + Λ.shiftedWeierstrassX3 i b) *
        (Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b) ^ 2) * ((Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b)⁻¹) ^ 2 ∧
      Λ.weierstrassY3 i (a + b) = -(Λ.weierstrassY3 i a * (Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b) ^ 3 + (Λ.weierstrassY3 i a - Λ.weierstrassY3 i b) *
        (((Λ.weierstrassY3 i a - Λ.weierstrassY3 i b) ^ 2 - (legendreA2Coeff l + Λ.shiftedWeierstrassX3 i a + Λ.shiftedWeierstrassX3 i b) * (Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b) ^ 2) -
          Λ.shiftedWeierstrassX3 i a * (Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b) ^ 2)) * ((Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := shifted_weierstrass_add (Λ.matrixBlock i) (legendreA2Coeff l) a b ha hb hab hNonzero
  have hd : Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b ≠ 0 := sub_ne_zero.mpr hNonzero
  have e1 : Λ.shiftedWeierstrassX3 i (a + b) = ((Λ.weierstrassY3 i a - Λ.weierstrassY3 i b) / (Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b)) ^ 2 - legendreA2Coeff l -
      Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b := h1
  have e2 : Λ.weierstrassY3 i (a + b) = -((Λ.weierstrassY3 i a - Λ.weierstrassY3 i b) / (Λ.shiftedWeierstrassX3 i a - Λ.shiftedWeierstrassX3 i b) *
      (Λ.shiftedWeierstrassX3 i (a + b) - Λ.shiftedWeierstrassX3 i a) + Λ.weierstrassY3 i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem uniformized_y_sq_eq_cubic (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.matrixBlock i).lattice) :
    Λ.weierstrassY3 i w ^ 2 = Polynomial.eval (Λ.shiftedWeierstrassX3 i w) (Λ.toPoint2 i) :=
  (MultiplicityGeometry.shifted_cubic_eval_weierstrass _ _ _ hw).symm

end specializationData4

end

end CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

namespace CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z MvPolynomial

noncomputable section

def partialAddCoords (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : PairedCoordinatePolynomial →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (additionXNumerator l i) * (Ω (hInvol i))⁻¹ ^ 2 else Ω (secondVariable i))
    (fun i => if i ∈ J then Ω (addYNumerator l i) * (Ω (hInvol i))⁻¹ ^ 3 else Ω (fourthVariable i)) k

def partialAddHom (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : PairedCoordinatePolynomial →+* MvPowerSeries (Fin n) ℂ) :
    ArithmeticCompatibleForms →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (partialAddCoords l J Ω)

section exponentialTransportMatrix

variable {l : ℂ} (Λ : PeriodData l) {n : ℕ} (J : Finset (Fin 4))

def pairCurveIdeal : Ideal PairedCoordinatePolynomial :=
  Ideal.span {p | (∃ i ∈ J, p = fixCoord i ^ 2 - Polynomial.aeval (hFixX i) (Λ.toPoint2 i)) ∨
    ∃ i, p = fourthVariable i ^ 2 - Polynomial.aeval (secondVariable i) (Λ.toPoint2 i)}

theorem left_relation_mem_pair_curve_ideal {i : Fin 4} (hi : i ∈ J) : fixCoord i ^ 2 - Polynomial.aeval (hFixX i) (Λ.toPoint2 i) ∈ pairCurveIdeal Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem sq_sub_mem_ideal (i : Fin 4) : fourthVariable i ^ 2 - Polynomial.aeval (secondVariable i) (Λ.toPoint2 i) ∈ pairCurveIdeal Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem partial_add_hom_x (Ω : PairedCoordinatePolynomial →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    partialAddHom l J Ω (periodVariable i) = if i ∈ J then Ω (additionXNumerator l i) * (Ω (hInvol i))⁻¹ ^ 2 else Ω (secondVariable i) := by
  unfold partialAddHom periodVariable
  rw [MvPolynomial.aeval_X]
  simp only [partialAddCoords, Fin.addCases_left]

theorem partial_add_hom_y (Ω : PairedCoordinatePolynomial →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    partialAddHom l J Ω (conicParam i) = if i ∈ J then Ω (addYNumerator l i) * (Ω (hInvol i))⁻¹ ^ 3 else Ω (fourthVariable i) := by
  unfold partialAddHom conicParam
  rw [MvPolynomial.aeval_X]
  simp only [partialAddCoords, Fin.addCases_right]

theorem pderiv_partial_add_hom (Ω : PairedCoordinatePolynomial →+* MvPowerSeries (Fin n) ℂ)
    (pairDerivations : Fin n → Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, IsCurveDerivation Λ (pairDerivations j) (c j))
    (coefficientVector4 : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (hPos22 : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (pairDerivations j H))
    (hOmegaConst : ∀ a, Ω (C a) = algebraMap ℂ _ a) (hVanish2 : ∀ p ∈ pairCurveIdeal Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (hInvol i)) ≠ 0) (j : Fin n) (b : ArithmeticCompatibleForms) :
    MvPowerSeries.pderiv j (partialAddHom l J Ω b) = partialAddHom l J Ω (Λ.coordWeight (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (partialAddHom l J Ω (X k)) =
      partialAddHom l J Ω (Λ.coordWeight (vec j) (X k)) := by
    intro k
    rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : ArithmeticCompatibleForms) = periodVariable i := rfl
      rw [hk, MultiplicityGeometry.directional_deriv_x, map_smul, map_mul, map_ofNat, partial_add_hom_x, partial_add_hom_y]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (hInvol i) * (Ω (hInvol i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : hInvol i * pairDerivations j (additionXNumerator l i) - 2 * additionXNumerator l i * pairDerivations j (hInvol i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * addYNumerator l i ∈ pairCurveIdeal Λ J := by
          rw [add_x_deriv_error_identity Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (left_relation_mem_pair_curve_ideal Λ J hi))
            (Ideal.mul_mem_left _ _ (sq_sub_mem_ideal Λ J i))
        have key := hVanish2 _ mem
        simp only [map_sub, map_mul, map_ofNat, hOmegaConst] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', hPos22, hPos22,
          coefficientVector4 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (hInvol i))⁻¹ ^ 3) * key +
          (-(Ω (pairDerivations j (additionXNumerator l i))) * (Ω (hInvol i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, hPos22, (hCD j i).2.2.1, coefficientVector4, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, hOmegaConst, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : ArithmeticCompatibleForms) = conicParam i := rfl
      rw [hk, MultiplicityGeometry.directional_deriv_y, map_smul, ← Polynomial.aeval_algHom_apply, partial_add_hom_x, partial_add_hom_y]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, aeval_shifted_cubic_derivative]
        have hinv : Ω (hInvol i) * (Ω (hInvol i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : hInvol i * pairDerivations j (addYNumerator l i) - 3 * addYNumerator l i * pairDerivations j (hInvol i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (additionXNumerator l i + C (legendreA2Coeff l / 3) * hInvol i ^ 2) ^ 2 - C ((Λ.matrixBlock i).g₂ / 4) * hInvol i ^ 4) ∈
              pairCurveIdeal Λ J := by
          rw [add_y_deriv_error_identity Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (left_relation_mem_pair_curve_ideal Λ J hi))
            (Ideal.mul_mem_left _ _ (sq_sub_mem_ideal Λ J i))
        have key := hVanish2 _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, hOmegaConst] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', hPos22, hPos22,
          coefficientVector4 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (hInvol i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.matrixBlock i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (hInvol i)) ^ 3 * (Ω (hInvol i))⁻¹ ^ 3 + (Ω (hInvol i)) ^ 2 * (Ω (hInvol i))⁻¹ ^ 2 +
              Ω (hInvol i) * (Ω (hInvol i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (legendreA2Coeff l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (hInvol i)) ^ 3 * (Ω (hInvol i))⁻¹ ^ 3 + (Ω (hInvol i)) ^ 2 * (Ω (hInvol i))⁻¹ ^ 2 +
              Ω (hInvol i) * (Ω (hInvol i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (legendreA2Coeff l / 3) * Ω (additionXNumerator l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (hInvol i) * (Ω (hInvol i))⁻¹ ^ 3 + (Ω (hInvol i))⁻¹ ^ 2) -
            Ω (pairDerivations j (addYNumerator l i)) * (Ω (hInvol i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, aeval_shifted_cubic_derivative, hPos22, (hCD j i).2.2.2, coefficientVector4, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, hOmegaConst, aeval_shifted_cubic_derivative]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, hOmegaConst,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem constant_coeff_partial_add_hom (Ω : PairedCoordinatePolynomial →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (partialAddCoords l J Ω k) = R k) (b : ArithmeticCompatibleForms) :
    MvPowerSeries.constantCoeff (partialAddHom l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (partialAddHom l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [partialAddHom, h k]
  exact DFunLike.congr_fun e b

end exponentialTransportMatrix

end

end CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

namespace CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z MvPolynomial

noncomputable section

theorem taylor_series_smul {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    formalTaylorSeries2 δ φ.toRingHom (a • b) = a • formalTaylorSeries2 δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show formalTaylorSeries2 δ φ.toRingHom (a • b) μ = a * formalTaylorSeries2 δ φ.toRingHom b μ
  rw [TaylorSeries2.taylor_series_apply, TaylorSeries2.taylor_series_apply, TaylorSeries2.divided_multi_deriv_smul]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem taylor_ring_hom_C {n : ℕ} (δ : Fin n → Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial) (φ : PairedCoordinatePolynomial →ₐ[ℂ] ℂ) (a : ℂ) :
    TaylorSeries2.taylorSeriesRingHom δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : PairedCoordinatePolynomial) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show formalTaylorSeries2 δ φ.toRingHom (a • 1) = _
  rw [taylor_series_smul]
  show a • TaylorSeries2.taylorSeriesRingHom δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def setFirstTwoVariablesZero (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (setFirstVariableZeroHom k).comp (setFirstVariableZeroHom (k + 1))

theorem set_first_two_zero_taylor_series {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : setFirstTwoVariablesZero k (formalTaylorSeries2 δ α b) = formalTaylorSeries2 (fun j => δ j.succ.succ) α b := by
  ext μ
  show formalTaylorSeries2 δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = formalTaylorSeries2 (fun j => δ j.succ.succ) α b μ
  unfold formalTaylorSeries2
  rw [TaylorSeries2.multi_deriv_fin_succ, TaylorSeries2.multi_deriv_fin_succ]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section ThetaRelations3

variable {k : ℕ}

def iteratedPderiv4 (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def HodgeDecomposition (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = iteratedPderiv4 a' b' g}

theorem mixed_deriv_ideal_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    HodgeDecomposition a b g ≤ HodgeDecomposition a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem power_series_pderiv_commute {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext μ
  simp only [MvPowerSeries.coeff_pderiv]
  rw [show μ + Finsupp.single i 1 + Finsupp.single j 1 = μ + Finsupp.single j 1 + Finsupp.single i 1
    by abel]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  ring

theorem first_pderiv_mem_mixed_deriv_ideal {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ HodgeDecomposition a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ HodgeDecomposition (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [iteratedPderiv4, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (mixed_deriv_ideal_mono (Nat.le_succ a) le_rfl g hy'))

theorem second_pderiv_mem_mixed_deriv_ideal {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ HodgeDecomposition a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ HodgeDecomposition a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => power_series_pderiv_commute _ _ f
    simp only [iteratedPderiv4]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (mixed_deriv_ideal_mono le_rfl (Nat.le_succ b) g hy'))

theorem mixed_deriv_mul_mem_ideal (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : iteratedPderiv4 a b (f * g) ∈ HodgeDecomposition a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ HodgeDecomposition 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact second_pderiv_mem_mixed_deriv_ideal ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact first_pderiv_mem_mixed_deriv_ideal ih

theorem restricted_mixed_deriv_mul_mem_span (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    setFirstTwoVariablesZero k (iteratedPderiv4 a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = setFirstTwoVariablesZero k (iteratedPderiv4 a' b' g)} := by
  have h := Ideal.mem_map_of_mem (setFirstTwoVariablesZero k) (mixed_deriv_mul_mem_ideal f g a b)
  rw [HodgeDecomposition, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end ThetaRelations3

end

end CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

namespace CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z MvPolynomial

noncomputable section

def addDenominatorProduct (J : Finset (Fin 4)) (D : ℕ) : PairedCoordinatePolynomial := ∏ i ∈ J, hInvol i ^ (2 * D)

theorem map_parameterSet_eq_mul {l : ℂ} {n : ℕ} (Ω : PairedCoordinatePolynomial →+* MvPowerSeries (Fin n) ℂ)
    (hOmegaConst : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (hdeg : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (hInvol i) * (Ω (hInvol i))⁻¹ = 1) :
    Ω (transformedPolynomial2 l J D F) = Ω (addDenominatorProduct J D) * partialAddHom l J Ω (embedXVariables F) := by
  have hF : partialAddHom l J Ω (embedXVariables F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (partialAddCoords l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [embedXVariables, partialAddHom, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (addDenominatorProduct J D) = ∏ i, (if i ∈ J then Ω (hInvol i) ^ (2 * D) else 1) := by
    rw [addDenominatorProduct, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, CyclicIsogenyBounds.PeriodMethod.Z.transformedPolynomial2, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, hOmegaConst, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (hInvol i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, partialAddCoords l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (hInvol i) ^ (2 * D) else 1) *
        partialAddCoords l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hMuLtD : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (hdeg i)
  simp only [partialAddCoords, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (hInvol i) ^ (2 * D) = Ω (hInvol i) ^ (2 * D - 2 * μ i) * Ω (hInvol i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (hInvol i) ^ (2 * D - 2 * μ i) * Ω (additionXNumerator l i) ^ μ i
        = Ω (hInvol i) ^ (2 * D - 2 * μ i) * Ω (additionXNumerator l i) ^ μ i *
            (Ω (hInvol i) * (Ω (hInvol i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : PeriodData l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def extendedDirections : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.hWidthBound (Fin.cons Λ.periodVector3 u)

def remainderTerm : Fin (m + 2) → Derivation ℂ ArithmeticCompatibleForms ArithmeticCompatibleForms := fun j => Λ.coordWeight (extendedDirections Λ u j)

def pairDirections : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.hWidthBound) (Fin.cons (Sum.elim 0 Λ.periodVector3) (fun j => Sum.elim (u j) 0))

def pairDerivations : Fin (m + 2) → Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial :=
  Fin.cons (rightDirectionalDerivation Λ Λ.hWidthBound) (Fin.cons (rightDirectionalDerivation Λ Λ.periodVector3) (fun j => leftDirectionalDerivation Λ (u j)))

theorem pair_deriv_is_curve_derivation (j : Fin (m + 2)) : IsCurveDerivation Λ (pairDerivations Λ u j) (pairDirections Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [pairDerivations, pairDirections, Fin.cons_zero]; exact right_is_curve_derivation Λ Λ.hWidthBound
  · simp only [pairDerivations, pairDirections, Fin.cons_zero, Fin.cons_succ]; exact right_is_curve_derivation Λ Λ.periodVector3
  · simp only [pairDerivations, pairDirections, Fin.cons_succ]; exact left_is_curve_derivation Λ (u j)

theorem extended_direction_eq_pair_sum (j : Fin (m + 2)) (i : Fin 4) :
    extendedDirections Λ u j i = pairDirections Λ u j (Sum.inl i) + pairDirections Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [extendedDirections, pairDirections, Fin.cons_zero, Fin.cons_succ]

theorem pair_left_direction_zero_off (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ coordinateSubspace J) (j : Fin (m + 2)) :
    ∀ i ∉ J, pairDirections Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [pairDirections]
  · simp [pairDirections]
  · simp only [pairDirections, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem pair_derivations_commute (i j : Fin (m + 2)) (b : PairedCoordinatePolynomial) :
    pairDerivations Λ u i (pairDerivations Λ u j b) = pairDerivations Λ u j (pairDerivations Λ u i b) :=
  curve_derivations_commute Λ (pair_deriv_is_curve_derivation Λ u i) (pair_deriv_is_curve_derivation Λ u j) b

theorem extended_derivations_commute (i j : Fin (m + 2)) (b : ArithmeticCompatibleForms) : remainderTerm Λ u i (remainderTerm Λ u j b) = remainderTerm Λ u j (remainderTerm Λ u i b) :=
  coordWeight_comm Λ _ _ b

def pairTaylorHom (P Q : Fin 8 → ℂ) : PairedCoordinatePolynomial →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  TaylorSeries2.taylorSeriesRingHom (pairDerivations Λ u) (evalPair P Q).toRingHom

def extendedTaylorHom (R : Fin 8 → ℂ) : ArithmeticCompatibleForms →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  TaylorSeries2.taylorSeriesRingHom (remainderTerm Λ u) (MvPolynomial.aeval R).toRingHom

theorem pderiv_pair_taylor (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : PairedCoordinatePolynomial) :
    MvPowerSeries.pderiv j (pairTaylorHom Λ u P Q H) = pairTaylorHom Λ u P Q (pairDerivations Λ u j H) :=
  pderiv_taylor_series _ (pair_derivations_commute Λ u) _ j H

theorem pderiv_extended_taylor (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : ArithmeticCompatibleForms) :
    MvPowerSeries.pderiv j (extendedTaylorHom Λ u R b) = extendedTaylorHom Λ u R (remainderTerm Λ u j b) :=
  pderiv_taylor_series _ (extended_derivations_commute Λ u) _ j b

theorem constant_coeff_pair_taylor (P Q : Fin 8 → ℂ) (H : PairedCoordinatePolynomial) :
    MvPowerSeries.constantCoeff (pairTaylorHom Λ u P Q H) = evalPair P Q H :=
  constant_coeff_taylor_series4 _ _ H

theorem constant_coeff_extended_taylor (R : Fin 8 → ℂ) (b : ArithmeticCompatibleForms) :
    MvPowerSeries.constantCoeff (extendedTaylorHom Λ u R b) = MvPolynomial.aeval R b :=
  constant_coeff_taylor_series4 _ _ b

theorem eval_pair_left_x (P Q : Fin 8 → ℂ) (i : Fin 4) : evalPair P Q (hFixX i) = P (Fin.castAdd 4 i) := by
  simp [evalPair, hFixX]
theorem eval_pair_left_y (P Q : Fin 8 → ℂ) (i : Fin 4) : evalPair P Q (fixCoord i) = P (Fin.natAdd 4 i) := by
  simp [evalPair, fixCoord]
theorem eval_pair_right_x (P Q : Fin 8 → ℂ) (i : Fin 4) : evalPair P Q (secondVariable i) = Q (Fin.castAdd 4 i) := by
  simp [evalPair, secondVariable]
theorem eval_pair_right_y (P Q : Fin 8 → ℂ) (i : Fin 4) : evalPair P Q (fourthVariable i) = Q (Fin.natAdd 4 i) := by
  simp [evalPair, fourthVariable]

theorem pair_taylor_vanishes_on_curve_ideal (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.toPoint2 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.toPoint2 i)) :
    ∀ p ∈ pairCurveIdeal Λ J, pairTaylorHom Λ u P Q p = 0 := by
  have hle : pairCurveIdeal Λ J ≤ RingHom.ker (pairTaylorHom Λ u P Q) := by
    rw [pairCurveIdeal, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine taylor_zero_of_annihilated _ _ _ (fun j => curve_deriv_left_relation Λ (pair_deriv_is_curve_derivation Λ u j) i) ?_
      show evalPair P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eval_pair_left_x, eval_pair_left_y,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine taylor_zero_of_annihilated _ _ _ (fun j => curve_deriv_right_relation Λ (pair_deriv_is_curve_derivation Λ u j) i) ?_
      show evalPair P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eval_pair_right_x, eval_pair_right_y,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem eval_pair_x_difference (P Q : Fin 8 → ℂ) (i : Fin 4) :
    evalPair P Q (hInvol i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [hInvol, map_sub, eval_pair_left_x, eval_pair_right_x]

theorem partial_add_pair_taylor_eq_extended (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ coordinateSubspace J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.toPoint2 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.toPoint2 i))
    (hNonzero : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (hCastAddEq : ∀ i ∈ J, R (Fin.castAdd 4 i) = evalPair P Q (additionXNumerator l i) * (evalPair P Q (hInvol i))⁻¹ ^ 2)
    (hNatAddEq : ∀ i ∈ J, R (Fin.natAdd 4 i) = evalPair P Q (addYNumerator l i) * (evalPair P Q (hInvol i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : ArithmeticCompatibleForms) :
    partialAddHom l J (pairTaylorHom Λ u P Q) b = extendedTaylorHom Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (pairTaylorHom Λ u P Q (hInvol i)) ≠ 0 := by
    intro i hi
    rw [constant_coeff_pair_taylor, eval_pair_x_difference]
    exact sub_ne_zero.mpr (hNonzero i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (partialAddCoords l J (pairTaylorHom Λ u P Q) k) = R k := by
    intro k
    rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [partialAddCoords, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constant_coeff_pair_taylor, constant_coeff_pair_taylor, hCastAddEq i hi]
      · rw [constant_coeff_pair_taylor, eval_pair_right_x, (hoff i hi).1]
    · simp only [partialAddCoords, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constant_coeff_pair_taylor, constant_coeff_pair_taylor, hNatAddEq i hi]
      · rw [constant_coeff_pair_taylor, eval_pair_right_y, (hoff i hi).2]
  refine series_eq_of_pderiv_and_constant (fun j => ⇑(Λ.coordWeight (extendedDirections Λ u j))) _ _ (fun j b => ?_)
    (fun j b => pderiv_extended_taylor Λ u R j b) (fun b => ?_) b
  · exact pderiv_partial_add_hom Λ J (pairTaylorHom Λ u P Q) (pairDerivations Λ u) (pairDirections Λ u) (extendedDirections Λ u) (pair_deriv_is_curve_derivation Λ u) (extended_direction_eq_pair_sum Λ u)
      (pair_left_direction_zero_off Λ u J hu) (pderiv_pair_taylor Λ u P Q) (taylor_ring_hom_C _ _) (pair_taylor_vanishes_on_curve_ideal Λ u J P Q hP hQ) hu0 j b
  · rw [constant_coeff_partial_add_hom J (pairTaylorHom Λ u P Q) R hgen, constant_coeff_extended_taylor]

theorem restrict_pair_taylor_eq_spec_taylor (P Q : Fin 8 → ℂ) (H : PairedCoordinatePolynomial) :
    setFirstTwoVariablesZero m (pairTaylorHom Λ u P Q H) =
      formalTaylorSeries2 (fun j => Λ.coordWeight (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show setFirstTwoVariablesZero m (formalTaylorSeries2 (pairDerivations Λ u) (evalPair P Q).toRingHom H) = _
  rw [set_first_two_zero_taylor_series]
  have hδ : (fun j : Fin m => pairDerivations Λ u j.succ.succ) = fun j => leftDirectionalDerivation Λ (u j) := by
    funext j; simp [pairDerivations, Fin.cons_succ]
  rw [hδ]
  ext μ
  show formalTaylorSeries2 _ _ H μ = formalTaylorSeries2 _ _ (spec Q H) μ
  unfold formalTaylorSeries2
  rw [iterated_deriv_intertwine (fun j => Λ.coordWeight (u j)) (fun j => leftDirectionalDerivation Λ (u j)) (spec Q)
    (fun j b => spec_left_deriv Λ Q (u j) b)]
  congr 1
  exact (aeval_spec_eq_eval_pair P Q _).symm

theorem restrict_extended_taylor (R : Fin 8 → ℂ) (b : ArithmeticCompatibleForms) :
    setFirstTwoVariablesZero m (extendedTaylorHom Λ u R b) = formalTaylorSeries2 (fun j => Λ.coordWeight (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show setFirstTwoVariablesZero m (formalTaylorSeries2 (remainderTerm Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [set_first_two_zero_taylor_series]
  have hδ : (fun j : Fin m => remainderTerm Λ u j.succ.succ) = fun j => Λ.coordWeight (u j) := by
    funext j; simp [remainderTerm, extendedDirections, Fin.cons_succ]
  rw [hδ]

theorem pair_taylor_mixed_deriv (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : PairedCoordinatePolynomial) :
    pairTaylorHom Λ u P Q (rightMixedDerivative Λ κ H) = iteratedPderiv4 (κ 0) (κ 1) (pairTaylorHom Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (pairTaylorHom Λ u P Q x) =
      pairTaylorHom Λ u P Q (rightDirectionalDerivation Λ Λ.hWidthBound x) := fun x => by
    rw [pderiv_pair_taylor]; simp [pairDerivations, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (pairTaylorHom Λ u P Q x) =
      pairTaylorHom Λ u P Q (rightDirectionalDerivation Λ Λ.periodVector3 x) := fun x => by
    rw [pderiv_pair_taylor]; simp [pairDerivations, Fin.cons_zero, Fin.cons_succ]
  simp only [iteratedPderiv4]
  rw [iterate_intertwine _ _ _ h1 (κ 1) H, iterate_intertwine _ _ _ h0 (κ 0)]
  rfl

theorem extended_taylor_mixed_deriv (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : ArithmeticCompatibleForms) :
    extendedTaylorHom Λ u R (Λ.iteratedDerivation4 κ b) = iteratedPderiv4 (κ 0) (κ 1) (extendedTaylorHom Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (extendedTaylorHom Λ u R x) =
      extendedTaylorHom Λ u R (Λ.coordWeight Λ.hWidthBound x) := fun x => by
    rw [pderiv_extended_taylor]; simp [remainderTerm, extendedDirections, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (extendedTaylorHom Λ u R x) =
      extendedTaylorHom Λ u R (Λ.coordWeight Λ.periodVector3 x) := fun x => by
    rw [pderiv_extended_taylor]; simp [remainderTerm, extendedDirections, Fin.cons_zero, Fin.cons_succ]
  simp only [iteratedPderiv4]
  rw [iterate_intertwine _ _ _ h1 (κ 1) b, iterate_intertwine _ _ _ h0 (κ 0)]
  rfl

end Local

end

end CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

namespace CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z MvPolynomial

noncomputable section

theorem not_mem_lattice_of_two_mul {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem eval_pair_add_x_numerator {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    evalPair P Q (additionXNumerator l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (legendreA2Coeff l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [additionXNumerator]
  simp only [map_sub, map_mul, map_pow, map_add, eval_pair_left_x, eval_pair_left_y, eval_pair_right_x, eval_pair_right_y,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem eval_pair_add_y_numerator {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    evalPair P Q (addYNumerator l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (legendreA2Coeff l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [addYNumerator]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, eval_pair_left_x, eval_pair_left_y, eval_pair_right_y,
    eval_pair_x_difference, eval_pair_add_x_numerator]

theorem translated_taylor_span_inclusions {l : ℂ} (Λ : PeriodData l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal ArithmeticCompatibleForms)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (hdeg : ∀ i, F.degreeOf i < D) (huMem3 : ∀ j, u j ∈ coordinateSubspace J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ coordinateSubspace J) (hgen : GeneralPosition2 Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : IsAdmissibleExtension Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      directionalTaylorSeries Λ u (p1 + γ) (spec (Λ.energy (z - p1)) (rightMixedDerivative Λ κ (transformedPolynomial2 l J D F))) ∈
        translatedTaylorIdeal Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ vanishingIdeal5 Λ F n, directionalTaylorSeries Λ u (z + γ) b ∈
      Ideal.span (directionalTaylorSeries Λ u (p1 + γ) '' specializedTranslationPolynomials Λ F D n p J Γ p1)) := by
  have hShifted : avoidsCoordinateLattices Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.energy (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.energy (p1 + γ) (Fin.castAdd 4 i)) (Λ.toPoint2 i) := by
    intro i hi
    rw [MultiplicityGeometry.uniformization_x_coordinate, MultiplicityGeometry.uniformization_y_coordinate]
    exact uniformized_y_sq_eq_cubic Λ i _ (not_mem_lattice_of_two_mul ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.energy (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.energy (z - p1) (Fin.castAdd 4 i)) (Λ.toPoint2 i) := by
    intro i
    rw [MultiplicityGeometry.uniformization_x_coordinate, MultiplicityGeometry.uniformization_y_coordinate]
    exact uniformized_y_sq_eq_cubic Λ i _ (hz.2.1 i)
  have hNonzero : ∀ i ∈ J, Λ.energy (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.energy (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [MultiplicityGeometry.uniformization_x_coordinate, MultiplicityGeometry.uniformization_x_coordinate]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hCoordAdd := fun i (hi : i ∈ J) => shiftedWeierstrassX_add Λ i ((p1 + γ) i) ((z - p1) i)
    (not_mem_lattice_of_two_mul ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact hShifted i)
    ((hz.2.2 γ hγ).2 i hi)
  have hCastAddEq : ∀ i ∈ J, Λ.energy (z + γ) (Fin.castAdd 4 i) =
      evalPair (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (additionXNumerator l i) *
        (evalPair (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (hInvol i))⁻¹ ^ 2 := by
    intro i hi
    rw [eval_pair_add_x_numerator, eval_pair_x_difference]
    simp only [MultiplicityGeometry.uniformization_x_coordinate, MultiplicityGeometry.uniformization_y_coordinate]
    rw [hsum, (hCoordAdd i hi).1]
  have hNatAddEq : ∀ i ∈ J, Λ.energy (z + γ) (Fin.natAdd 4 i) =
      evalPair (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (addYNumerator l i) *
        (evalPair (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (hInvol i))⁻¹ ^ 3 := by
    intro i hi
    rw [eval_pair_add_y_numerator, eval_pair_x_difference]
    simp only [MultiplicityGeometry.uniformization_x_coordinate, MultiplicityGeometry.uniformization_y_coordinate]
    rw [hsum, (hCoordAdd i hi).2]
  have hoff : ∀ i ∉ J, Λ.energy (z + γ) (Fin.castAdd 4 i) = Λ.energy (z - p1) (Fin.castAdd 4 i) ∧
      Λ.energy (z + γ) (Fin.natAdd 4 i) = Λ.energy (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have hGammaZero : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [hGammaZero, hpi]
    refine ⟨?_, ?_⟩
    · rw [MultiplicityGeometry.uniformization_x_coordinate, MultiplicityGeometry.uniformization_x_coordinate, e]
    · rw [MultiplicityGeometry.uniformization_y_coordinate, MultiplicityGeometry.uniformization_y_coordinate, e]
  have hKey := partial_add_pair_taylor_eq_extended Λ u J huMem3 _ _ _ hP hQ hNonzero hCastAddEq hNatAddEq hoff
  have hEnergyProduct : ∀ i ∈ J, pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (hInvol i) *
      (pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (hInvol i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [constant_coeff_pair_taylor, eval_pair_x_difference]; exact sub_ne_zero.mpr (hNonzero i hi))
  have hnum := map_parameterSet_eq_mul (l := l) (pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1))) (taylor_ring_hom_C _ _) J D F
    hdeg hEnergyProduct
  rw [hKey] at hnum
  have hConstCoeffNe : MvPowerSeries.constantCoeff
      (pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (addDenominatorProduct J D)) ≠ 0 := by
    rw [constant_coeff_pair_taylor, addDenominatorProduct, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, eval_pair_x_difference]; exact pow_ne_zero _ (sub_ne_zero.mpr (hNonzero i hi))
  have hMulInv := MvPowerSeries.mul_inv_cancel _ hConstCoeffNe
  have hShiftEval2 : extendedTaylorHom Λ u (Λ.energy (z + γ)) (embedXVariables F) =
      (pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (addDenominatorProduct J D))⁻¹ *
        pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (transformedPolynomial2 l J D F) := by
    rw [hnum]
    linear_combination (-(extendedTaylorHom Λ u (Λ.energy (z + γ)) (embedXVariables F))) * hMulInv
  have hSpecEq : ∀ H, directionalTaylorSeries Λ u (p1 + γ) (spec (Λ.energy (z - p1)) H) =
      setFirstTwoVariablesZero m (pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) H) := fun H =>
    (restrict_pair_taylor_eq_spec_taylor Λ u _ _ H).symm
  have hEvalEq : ∀ b, directionalTaylorSeries Λ u (z + γ) b = setFirstTwoVariablesZero m (extendedTaylorHom Λ u (Λ.energy (z + γ)) b) := fun b =>
    (restrict_extended_taylor Λ u _ b).symm
  have hEvalMulLeft : ∀ a' b', setFirstTwoVariablesZero m (iteratedPderiv4 a' b' (extendedTaylorHom Λ u (Λ.energy (z + γ)) (embedXVariables F))) =
      directionalTaylorSeries Λ u (z + γ) (Λ.iteratedDerivation4 ![a', b'] (embedXVariables F)) := by
    intro a' b'
    have h2 := extended_taylor_mixed_deriv Λ u (Λ.energy (z + γ)) ![a', b'] (embedXVariables F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [hEvalEq, h2]
  have hEvalMulRight : ∀ a' b', setFirstTwoVariablesZero m (iteratedPderiv4 a' b' (pairTaylorHom Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) (transformedPolynomial2 l J D F))) =
      directionalTaylorSeries Λ u (p1 + γ) (spec (Λ.energy (z - p1)) (rightMixedDerivative Λ ![a', b'] (transformedPolynomial2 l J D F))) := by
    intro a' b'
    have h2 := pair_taylor_mixed_deriv Λ u (Λ.energy (p1 + γ)) (Λ.energy (z - p1)) ![a', b'] (transformedPolynomial2 l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [hSpecEq, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [hSpecEq, pair_taylor_mixed_deriv, hnum]
    refine Ideal.span_le.mpr ?_ (restricted_mixed_deriv_mul_mem_span _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [hEvalMulLeft]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold vanishingIdeal5
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold vanishingIdeal5 at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, directionalTaylorSeries Λ u (z + γ) c =
        TaylorSeries2.taylorSeriesRingHom (fun j => Λ.coordWeight (u j)) (MvPolynomial.aeval (Λ.energy (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : TaylorSeries2.taylorSeriesRingHom (fun j => Λ.coordWeight (u j))
        (MvPolynomial.aeval (Λ.energy (z + γ))).toRingHom y = 0 := by
      have hle : curveIdeal Λ ≤ RingHom.ker (TaylorSeries2.taylorSeriesRingHom (fun j => Λ.coordWeight (u j))
          (MvPolynomial.aeval (Λ.energy (z + γ))).toRingHom) := by
        rw [curveIdeal, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine taylor_zero_of_annihilated _ _ _ (fun j => directional_deriv_curve_relation Λ (u j) i) ?_
        exact curve_ideal_vanishes_on_uniformization l Λ (z + γ) hShifted _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have hMemMap := Ideal.mem_map_of_mem (TaylorSeries2.taylorSeriesRingHom (fun j => Λ.coordWeight (u j))
      (MvPolynomial.aeval (Λ.energy (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at hMemMap
    refine Ideal.span_le.mpr ?_ hMemMap
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, hEvalEq, extended_taylor_mixed_deriv, hShiftEval2]
    refine Ideal.span_le.mpr ?_ (restricted_mixed_deriv_mul_mem_span _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [hEvalMulRight]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end CyclicIsogenyBounds.PeriodMethod.TaylorTranslation

namespace CyclicIsogenyBounds.PeriodMethod

theorem translated_taylor_ideal_eq : CyclicIsogenyBounds.PeriodMethod.Z.TranslationTaylorIdealEquality := by
  intro _ l Λ F D n p J Γ p1 m u hdeg huMem3 hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (TaylorTranslation.translated_taylor_span_inclusions Λ F D n p J Γ p1 u hdeg huMem3 hΓ hgen γ hγ z hz).1 κ hκ
  · rw [CyclicIsogenyBounds.PeriodMethod.Z.translatedTaylorIdeal, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (TaylorTranslation.translated_taylor_span_inclusions Λ F D n p J Γ p1 u hdeg huMem3 hΓ hgen γ hγ z hz).2 b hb

end CyclicIsogenyBounds.PeriodMethod
