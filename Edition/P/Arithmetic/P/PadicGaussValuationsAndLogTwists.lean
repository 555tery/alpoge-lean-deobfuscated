/- Reading edition
Constructs weighted Gauss valuations on rational functions over the p-adic algebraic
closure and combines coefficient estimates, directional orders, and finite breakpoint
arguments to derive consequences of approximate logarithms.
-/

import P.Arithmetic.V.ValuationComplexesAndApproximateDerivations

noncomputable section

namespace ArithmeticCore.ValuationComplexes

open Classical

namespace combined_consequences_of_approx_logs

open Polynomial

abbrev PadicClosure2 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

abbrev PadicRatFunc2 (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def ex {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (P : (PadicClosure2 p)[X]) : (PadicClosure2 p)[X] := P.comp (X + C a)

def shiftedWeightedPolynomialValuation {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k :
    ℤ) (P : (PadicClosure2 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

theorem mk_mul_mk3 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_zero_zero3 : mk 0 0 = 1 := rfl

theorem mk_pow3 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using mk_zero_zero3.symm
  | succ n ih =>
    rw [pow_succ, ih, mk_mul_mk3]
    congr 1 <;> push_cast <;> ring

theorem mk_ne_zero4 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_mono_left {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩

theorem mul_le_mul_of_bounds2 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem exists_log_norm_valuation (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (PadicClosure2 p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using mk_zero_zero3
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, mk_mul_mk3, add_zero, norm_mul]
        rw [Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have hl : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
          rcases le_total ‖x‖ ‖y‖ with h | h
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le h le_rfl))).trans (le_max_right _ _)
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le le_rfl h))).trans (le_max_left _ _)
        rcases le_total (Real.log ‖x‖) (Real.log ‖y‖) with h | h
        · rw [max_eq_right h] at hl
          exact (mk_mono_left hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (mk_mono_left hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩

theorem exists_coefficient_valuation (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (PadicClosure2 p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, mk_zero_zero3]⟩
  · obtain ⟨φ, hφ⟩ := exists_log_norm_valuation p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩

def gaussValue2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem gauss_value_zero2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ gaussValue2 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem gauss_value_one {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : gaussValue2 φ g P ≠ 0 := by
  intro h
  have h1 := gauss_value_zero2 φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem gauss_value_add_le_max {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    gaussValue2 φ g 0 = 0 := by
  simp only [gaussValue2, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeff_weight_le_gauss_value {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = gaussValue2 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < gaussValue2 φ g P := by
  obtain ⟨n0, hnNonneg, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = gaussValue2 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨hnNonneg, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (gauss_value_zero2 φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact gauss_value_one φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem gauss_value_mul_le {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    gaussValue2 φ g (P + Q) ≤ max (gaussValue2 φ g P) (gaussValue2 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (gauss_value_zero2 φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (gauss_value_zero2 φ g P n).trans (le_max_left _ _)

theorem gauss_value_mul_ge {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    gaussValue2 φ g (P * Q) ≤ gaussValue2 φ g P * gaussValue2 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (gauss_value_zero2 φ g P x.1) (gauss_value_zero2 φ g Q x.2)

theorem gauss_value_mul {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    gaussValue2 φ g (P * Q) = gaussValue2 φ g P * gaussValue2 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, gauss_value_add_le_max]
  by_cases hQ : Q = 0
  · simp [hQ, gauss_value_add_le_max]
  refine le_antisymm (gauss_value_mul_ge φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeff_weight_le_gauss_value φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeff_weight_le_gauss_value φ hg Q hQ
  have hA := gauss_value_one φ hg hP
  have hB := gauss_value_one φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have hProdBound : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, hProdBound, hs, hProdBound, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact mul_le_mul_of_bounds2 (hi' _ h) (gauss_value_zero2 φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (gaussValue2 φ g P)]
      exact mul_le_mul_of_bounds2 (hj' _ (by omega)) (gauss_value_zero2 φ g P _) hA
  calc gaussValue2 φ g P * gaussValue2 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, hProdBound, hi, hj]
    _ ≤ gaussValue2 φ g (P * Q) := gauss_value_zero2 φ g _ _

def gaussValuation2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := gaussValue2 φ g
  map_zero' := gauss_value_add_le_max φ g
  map_one' := by
    show gaussValue2 φ g 1 = 1
    rw [gaussValue2, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := gauss_value_mul φ hg
  map_add_le_max' := gauss_value_mul_le φ g

theorem exists_weighted_gauss_valuation (p : ℕ) [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (PadicClosure2 p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (PadicClosure2 p)[X]) : shiftedWeightedPolynomialValuation a t s k P = gaussValue2 φ (mk s k) (ex a P) := by
  unfold shiftedWeightedPolynomialValuation gaussValue2
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), mk_pow3,
    mk_mul_mk3]
  congr 1
  ring

theorem expansion_ne_zero {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) {P : (PadicClosure2 p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]

theorem exists_ratfunc_gauss_valuation (p : ℕ) [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (PadicRatFunc2 p) Γ, ∀ P : (PadicClosure2 p)[X],
      v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) = shiftedWeightedPolynomialValuation a t s k P := by
  obtain ⟨φ, hφ⟩ := exists_coefficient_valuation p t
  let V : Valuation (PadicClosure2 p)[X] Γ :=
    (gaussValuation2 φ (mk_ne_zero4 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (PadicClosure2 p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact gauss_value_one _ (mk_ne_zero4 s k)
      (expansion_ne_zero a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (PadicRatFunc2 p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, exists_weighted_gauss_valuation p a t s k φ hφ]
  rfl

def chosenDirectionalValuation {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (PadicRatFunc2 p) Γ :=
  Classical.choose (exists_ratfunc_gauss_valuation p a t s k)

theorem exists_ratfunc_derivation (K : Type*) [Field K] :
    ∃ D : Derivation K (RatFunc K) (RatFunc K), D RatFunc.X = 1 ∧
      ∀ P : K[X], D (algebraMap K[X] (RatFunc K) P) =
        algebraMap K[X] (RatFunc K) (derivative P) := by
  let F := RatFunc K
  let i : K[X] →+* F := algebraMap K[X] F
  let g : K[X] →+* TrivSqZeroExt F F :=
    { toFun := fun P => TrivSqZeroExt.inl (i P) + TrivSqZeroExt.inr (i (derivative P))
      map_one' := by ext <;> simp
      map_mul' := by
        intro P Q
        ext
        · simp
          ring
        · simp [derivative_mul, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := by intro P Q; ext <;> simp <;> ring }
  have hgf : ∀ P, (g P).fst = i P := fun P => by simp [g]
  have hgs : ∀ P, (g P).snd = i (derivative P) := fun P => by simp [g]
  have hg : ∀ y : nonZeroDivisors K[X], IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (y : K[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
    rw [hgf]
    have h2 := (IsFractionRing.injective K[X] F).ne this
    rw [map_zero] at h2
    exact isUnit_iff_ne_zero.mpr h2
  let L : F →+* TrivSqZeroExt F F := IsLocalization.lift (M := nonZeroDivisors K[X]) hg
  have hL3 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hL3 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, hL3, hgs]
    simp
  let leftKer : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' leftKer ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [hL3, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [hL3, hgs]

theorem exists_padic_ratfunc_derivation (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (PadicClosure2 p) (PadicRatFunc2 p) (PadicRatFunc2 p), D RatFunc.X = 1 ∧
      ∀ P : (PadicClosure2 p)[X], D (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) =
          algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (derivative P) := by
  exact exists_ratfunc_derivation (PadicClosure2 p)

def ratFuncDerivation2 (p : ℕ) [Fact p.Prime] : Derivation (PadicClosure2 p) (PadicRatFunc2 p) (PadicRatFunc2 p) :=
    Classical.choose (exists_padic_ratfunc_derivation p)

def IsApproximateLogarithm (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicClosure2 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicClosure2 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicClosure2 p)‖

def shiftedCoefficientLogTransform {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (b :
    PadicClosure2 p) (P : (PadicClosure2 p)[X]) : (PadicClosure2 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

def ratFuncApproximateDerivation {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (b :
    PadicClosure2 p) (g : PadicRatFunc2 p) : PadicRatFunc2 p :=
  (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
      (shiftedCoefficientLogTransform l b g.num) -
    algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b g.denom)) /
    algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ^ 2

theorem norm_add_le_max4 {p : ℕ} [Fact p.Prime] (x y : PadicClosure2 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_of_forall_le2 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → PadicClosure2 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max4 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem expansion_add2 {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (A B : (PadicClosure2 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem expansion_mul2 {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (A B : (PadicClosure2 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem expansion_sub {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (A B : (PadicClosure2 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem expansion_log_twist {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (b : PadicClosure2 p)
    (P : (PadicClosure2 p)[X]) (n : ℕ) :
    (ex b (shiftedCoefficientLogTransform l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (shiftedCoefficientLogTransform l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, shiftedCoefficientLogTransform, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem log_twist_constant {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (b c : PadicClosure2 p) :
    shiftedCoefficientLogTransform l b (C c) = C (c * l c) := by
  simp only [shiftedCoefficientLogTransform, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem mk_le_of_real_le {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mk_mul_eq_add (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem gauss_value_constant {p : ℕ} [Fact p.Prime] (b c : PadicClosure2 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    shiftedWeightedPolynomialValuation b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [shiftedWeightedPolynomialValuation, ex, C_comp, Polynomial.support_C hc]

theorem gauss_coeff_le {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) (P : (PadicClosure2 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ shiftedWeightedPolynomialValuation b true s k P := by
  unfold shiftedWeightedPolynomialValuation
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem gauss_value_le_of_coeff_bounds {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) (P : (PadicClosure2 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    shiftedWeightedPolynomialValuation b true s k P ≤ T := by
  unfold shiftedWeightedPolynomialValuation
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem weighted_term_le_of_norm_bound {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : PadicClosure2 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : PadicClosure2 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : PadicClosure2 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : PadicClosure2 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mk_mul_eq_add, zero_add]
  apply mk_le_of_real_le
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem log_norm_le_of_norm_bound {p : ℕ} [Fact p.Prime] {e a : PadicClosure2 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem log_twist_add_error_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) {ι : Type*}
    (s : Finset ι) (f : ι → PadicClosure2 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : PadicClosure2 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_sum_le_of_forall_le2 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (norm_add_le_max4 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem log_twist_mul_coeff_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p)
    (s : ℝ) (k : ℤ) (A B : (PadicClosure2 p)[X]) :
    shiftedWeightedPolynomialValuation b true s k (shiftedCoefficientLogTransform l b (A + B) -
        shiftedCoefficientLogTransform l b A - shiftedCoefficientLogTransform l b B) ≤
      mk (Real.log ‖(p : PadicClosure2 p)‖) 0 * max (shiftedWeightedPolynomialValuation b true s k A)
          (shiftedWeightedPolynomialValuation b true s k B) := by
  refine gauss_value_le_of_coeff_bounds b s k _ _ fun n hn => ?_
  have hc : (ex b (shiftedCoefficientLogTransform l b (A + B) - shiftedCoefficientLogTransform l b A -
      shiftedCoefficientLogTransform l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [expansion_mul2, coeff_sub, expansion_log_twist, expansion_add2, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := log_norm_le_of_norm_bound hn hb
    refine (weighted_term_le_of_norm_bound s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((gauss_coeff_le b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := log_norm_le_of_norm_bound hn hb
    refine (weighted_term_le_of_norm_bound s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((gauss_coeff_le b s k A n hA).trans (le_max_left _ _)) _

theorem log_twist_mul_error_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl : IsApproximateLogarithm p l)
    (a h : ℕ → PadicClosure2 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : PadicClosure2 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (norm_add_le_max4 _ _).trans (max_le ?_ ?_)
  · exact log_twist_add_error_bound l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_of_forall_le2 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem log_twist_product_estimate {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p)
    (s : ℝ) (k : ℤ) (A H : (PadicClosure2 p)[X]) :
    shiftedWeightedPolynomialValuation b true s k (shiftedCoefficientLogTransform l b (A * H) - A *
        shiftedCoefficientLogTransform l b H - shiftedCoefficientLogTransform l b A * H) ≤
      mk (Real.log ‖(p : PadicClosure2 p)‖) 0 * (shiftedWeightedPolynomialValuation b true s k A *
          shiftedWeightedPolynomialValuation b true s k H) := by
  refine gauss_value_le_of_coeff_bounds b s k _ _ fun n hn => ?_
  have hc : (ex b (shiftedCoefficientLogTransform l b (A * H) - A * shiftedCoefficientLogTransform l b H -
      shiftedCoefficientLogTransform l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [expansion_mul2, coeff_sub, expansion_log_twist, expansion_sub, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := log_twist_mul_error_bound l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have hLogNonneg3 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := log_norm_le_of_norm_bound hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul hLogNonneg3
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul hLogNonneg3
  refine (weighted_term_le_of_norm_bound s k n _ _ hn hLogNonneg3 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mk_mul_eq_add, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (gauss_coeff_le b s k A _ hA) (gauss_coeff_le b s k H _ hH)

def logTwistQuotient {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (b : PadicClosure2 p) (A B :
    (PadicClosure2 p)[X]) : PadicRatFunc2 p :=
  (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) B * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
      (shiftedCoefficientLogTransform l b A) -
    algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) A * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b B)) /
    algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) B ^ 2

theorem log_twist_quotient_eq {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (b : PadicClosure2 p) (g : PadicRatFunc2 p) :
    ratFuncApproximateDerivation l b g = logTwistQuotient l b g.num g.denom := rfl

theorem ratfunc_gauss_map_polynomial {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) (P : (PadicClosure2 p)[X]) :
    chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) =
        shiftedWeightedPolynomialValuation b true s k P :=
  Classical.choose_spec (exists_ratfunc_gauss_valuation p b true s k) P

theorem ratfunc_gauss_prime {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) :
    chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) = mk (Real.log ‖(p : PadicClosure2 p)‖) 0 := by
  have hp : (p : PadicClosure2 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : PadicRatFunc2 p) = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C (p : PadicClosure2 p)) := by simp
  rw [e, ratfunc_gauss_map_polynomial, gauss_value_constant b _ s k hp]

theorem valuation_error_le_of_mul {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem quotient_error_identity {F : Type*} [Field F] (x y h hxBound3 hyBound2 dehomogenize11 errX errY : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * errX - x * h * errY) / (y * h) ^ 2 - (y * hxBound3 - x * hyBound2) / y ^ 2 =
      (errX - x * dehomogenize11 - hxBound3 * h) / (y * h) - x * (errY - y * dehomogenize11 - hyBound2 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem log_twist_quotient_error_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p) (s : ℝ)
    (k : ℤ) (X Y H : (PadicClosure2 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    chosenDirectionalValuation b true s k (logTwistQuotient l b (X * H) (Y * H) - logTwistQuotient l b X Y) ≤
      chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) *
        chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X /
            algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) Y) := by
  have hY' : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) Y ≠ 0 := by simpa using hY
  have hHReal : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) H ≠ 0 := by simpa using hH
  have hm := log_twist_product_estimate l hl b s k
  simp only [← ratfunc_gauss_map_polynomial, map_sub, map_mul] at hm
  unfold logTwistQuotient
  rw [map_mul, map_mul, quotient_error_identity _ _ _ _ _ _ _ _ hY' hHReal]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine valuation_error_le_of_mul _ _ _ (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X * algebraMap
      (PadicClosure2 p)[X] (PadicRatFunc2 p) H)
      _ _ ?_ (by field_simp)
    rw [ratfunc_gauss_prime, map_mul]
    exact hm X H
  · refine valuation_error_le_of_mul _ _ _ (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X *
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) Y * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) H)) _ _ ?_ (by field_simp)
    rw [ratfunc_gauss_prime, map_mul, map_mul]
    calc _ ≤ chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X) *
        (mk (Real.log ‖(p : PadicClosure2 p)‖) 0 *
          (chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) Y) *
            chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem valuation_two_errors_le {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y hOneLeZ2 topGram : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = hOneLeZ2) (h2 : t2 / y = topGram) :
    v (e / y) ≤ c * max (v hOneLeZ2) (v topGram) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (valuation_error_le_of_mul v c e t2 y topGram h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (valuation_error_le_of_mul v c e t1 y hOneLeZ2 h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem generator_pencil_quotient_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p) (s : ℝ)
    (k : ℤ) (A B : (PadicClosure2 p)[X]) (hB : B ≠ 0) :
    chosenDirectionalValuation b true s k (logTwistQuotient l b A B -
        ratFuncApproximateDerivation l b (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) A / algebraMap
            (PadicClosure2 p)[X] (PadicRatFunc2 p) B)) ≤
      chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) *
        chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) A /
            algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) A / algebraMap (PadicClosure2 p)[X]
      (PadicRatFunc2 p) B)
  have hB' : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) B ≠ 0 := by simpa using hB
  have hND := RatFunc.num_div_denom
    (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) A / algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) B)
  set g := algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) A / algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) B with hg
  have hM' : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ≠ 0 := by simpa using hM
  have hIdem : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (PadicClosure2 p)[X] (PadicRatFunc2 p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at hND
    exact hND.symm
  have e : logTwistQuotient l b A B - ratFuncApproximateDerivation l b g =
      -(logTwistQuotient l b (A * g.denom) (B * g.denom) - logTwistQuotient l b A B) +
        (logTwistQuotient l b (g.num * B) (g.denom * B) - logTwistQuotient l b g.num g.denom) := by
    rw [log_twist_quotient_eq, hIdem, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact log_twist_quotient_error_bound l hl b s k A B g.denom hB hM
  · have := log_twist_quotient_error_bound l hl b s k g.num g.denom B hM hB
    rwa [hND] at this

theorem quotient_add_error_identity {F : Type*} [Field F] (a scaleK c e hDA2 hDistBound5 coeffDerivation de
    sigmaTensor errB hCoprimeSymm errE : F)
    (hb : scaleK ≠ 0) (he : e ≠ 0) :
    ((scaleK * e) * sigmaTensor - (a * e + c * scaleK) * errE) / (scaleK * e) ^ 2 - (scaleK * hDA2 - a * hDistBound5) / scaleK ^ 2 -
        (e * coeffDerivation - c * de) / e ^ 2 =
      (sigmaTensor - errB - hCoprimeSymm) / (scaleK * e) + (errB - a * de - hDA2 * e) / (scaleK * e) +
        (hCoprimeSymm - c * hDistBound5 - coeffDerivation * scaleK) / (scaleK * e) -
        (a * e + c * scaleK) * (errE - scaleK * de - hDistBound5 * e) / ((scaleK * e) * (scaleK * e)) := by
  field_simp
  ring

theorem quotient_mul_error_identity {F : Type*} [Field F] (a scaleK c e hDA2 hDistBound5 coeffDerivation de errProd errE : F)
    (hb : scaleK ≠ 0) (he : e ≠ 0) :
    ((scaleK * e) * errProd - (a * c) * errE) / (scaleK * e) ^ 2 - a / scaleK * ((e * coeffDerivation - c * de) / e ^ 2) -
        c / e * ((scaleK * hDA2 - a * hDistBound5) / scaleK ^ 2) =
      (errProd - a * coeffDerivation - hDA2 * c) / (scaleK * e) -
        (a * c) * (errE - scaleK * de - hDistBound5 * e) / ((scaleK * e) * (scaleK * e)) := by
  field_simp
  ring

theorem generator_pencil_add_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p)
    (s : ℝ) (k : ℤ) (x : PadicRatFunc2 p) (X H : (PadicClosure2 p)[X]) :
    chosenDirectionalValuation b true s k (x * (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b (X * H)) -
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
            (shiftedCoefficientLogTransform l b H) -
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (shiftedCoefficientLogTransform l b X) * algebraMap
            (PadicClosure2 p)[X] (PadicRatFunc2 p) H)) ≤
      chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) *
        chosenDirectionalValuation b true s k (x * (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X *
            algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) H)) := by
  have hm := log_twist_product_estimate l hl b s k X H
  simp only [← ratfunc_gauss_map_polynomial, map_sub, map_mul] at hm
  rw [ratfunc_gauss_prime, map_mul, map_mul]
  calc _ ≤ chosenDirectionalValuation b true s k x * (mk (Real.log ‖(p : PadicClosure2 p)‖) 0 *
        (chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X) *
          chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (chosenDirectionalValuation b true s k) (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X)]
      exact mul_left_comm _ _ _

theorem generator_pencil_mul_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p)
    (s : ℝ) (k : ℤ) (X H : (PadicClosure2 p)[X]) :
    chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b (X + H)) -
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (shiftedCoefficientLogTransform l b X) - algebraMap
            (PadicClosure2 p)[X] (PadicRatFunc2 p) (shiftedCoefficientLogTransform l b H)) ≤
      chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) * max (chosenDirectionalValuation b true s k
          (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) X))
        (chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) H)) := by
  have ha := log_twist_mul_coeff_bound l hl b s k X H
  simp only [← ratfunc_gauss_map_polynomial, map_sub] at ha
  rwa [ratfunc_gauss_prime]

theorem generator_pencil_constant_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p)
    (s : ℝ) (k : ℤ) (g h : PadicRatFunc2 p) :
    chosenDirectionalValuation b true s k (ratFuncApproximateDerivation l b (g + h) - ratFuncApproximateDerivation l b g -
        ratFuncApproximateDerivation l b h) ≤
      chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) * max (chosenDirectionalValuation b true s k g)
          (chosenDirectionalValuation b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ≠ 0 := by simpa using hB
  have hEPrime : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := generator_pencil_quotient_bound l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : ratFuncApproximateDerivation l b (g + h) - ratFuncApproximateDerivation l b g - ratFuncApproximateDerivation l b h =
      -(logTwistQuotient l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - ratFuncApproximateDerivation l b (g + h)) +
        (logTwistQuotient l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          logTwistQuotient l b g.num g.denom - logTwistQuotient l b h.num h.denom) := by
    rw [log_twist_quotient_eq l b g, log_twist_quotient_eq l b h]; ring
  rw [e]
  have hmax : chosenDirectionalValuation b true s k (g + h) ≤ max (chosenDirectionalValuation b true s k g)
      (chosenDirectionalValuation b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [logTwistQuotient]
  rw [map_mul (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) g.denom h.denom,
    map_add (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) g.num h.denom,
    map_mul (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) h.num g.denom,
    quotient_add_error_identity _ _ _ _ _ _ _ _ _ (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b (g.num * h.denom)))
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (shiftedCoefficientLogTransform l b (h.num * g.denom))) _ hB' hEPrime]
  have hGoodAll : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.denom /
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have hEvalZero5 : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.num * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom /
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := generator_pencil_mul_bound l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) g.num h.denom,
      map_mul (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) h.num g.denom] at ha
    exact valuation_two_errors_le _ _ _ _ _ _ _ _ ha hGoodAll hEvalZero5
  · have hm := generator_pencil_add_bound l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_error_le_of_mul _ _ _ _ _ _ hm hGoodAll).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := generator_pencil_add_bound l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_error_le_of_mul _ _ _ _ _ _ hm hEvalZero5).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := generator_pencil_add_bound l hl b s k
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.denom +
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.num * algebraMap (PadicClosure2 p)[X]
            (PadicRatFunc2 p) g.denom) g.denom h.denom
    refine (valuation_error_le_of_mul _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem generator_pencil_prime_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p)
    (s : ℝ) (k : ℤ) (g h : PadicRatFunc2 p) :
    chosenDirectionalValuation b true s k (ratFuncApproximateDerivation l b (g * h) - g *
        ratFuncApproximateDerivation l b h - h * ratFuncApproximateDerivation l b g) ≤
      chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) * (chosenDirectionalValuation b true s k g *
          chosenDirectionalValuation b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ≠ 0 := by simpa using hB
  have hEPrime : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.denom ≠ 0 := by simpa using hE
  have hProdBound : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (g.num * h.num) /
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := generator_pencil_quotient_bound l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [hProdBound] at hR
  rw [← Valuation.map_mul (chosenDirectionalValuation b true s k) g h]
  have e : ratFuncApproximateDerivation l b (g * h) - g * ratFuncApproximateDerivation l b h - h * ratFuncApproximateDerivation l b g =
      -(logTwistQuotient l b (g.num * h.num) (g.denom * h.denom) - ratFuncApproximateDerivation l b (g * h)) +
        (logTwistQuotient l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num / algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom *
            logTwistQuotient l b h.num h.denom -
          algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.num / algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.denom *
            logTwistQuotient l b g.num g.denom) := by
    rw [hg, hh, log_twist_quotient_eq l b g, log_twist_quotient_eq l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [logTwistQuotient]
  rw [map_mul (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) g.denom h.denom,
    map_mul (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)) g.num h.num,
    quotient_mul_error_identity _ _ _ _ _ _ _ _ _ _ hB' hEPrime]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := generator_pencil_add_bound l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine valuation_error_le_of_mul _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := generator_pencil_add_bound l hl b s k
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) h.num) g.denom h.denom
    refine valuation_error_le_of_mul _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem generator_pencil_gauss_estimates {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p)
    (s : ℝ) (k : ℤ) :
    chosenDirectionalValuation b true s k (ratFuncApproximateDerivation l b (p : PadicRatFunc2 p) - p) ≤
      chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) * chosenDirectionalValuation b true s k (p : PadicRatFunc2 p) := by
  have hp0 : (p : PadicClosure2 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C (p : PadicClosure2 p)) / algebraMap (PadicClosure2 p)[X]
      (PadicRatFunc2 p) 1 =
      (p : PadicRatFunc2 p) := by simp
  have hR := generator_pencil_quotient_bound l hl b s k (C (p : PadicClosure2 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : logTwistQuotient l b (C (p : PadicClosure2 p)) 1 - (p : PadicRatFunc2 p) =
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C ((p : PadicClosure2 p) * (l p - 1 - l 1))) := by
    unfold logTwistQuotient
    rw [← C_1, log_twist_constant, log_twist_constant]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : ratFuncApproximateDerivation l b (p : PadicRatFunc2 p) - p =
      -(logTwistQuotient l b (C (p : PadicClosure2 p)) 1 - ratFuncApproximateDerivation l b (p : PadicRatFunc2 p)) +
        (logTwistQuotient l b (C (p : PadicClosure2 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, ratfunc_gauss_map_polynomial, ratfunc_gauss_prime]
  have h1 : ‖l 1‖ ≤ ‖(p : PadicClosure2 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : PadicClosure2 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (norm_add_le_max4 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : PadicClosure2 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [shiftedWeightedPolynomialValuation, ex]
  rw [gauss_value_constant b _ s k he]
  have hb : ‖(p : PadicClosure2 p) * (l p - 1 - l 1)‖ ≤ ‖(p : PadicClosure2 p)‖ * ‖(p : PadicClosure2 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using weighted_term_le_of_norm_bound s k 0 _ _ he hp0 hb

theorem exists_bounded_generator_pencil (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (b : PadicClosure2 p) (s : ℝ)
    (k : ℤ) : IsApproximateDerivation2 p (chosenDirectionalValuation b true s k) (ratFuncApproximateDerivation l b) :=
  ⟨generator_pencil_constant_bound l hl b s k, generator_pencil_prime_bound l hl b s k, generator_pencil_gauss_estimates l hl b s k⟩

theorem padic_norm_add_le_max {p : ℕ} [Fact p.Prime] (x y : PadicClosure2 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem mk_real_mul (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem mk_real_mono {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩

theorem mk_real_pow (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, mk_real_mul]
    congr 1
    push_cast
    ring

theorem padic_norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → PadicClosure2 p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (padic_norm_add_le_max _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem approx_log_one_bound {p : ℕ} [Fact p.Prime] {l : PadicClosure2 p → PadicClosure2 p} (hl : IsApproximateLogarithm p l) :
    ‖l 1‖ ≤ ‖(p : PadicClosure2 p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h

theorem norm_nat_cast_le_one {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : PadicClosure2 p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (padic_norm_add_le_max _ _).trans (max_le ih norm_one.le)

theorem approx_log_nat_mul_bound {p : ℕ} [Fact p.Prime] {l : PadicClosure2 p → PadicClosure2 p} (hl :
    IsApproximateLogarithm p l) (j : ℕ) :
    ‖(j : PadicClosure2 p) * l j‖ ≤ ‖(p : PadicClosure2 p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : PadicClosure2 p) 1
    have hm : max ‖(j : PadicClosure2 p)‖ ‖(1 : PadicClosure2 p)‖ ≤ 1 := max_le (norm_nat_cast_le_one j) norm_one.le
    have h3 : ‖((j : PadicClosure2 p) + 1) * l ((j : PadicClosure2 p) + 1) - (j : PadicClosure2 p) * l j - 1 * l 1‖ ≤
        ‖(p : PadicClosure2 p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : PadicClosure2 p) * l ((j + 1 : ℕ) : PadicClosure2 p) =
        (((j : PadicClosure2 p) + 1) * l ((j : PadicClosure2 p) + 1) - (j : PadicClosure2 p) * l j - 1 * l 1) +
          ((j : PadicClosure2 p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (padic_norm_add_le_max _ _).trans (max_le h3 ((padic_norm_add_le_max _ _).trans (max_le ih ?_)))
    simpa using approx_log_one_bound hl

theorem approx_log_power_bound {p : ℕ} [Fact p.Prime] {l : PadicClosure2 p → PadicClosure2 p} (hl :
    IsApproximateLogarithm p l) {β : PadicClosure2 p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : PadicClosure2 p) * l β‖ ≤ ‖(p : PadicClosure2 p)‖ := by
  induction m with
  | zero => simpa using approx_log_one_bound hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : PadicClosure2 p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : PadicClosure2 p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (padic_norm_add_le_max _ _).trans (max_le h ih)

theorem approx_log_binomial_bound {p : ℕ} [Fact p.Prime] {l : PadicClosure2 p → PadicClosure2 p} (hl :
    IsApproximateLogarithm p l) {ι : Type*}
    (s : Finset ι) (f : ι → PadicClosure2 p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : PadicClosure2 p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := padic_norm_sum_le s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : PadicClosure2 p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (padic_norm_add_le_max _ _).trans (max_le h3 (ih hs))

theorem approx_log_coeff_sum_bound {p : ℕ} [Fact p.Prime] {l : PadicClosure2 p → PadicClosure2 p} (hl :
    IsApproximateLogarithm p l) (c β : PadicClosure2 p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : PadicClosure2 p) * β ^ (n - k) * l (c * (n.choose k : PadicClosure2 p) * β ^ (n - k)) -
      c * (n.choose k : PadicClosure2 p) * β ^ (n - k) * (l c + ((n - k : ℕ) : PadicClosure2 p) * l β)‖ ≤
      ‖(p : PadicClosure2 p)‖ * M := by
  have hpM : 0 ≤ ‖(p : PadicClosure2 p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases hUpper13 : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hUpper13)]
    simpa using hpM
  by_cases hc0 : c = 0
  · simpa [hc0] using hpM
  set C : PadicClosure2 p := (n.choose k : PadicClosure2 p) with hCEq
  set q : PadicClosure2 p := β ^ (n - k) with hq
  have hCNonneg : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hUpper13).ne'
  have hqPos2 : q ≠ 0 := pow_ne_zero _ hβ
  have hnLarge : ‖C‖ ≤ 1 := norm_nat_cast_le_one _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc hUpper13
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : PadicClosure2 p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : PadicClosure2 p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have b1 : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : PadicClosure2 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : PadicClosure2 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero hCNonneg hqPos2)) (norm_nonneg _) hM
  have b2 : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : PadicClosure2 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : PadicClosure2 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hCNonneg hqPos2) (norm_nonneg _) hM
  have first_index_card_le_two_pow_T : ‖c * C * q * (l q - ((n - k : ℕ) : PadicClosure2 p) * l β)‖ ≤ ‖(p : PadicClosure2 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : PadicClosure2 p)‖]
    exact mul_le_mul hT (approx_log_power_bound hl hβ _) (norm_nonneg _) hM
  have first_construction_cost_le_size : ‖c * q * (C * l C)‖ ≤ ‖(p : PadicClosure2 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : PadicClosure2 p)‖]
    exact mul_le_mul (hc hUpper13) (approx_log_nat_mul_bound hl _) (norm_nonneg _) hM
  exact (padic_norm_add_le_max _ _).trans (max_le ((padic_norm_add_le_max _ _).trans
    (max_le ((padic_norm_add_le_max _ _).trans (max_le b1 b2)) first_index_card_le_two_pow_T)) first_construction_cost_le_size)

theorem real_gauss_coeff_le {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (P : (PadicClosure2 p)[X]) :
    chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) =
        shiftedWeightedPolynomialValuation a true s 0 P :=
  Classical.choose_spec (exists_ratfunc_gauss_valuation p a true s 0) P

theorem real_gauss_le_of_coeff_bounds {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (P : (PadicClosure2 p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) := by
  rw [real_gauss_coeff_le]
  unfold shiftedWeightedPolynomialValuation
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h

theorem real_gauss_mono {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s t : ℝ) (P : (PadicClosure2 p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) ≤ mk t 0 := by
  rw [real_gauss_coeff_le]
  unfold shiftedWeightedPolynomialValuation
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact mk_real_mono (h n (mem_support_iff.mp hn))

theorem real_gauss_term_comparison {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s t : ℝ) (e : PadicClosure2 p)
    (he : ‖e‖ ≤ Real.exp t) :
    chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C e)) ≤ mk t 0 := by
  refine real_gauss_mono a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn

theorem prime_weight_le_gauss_value {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) :
    mk (Real.log ‖(p : PadicClosure2 p)‖) 0 ≤ chosenDirectionalValuation a true s 0 (p : PadicRatFunc2 p) := by
  have hp : (p : PadicClosure2 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : PadicRatFunc2 p) = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C (p : PadicClosure2 p)) := by simp
  have h := real_gauss_le_of_coeff_bounds a s (C (p : PadicClosure2 p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h

theorem gauss_shifted_linear_le {p : ℕ} [Fact p.Prime] (a b : PadicClosure2 p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (X - C b)) ≤ mk s 0 := by
  refine real_gauss_mono a s s _ fun n hn => ?_
  rcases n with _ | _ | n
  · simp only [ex, sub_comp, X_comp, C_comp, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add] at hn ⊢
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hn
    rw [norm_sub_rev] at hpos
    have := (Real.log_le_iff_le_exp hpos).mpr hb
    rw [norm_sub_rev]
    simpa using this
  · simp [ex, coeff_X] at hn ⊢
  · exfalso
    apply hn
    simp [ex, coeff_X]

theorem gauss_shifted_power_le {p : ℕ} [Fact p.Prime] (a b : PadicClosure2 p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → PadicClosure2 p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (∑ k ∈ Finset.range N,
        C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (real_gauss_term_comparison a s _ _ (h k hk)) (pow_le_pow_left' (gauss_shifted_linear_le a b s hb) k)
    _ = mk t 0 := by
        rw [mk_real_pow, mk_real_mul]
        congr 1
        ring

theorem expansion_coeff_zero {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]

theorem expansion_coeff_translate {p : ℕ} [Fact p.Prime] (a b : PadicClosure2 p) (P : (PadicClosure2 p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [expansion_coeff_zero]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring

theorem expansion_sum_coeff {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → PadicClosure2 p) (q : (PadicClosure2 p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]

theorem log_twist_eq_sum {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (b : PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    shiftedCoefficientLogTransform l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [shiftedCoefficientLogTransform, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [expansion_coeff_zero]; exact Nat.lt_succ_self _), expansion_sum_coeff]

theorem polynomial_eq_centered_sum {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [expansion_coeff_zero]; exact Nat.lt_succ_self (P.natDegree))]
  rw [expansion_sum_coeff]

theorem centered_power_expansion {p : ℕ} [Fact p.Prime] (a b : PadicClosure2 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : PadicClosure2 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      (X - C a) ^ n := by
  have e : X - C a = (X - C b) + C (b - a) := by rw [C_sub]; ring
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢; omega
  rw [e, add_pow, ← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem centered_power_derivative_expansion {p : ℕ} [Fact p.Prime] (a b : PadicClosure2 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : PadicClosure2 p) * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (PadicClosure2 p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← centered_power_expansion a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hEstimate20 : ((m + 1 - k : ℕ) : PadicClosure2 p) * ((m + 1).choose k : PadicClosure2 p) =
      ((m + 1 : ℕ) : PadicClosure2 p) * (m.choose k : PadicClosure2 p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [hEstimate20, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : PadicClosure2 p) * ((m + 1).choose k : PadicClosure2 p) = 0 := by
      rw [hEstimate20, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp

theorem derivative_eq_centered_sum {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (PadicClosure2 p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [polynomial_eq_centered_sum a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp

theorem sum_weighted_sum_swap {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → PadicClosure2 p) (u : ℕ → ℕ → PadicClosure2 p)
    (Y : (PadicClosure2 p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring

theorem log_twist_change_center_identity {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (a b :
    PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    shiftedCoefficientLogTransform l b P - shiftedCoefficientLogTransform l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : PadicClosure2 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : PadicClosure2 p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : shiftedCoefficientLogTransform l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : PadicClosure2 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [log_twist_eq_sum l a P, ← sum_weighted_sum_swap]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [centered_power_expansion a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : PadicClosure2 p) * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [derivative_eq_centered_sum a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← sum_weighted_sum_swap]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [centered_power_derivative_expansion a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [log_twist_eq_sum l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem translated_coeff_norm_bound {p : ℕ} [Fact p.Prime] (c β : PadicClosure2 p) (s L : ℝ) (n k : ℕ) (hUpper13 : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hUpper13]
      congr 1
      ring

theorem log_twist_change_center_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (a b : PadicClosure2 p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (PadicClosure2 p)[X]) :
    chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
      (shiftedCoefficientLogTransform l b P - shiftedCoefficientLogTransform l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      chosenDirectionalValuation a true s 0 (p : PadicRatFunc2 p) * chosenDirectionalValuation a true s 0
          (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [shiftedCoefficientLogTransform, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [polynomial_eq_centered_sum a P]
    simp [h]
  obtain ⟨n0, hnNonneg, hmax⟩ := Finset.exists_max_image (ex a P).support
    (fun n => Real.log ‖(ex a P).coeff n‖ + n * s) (Polynomial.nonempty_support_iff.mpr hex)
  have hc : ∀ n, ‖(ex a P).coeff n‖ ≤
      Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - n * s) := by
    intro n
    by_cases h0 : (ex a P).coeff n = 0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    · have h1 := hmax n (mem_support_iff.mpr h0)
      have hpos : 0 < ‖(ex a P).coeff n‖ := norm_pos_iff.mpr h0
      rw [← Real.log_le_iff_le_exp hpos]
      linarith
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hp : (p : PadicClosure2 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hSumLe : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : PadicClosure2 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : PadicClosure2 p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : PadicClosure2 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases hUpper13 : k ≤ n
      · have h1 := translated_coeff_norm_bound _ _ s _ n k hUpper13 (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact norm_nat_cast_le_one _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hUpper13)]
        simpa using hM
    have h1 := approx_log_binomial_bound hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k)) hM hT
    rw [← expansion_coeff_translate] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : PadicClosure2 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : PadicClosure2 p) * l (b - a))‖ ≤
        ‖(p : PadicClosure2 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact padic_norm_sum_le _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        approx_log_coeff_sum_bound hl _ _ hβ n k hM fun hUpper13 => translated_coeff_norm_bound _ _ s _ n k hUpper13 (hc n) hb
    have e : ∀ x y z : PadicClosure2 p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : PadicClosure2 p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : PadicClosure2 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (padic_norm_add_le_max _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : PadicClosure2 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : PadicClosure2 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [log_twist_change_center_identity]
  calc _ ≤ mk (Real.log ‖(p : PadicClosure2 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        gauss_shifted_power_le a b s _ hb _ _ hSumLe
    _ = mk (Real.log ‖(p : PadicClosure2 p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (mk_real_mul _ _).symm
    _ ≤ _ := mul_le_mul' (prime_weight_le_gauss_value a s) (real_gauss_le_of_coeff_bounds a s P n0 (mem_support_iff.mp hnNonneg))

theorem generator_pencil_change_center_bound (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p →
    PadicClosure2 p) (hl : IsApproximateLogarithm p l) (a b : PadicClosure2 p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : PadicRatFunc2 p) :
    chosenDirectionalValuation a true s 0 (ratFuncApproximateDerivation l b g - ratFuncApproximateDerivation l a g -
        algebraMap (PadicClosure2 p) (PadicRatFunc2 p) ((b - a) * l (b - a)) * ratFuncDerivation2 p g) ≤
      chosenDirectionalValuation a true s 0 (p : PadicRatFunc2 p) * chosenDirectionalValuation a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PadicClosure2 p)[X] (PadicRatFunc2 p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num / algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (PadicClosure2 p)[X], ratFuncDerivation2 p (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) =
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (derivative P) := (Classical.choose_spec (exists_padic_ratfunc_derivation p)).2
  have hCAux : ∀ x : PadicClosure2 p, algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C x) =
      algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (PadicClosure2 p) (PadicClosure2 p)[X] (PadicRatFunc2 p), Polynomial.algebraMap_eq]
  have hKey : ratFuncDerivation2 p g = (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom *
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (derivative g.num) - algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num *
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (derivative g.denom)) /
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : ratFuncApproximateDerivation l b g - ratFuncApproximateDerivation l a g - algebraMap (PadicClosure2 p)
      (PadicRatFunc2 p) ((b - a) * l (b - a)) * ratFuncDerivation2 p g =
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b g.num - shiftedCoefficientLogTransform l a g.num - C ((b - a) *
            l (b - a)) * derivative g.num) -
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b g.denom - shiftedCoefficientLogTransform l a g.denom - C ((b -
            a) * l (b - a)) * derivative g.denom)) /
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ^ 2 := by
    unfold ratFuncApproximateDerivation
    rw [hKey]
    simp only [map_sub, map_mul, hCAux]
    ring
  set v := chosenDirectionalValuation a true s 0
  have hA : v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b g.num - shiftedCoefficientLogTransform l a g.num - C ((b - a) *
            l (b - a)) * derivative g.num) -
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (shiftedCoefficientLogTransform l b g.denom - shiftedCoefficientLogTransform l a g.denom - C ((b -
            a) * l (b - a)) * derivative g.denom)) ≤
      v (p : PadicRatFunc2 p) * v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num) *
        v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) *
            (v (p : PadicRatFunc2 p) * v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num)) :=
            mul_le_mul' le_rfl (log_twist_change_center_bound l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num) *
            (v (p : PadicRatFunc2 p) * v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom)) :=
            mul_le_mul' le_rfl (log_twist_change_center_bound l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : PadicRatFunc2 p) * v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num) *
        v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) * (v (algebraMap (PadicClosure2 p)[X]
            (PadicRatFunc2 p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]

def chooseInOpenBall {p : ℕ} [Fact p.Prime] (s : ℝ) (x : PadicClosure2 p) : PadicClosure2 p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s

abbrev DiscDirection {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) : Type :=
  Option {x : PadicClosure2 p // ‖x - a‖ ≤ Real.exp s ∧ chooseInOpenBall s x = x}

def discRepresentatives {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (s : ℝ) (x : PadicClosure2 p) : PadicClosure2 p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x

def discDirections {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a : PadicClosure2 p) (s : ℝ) :
    DiscDirection a s → PadicClosure2 p
  | none => a
  | some x => discRepresentatives Z s x.1

def directionSign {p : ℕ} [Fact p.Prime] {a : PadicClosure2 p} {s : ℝ} : DiscDirection a s → ℤ
  | none => 1
  | some _ => -1

theorem mk_mul_coords (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem mk_inv_coords (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem dim_mk2 (x : ℝ) (k : ℤ) : size2 (mk x k) = x := by
  simp [size2, mk]

theorem valuation_order_mk2 (x : ℝ) (k : ℤ) : secondaryOrder (mk x k) = -k := by
  simp [secondaryOrder, mk]

theorem dim_zero2 : size2 0 = 0 := by simp [size2]

theorem valuation_order_zero9 : secondaryOrder 0 = 0 := by simp [secondaryOrder]

theorem exists_mk_of_ne_zero (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem mk_le_mk_iff3 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem one_eq_mk3 : (1 : Γ) = mk 0 0 := rfl

theorem dim_div7 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    size2 (γ / δ) = size2 γ - size2 δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero γ hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_of_ne_zero δ hδ
  rw [div_eq_mul_inv, mk_inv_coords, mk_mul_coords]
  simp only [dim_mk2]; ring

theorem valuation_order_div11 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    secondaryOrder (γ / δ) = secondaryOrder γ - secondaryOrder δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero γ hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_of_ne_zero δ hδ
  rw [div_eq_mul_inv, mk_inv_coords, mk_mul_coords]
  simp only [valuation_order_mk2]; ring

theorem valuation_eq_num_div_denom {p : ℕ} [Fact p.Prime] (v : Valuation (PadicRatFunc2 p) Γ) (g : PadicRatFunc2 p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num) / v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) ∧
    v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num) ≠ 0 ∧
    v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g

theorem dim_eq_of_polynomial_eq {p : ℕ} [Fact p.Prime] (v w : Valuation (PadicRatFunc2 p) Γ)
    (h : ∀ P, size2 (v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P)) = size2 (w (algebraMap (PadicClosure2 p)[X]
        (PadicRatFunc2 p) P)))
    (g : PadicRatFunc2 p) : size2 (v g) = size2 (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨hWitness, hv1, hVSpec3⟩ := valuation_eq_num_div_denom v g hg
  obtain ⟨hw, hw1, hWeightAux4⟩ := valuation_eq_num_div_denom w g hg
  rw [hWitness, hw, dim_div7 _ _ hv1 hVSpec3, dim_div7 _ _ hw1 hWeightAux4, h, h]

theorem order_zero_of_polynomial_order_zero {p : ℕ} [Fact p.Prime] (v : Valuation (PadicRatFunc2 p) Γ)
    (h : ∀ P, secondaryOrder (v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P)) = 0) (g : PadicRatFunc2 p) :
        secondaryOrder (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, valuation_order_zero9]
  obtain ⟨hWitness, hv1, hVSpec3⟩ := valuation_eq_num_div_denom v g hg
  rw [hWitness, valuation_order_div11 _ _ hv1 hVSpec3, h, h, sub_zero]

theorem gauss_valuation_polynomial_eq {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (PadicClosure2 p)[X]) : chosenDirectionalValuation a t s k (algebraMap (PadicClosure2 p)[X]
        (PadicRatFunc2 p) P) = shiftedWeightedPolynomialValuation a t s k P := by
  unfold chosenDirectionalValuation; exact Classical.choose_spec (exists_ratfunc_gauss_valuation p a t s k) P

theorem expansion_eq_translate {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl

theorem expansion_support_nonempty {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (P : (PadicClosure2 p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [expansion_eq_translate, Ne, taylor_eq_zero]; exact h

theorem gauss_value_eq_support_term {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ) :
    shiftedWeightedPolynomialValuation a t s k (0 : (PadicClosure2 p)[X]) = 0 := by
  simp only [shiftedWeightedPolynomialValuation, ex, zero_comp, support_zero, Finset.sup_empty]; rfl

theorem gauss_dim_eq_sup_weight {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (k : ℤ)
    (P : (PadicClosure2 p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      shiftedWeightedPolynomialValuation a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold shiftedWeightedPolynomialValuation
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (expansion_support_nonempty a P h)) _

theorem gauss_dim_independent_of_order {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (k : ℤ) (P : (PadicClosure2 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ shiftedWeightedPolynomialValuation a true s k P := by
  unfold shiftedWeightedPolynomialValuation
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn

theorem gauss_order_zero_at_zero_weight {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (k : ℤ) (P : (PadicClosure2 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ size2 (shiftedWeightedPolynomialValuation a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := gauss_dim_eq_sup_weight a s k P hP
  have hle := gauss_dim_independent_of_order a s k P n hn
  rw [he] at hle ⊢
  rw [dim_mk2]
  rcases (mk_le_mk_iff3 _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem translated_polynomial_term_bound {p : ℕ} [Fact p.Prime] (Q : (PadicClosure2 p)[X]) (t : PadicClosure2 p) (s M : ℝ)
    (ht : ‖t‖ ≤ Real.exp s) (hM : ∀ m, Q.coeff m ≠ 0 → Real.log ‖Q.coeff m‖ + m * s ≤ M)
    (n : ℕ) (hn : (taylor t Q).coeff n ≠ 0) : Real.log ‖(taylor t Q).coeff n‖ + n * s ≤ M := by
  have key : ‖(taylor t Q).coeff n‖ ≤ Real.exp (M - n * s) := by
    rw [taylor_coeff, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro i _
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    by_cases hq : Q.coeff (i + n) = 0
    · rw [hq, norm_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
    have h1 := hM _ hq
    have hc : ‖(((i + n).choose n : ℕ) : PadicClosure2 p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (PadicClosure2 p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : PadicClosure2 p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith

theorem gauss_dim_change_center {p : ℕ} [Fact p.Prime] (a b : PadicClosure2 p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (PadicClosure2 p)[X]) :
    size2 (shiftedWeightedPolynomialValuation b true s k P) = size2 (shiftedWeightedPolynomialValuation a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [gauss_value_eq_support_term, gauss_value_eq_support_term]
  have gen : ∀ (c d : PadicClosure2 p) (k1_2 k2 : ℤ), ‖d - c‖ ≤ Real.exp s →
      size2 (shiftedWeightedPolynomialValuation d true s k1_2 P) ≤ size2 (shiftedWeightedPolynomialValuation c true s k2 P) := by
    intro c d k1_2 k2 hcd
    obtain ⟨n, hn, he⟩ := gauss_dim_eq_sup_weight d s k1_2 P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [expansion_eq_translate, expansion_eq_translate, taylor_taylor, sub_add_cancel]
    rw [he, dim_mk2]
    rw [hex] at hn ⊢
    exact translated_polynomial_term_bound (ex c P) (d - c) s _ hcd
      (fun m hm => gauss_order_zero_at_zero_weight c s k2 P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))

theorem algebra_map_eq_map_constant {p : ℕ} [Fact p.Prime] (x : PadicClosure2 p) :
    algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (PadicClosure2 p) (PadicClosure2 p)[X] (PadicRatFunc2 p)]; rfl

theorem gauss_valuation_constant {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (k : ℤ) (x : PadicClosure2 p)
    (hx : x ≠ 0) : shiftedWeightedPolynomialValuation a true s k (C x) = mk (Real.log ‖x‖) 0 := by
  unfold shiftedWeightedPolynomialValuation ex; rw [C_comp, support_C hx, Finset.sup_singleton]
  simp

theorem gauss_valuation_linear {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) (x : PadicClosure2 p)
    (hx : x ≠ 0) : chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [algebra_map_eq_map_constant, gauss_valuation_polynomial_eq, gauss_valuation_constant _ _ _ _ hx]

theorem gauss_dim_linear {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) (x : PadicClosure2 p) :
    secondaryOrder (chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, valuation_order_zero9]
  rw [gauss_valuation_linear _ _ _ _ hx, valuation_order_mk2]; rfl

theorem gauss_valuation_center_independent {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) :
    chosenDirectionalValuation a true s 0 (p : PadicRatFunc2 p) < 1 := by
  have hp0 : (p : PadicClosure2 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : PadicClosure2 p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]; exact PadicAlgCl.norm_extends p _
  have hlog : Real.log ‖(p : PadicClosure2 p)‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hp0) (hn ▸ Padic.norm_p_lt_one)
  rw [← map_natCast (algebraMap (PadicClosure2 p) (PadicRatFunc2 p)) p, gauss_valuation_linear _ _ _ _ hp0,
    one_eq_mk3, lt_iff_not_ge, mk_le_mk_iff3]
  rintro (h | ⟨h, -⟩) <;> linarith

theorem gauss_order_zero {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (g : PadicRatFunc2 p) :
    secondaryOrder (chosenDirectionalValuation a true s 0 g) = 0 := by
  refine order_zero_of_polynomial_order_zero _ (fun P => ?_) g
  rw [gauss_valuation_polynomial_eq]
  by_cases hP : P = 0
  · rw [hP, gauss_value_eq_support_term, valuation_order_zero9]
  obtain ⟨n, -, he⟩ := gauss_dim_eq_sup_weight a s 0 P hP
  rw [he, valuation_order_mk2]; simp

theorem gauss_scaled_coordinate_value {p : ℕ} [Fact p.Prime] (a ρ : PadicClosure2 p) (s : ℝ) (hρ : ρ ≠ 0)
    (hRhoAux5 : Real.log ‖ρ‖ = s) (P : (PadicClosure2 p)[X]) : ∃ x : PadicClosure2 p,
      chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) =
        chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨n, hn, he⟩ := gauss_dim_eq_sup_weight a s 0 P hP
  have hc := mem_support_iff.mp hn
  refine ⟨(ex a P).coeff n * ρ ^ n, ?_⟩
  rw [gauss_valuation_polynomial_eq, he, gauss_valuation_linear _ _ _ _ (mul_ne_zero hc (pow_ne_zero _ hρ)),
    norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)), Real.log_pow, hRhoAux5]
  simp

theorem gauss_scaled_coordinate_order {p : ℕ} [Fact p.Prime] (a ρ : PadicClosure2 p) (s : ℝ) (hρ : ρ ≠ 0)
    (hRhoAux5 : Real.log ‖ρ‖ = s) (g : PadicRatFunc2 p) :
    ∃ x : PadicClosure2 p, chosenDirectionalValuation a true s 0 g = chosenDirectionalValuation a true s 0
        (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨hWitness, -, -⟩ := valuation_eq_num_div_denom (chosenDirectionalValuation a true s 0) g hg
  obtain ⟨x, hx⟩ := gauss_scaled_coordinate_value a ρ s hρ hRhoAux5 g.num
  obtain ⟨y, hy⟩ := gauss_scaled_coordinate_value a ρ s hρ hRhoAux5 g.denom
  exact ⟨x / y, by rw [hWitness, hx, hy, ← map_div₀ (chosenDirectionalValuation a true s 0),
    ← map_div₀ (algebraMap (PadicClosure2 p) (PadicRatFunc2 p))]⟩

theorem disc_directions_finite {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a : PadicClosure2 p) (s : ℝ)
    (d : DiscDirection a s) : ‖discDirections Z a s d - a‖ ≤ Real.exp s := by
  rcases d with _ | ⟨x, hx, -⟩
  · simp [discDirections, (Real.exp_pos s).le]
  · simp only [discDirections, discRepresentatives]
    split_ifs with h
    · have he := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) h
      calc ‖Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - a‖
          = ‖(Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - x) + (x - a)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ Real.exp s := max_le he.2.le hx
    · exact hx

theorem exists_scaled_coordinate {p : ℕ} [Fact p.Prime] (a ρ : PadicClosure2 p) (s : ℝ) (hρ : ρ ≠ 0)
    (hRhoAux5 : Real.log ‖ρ‖ = s) :
    ∃ σ : PadicRatFunc2 p, (∀ P : (PadicClosure2 p)[X], chosenDirectionalValuation a true s 0 (Polynomial.aeval σ P) =
        P.support.sup fun n => chosenDirectionalValuation a true s 0 (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (PadicClosure2 p)[X], chosenDirectionalValuation a true s 0
        (g - Polynomial.aeval σ P / Polynomial.aeval σ Q) < chosenDirectionalValuation a true s 0 g := by
  have hA : ∀ P : (PadicClosure2 p)[X],
      Polynomial.aeval (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C ρ⁻¹ * (X - C a))) P =
        algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (P.comp (C ρ⁻¹ * (X - C a))) := fun P => by
    rw [Polynomial.aeval_algebraMap_apply, ← comp_eq_aeval]
  refine ⟨algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C ρ⁻¹ * (X - C a)), fun P => ?_, fun g hg => ?_⟩
  · rw [hA, gauss_valuation_polynomial_eq]
    have hex : ex a (P.comp (C ρ⁻¹ * (X - C a))) = P.comp (C ρ⁻¹ * X) := by
      unfold ex
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    unfold shiftedWeightedPolynomialValuation; rw [hex]
    have hsupp : (P.comp (C ρ⁻¹ * X)).support = P.support := by
      ext n; simp [mem_support_iff, hρ]
    rw [hsupp]
    refine Finset.sup_congr rfl fun n hn => ?_
    have hc := mem_support_iff.mp hn
    rw [gauss_valuation_linear _ _ _ _ hc, comp_C_mul_X_coeff, norm_mul, norm_pow, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hc)
        (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hρ))),
      Real.log_pow, Real.log_inv, hRhoAux5]
    simp only [ite_true]
    congr 1
    · ring
    · simp
  · refine ⟨g.num.comp (C a + C ρ * X), g.denom.comp (C a + C ρ * X), ?_⟩
    have hX : (C a + C ρ * X).comp (C ρ⁻¹ * (X - C a)) = (X : (PadicClosure2 p)[X]) := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hρ, C_1, one_mul, add_sub_cancel]
    rw [hA, hA, comp_assoc, comp_assoc, hX, comp_X, comp_X, RatFunc.num_div_denom, sub_self,
      map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)

theorem map_polynomial_eq_aeval {p : ℕ} [Fact p.Prime] (Q : (PadicClosure2 p)[X]) :
    algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) Q ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨Q, by change aeval _ Q = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem exists_polynomial_of_mem_adjoin {p : ℕ} [Fact p.Prime] (g : PadicRatFunc2 p)
    (hg : g ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)}) :
    ∃ P : (PadicClosure2 p)[X], g = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  exact ⟨P, by change aeval _ P = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem ratfunc_derivation_map_polynomial {p : ℕ} [Fact p.Prime] (P : (PadicClosure2 p)[X]) :
    ratFuncDerivation2 p (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) = algebraMap (PadicClosure2 p)[X]
        (PadicRatFunc2 p) (derivative P) := by
  unfold ratFuncDerivation2; exact (Classical.choose_spec (exists_padic_ratfunc_derivation p)).2 P

theorem generator_pencil_on_adjoin {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (s : ℝ) :
    ∀ g ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)},
      ratFuncDerivation2 p g ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)} ∧
      (∀ b, ratFuncApproximateDerivation l b g ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)}) ∧
      ∀ b, 0 ≤ secondaryOrder (chosenDirectionalValuation b true s (-1) g) := by
  intro g hg
  obtain ⟨P, rfl⟩ := exists_polynomial_of_mem_adjoin g hg
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [ratfunc_derivation_map_polynomial]; exact map_polynomial_eq_aeval _
  · unfold ratFuncApproximateDerivation
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, one_pow, div_one, one_mul]
    exact Subalgebra.sub_mem _ (map_polynomial_eq_aeval _)
      (Subalgebra.mul_mem _ (map_polynomial_eq_aeval _) (map_polynomial_eq_aeval _))
  · rw [gauss_valuation_polynomial_eq]
    by_cases hP : P = 0
    · rw [hP, gauss_value_eq_support_term, valuation_order_zero9]
    obtain ⟨n, -, he⟩ := gauss_dim_eq_sup_weight b s (-1) P hP
    rw [he, valuation_order_mk2]; omega

theorem exists_disc_valuation_data (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (Z :
    Finset (PadicClosure2 p)) (a c : PadicClosure2 p) :
    (∀ d : DiscDirection a (Real.log ‖c‖), ‖discDirections Z a (Real.log ‖c‖) d - a‖ ≤ Real.exp (Real.log ‖c‖)) ∧
    chosenDirectionalValuation a true (Real.log ‖c‖) 0 (p : PadicRatFunc2 p) < 1 ∧
    (∀ g, secondaryOrder (chosenDirectionalValuation a true (Real.log ‖c‖) 0 g) = 0) ∧
    (∀ (b : PadicClosure2 p) (k : ℤ) (g : PadicRatFunc2 p), ‖b - a‖ ≤ Real.exp (Real.log ‖c‖) →
      size2 (chosenDirectionalValuation b true (Real.log ‖c‖) k g) = size2 (chosenDirectionalValuation a true (Real.log ‖c‖) 0 g)) ∧
    (∀ (b : PadicClosure2 p) (k : ℤ) (x : PadicClosure2 p), secondaryOrder (chosenDirectionalValuation b true
        (Real.log ‖c‖) k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)) = 0) ∧
    (∀ g, ∃ x : PadicClosure2 p, chosenDirectionalValuation a true (Real.log ‖c‖) 0 g =
      chosenDirectionalValuation a true (Real.log ‖c‖) 0 (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)) ∧
    (∃ s : PadicRatFunc2 p, (∀ P : (PadicClosure2 p)[X], chosenDirectionalValuation a true (Real.log ‖c‖) 0 (Polynomial.aeval s P) =
        P.support.sup fun n => chosenDirectionalValuation a true (Real.log ‖c‖) 0 (algebraMap (PadicClosure2 p)
            (PadicRatFunc2 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (PadicClosure2 p)[X], chosenDirectionalValuation a true (Real.log ‖c‖) 0
        (g - Polynomial.aeval s P / Polynomial.aeval s Q) < chosenDirectionalValuation a true (Real.log ‖c‖) 0 g) ∧
    (∀ g ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)},
      ratFuncDerivation2 p g ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)} ∧
      (∀ b, ratFuncApproximateDerivation l b g ∈ Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)}) ∧
      ∀ b, 0 ≤ secondaryOrder (chosenDirectionalValuation b true (Real.log ‖c‖) (-1) g)) := by
  set s := Real.log ‖c‖ with hs
  obtain ⟨ρ, hρ, hRhoAux5⟩ : ∃ ρ : PadicClosure2 p, ρ ≠ 0 ∧ Real.log ‖ρ‖ = s := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hs, hc]⟩
    · exact ⟨c, hc, rfl⟩
  refine ⟨fun d => disc_directions_finite Z a s d, gauss_valuation_center_independent a s, fun g => gauss_order_zero a s g,
    fun b k g hb => dim_eq_of_polynomial_eq _ _ (fun P => ?_) g, fun b k x => gauss_dim_linear b s k x,
    fun g => gauss_scaled_coordinate_order a ρ s hρ hRhoAux5 g, exists_scaled_coordinate a ρ s hρ hRhoAux5,
    generator_pencil_on_adjoin l s⟩
  rw [gauss_valuation_polynomial_eq, gauss_valuation_polynomial_eq]; exact gauss_dim_change_center a b s k hb P

theorem mk_mul2 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_inv2 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem mk_zero_eq_one : mk 0 0 = 1 := rfl

theorem mk_nonzero (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_le_iff2 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem mk_lt_iff {x y : ℝ} {k j : ℤ} : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem order_mk (x : ℝ) (k : ℤ) : secondaryOrder (mk x k) = -k := by
  unfold secondaryOrder; rw [dif_neg (mk_nonzero x k)]; rfl

theorem real_coord_mk (x : ℝ) (k : ℤ) : size2 (mk x k) = x := by
  unfold size2; rw [dif_neg (mk_nonzero x k)]; rfl

theorem exists_coords_of_ne_zero {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem order_zero6 : secondaryOrder (0 : Γ) = 0 := by
  unfold secondaryOrder; simp

theorem order_one3 : secondaryOrder (1 : Γ) = 0 := by
  rw [← mk_zero_eq_one, order_mk]; rfl

theorem order_mul15 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ := by
  obtain ⟨x, k, rfl⟩ := exists_coords_of_ne_zero hγ
  obtain ⟨y, j, rfl⟩ := exists_coords_of_ne_zero hδ
  rw [mk_mul2, order_mk, order_mk, order_mk]; ring

theorem dim_mul14 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : size2 (γ * δ) = size2 γ + size2 δ := by
  obtain ⟨x, k, rfl⟩ := exists_coords_of_ne_zero hγ
  obtain ⟨y, j, rfl⟩ := exists_coords_of_ne_zero hδ
  rw [mk_mul2, real_coord_mk, real_coord_mk, real_coord_mk]

theorem order_inv4 (γ : Γ) : secondaryOrder γ⁻¹ = -secondaryOrder γ := by
  by_cases h : γ = 0
  · subst h; rw [inv_zero, order_zero6]; rfl
  obtain ⟨x, k, rfl⟩ := exists_coords_of_ne_zero h
  rw [mk_inv2, order_mk, order_mk]

theorem eq_mk_dim_neg_order {γ : Γ} (h : γ ≠ 0) : γ = mk (size2 γ) (-secondaryOrder γ) := by
  obtain ⟨x, k, rfl⟩ := exists_coords_of_ne_zero h
  rw [real_coord_mk, order_mk, neg_neg]

theorem weighted_gauss_constant_ne_zero {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) {x : PadicClosure2 p}
    (hx : x ≠ 0) : shiftedWeightedPolynomialValuation b true s k (C x) = mk (Real.log ‖x‖) 0 := by
  have h1 : ex b (C x) = C x := by simp [ex]
  unfold shiftedWeightedPolynomialValuation; rw [h1, support_C hx, Finset.sup_singleton]; simp

theorem weighted_gauss_centered_linear {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) :
    shiftedWeightedPolynomialValuation b true s k (X - C b) = mk s k := by
  have h1 : ex b (X - C b) = X := by simp [ex]
  unfold shiftedWeightedPolynomialValuation; rw [h1, support_X, Finset.sup_singleton]; simp

def linearFactor3 {p : ℕ} [Fact p.Prime] (α : PadicClosure2 p) : PadicRatFunc2 p :=
  algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (X - C α)

theorem gauss_map_polynomial {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) (P : (PadicClosure2 p)[X]) :
    chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) =
        shiftedWeightedPolynomialValuation b true s k P :=
  Classical.choose_spec (exists_ratfunc_gauss_valuation p b true s k) P

theorem ratfunc_constant_eq_map {p : ℕ} [Fact p.Prime] (x : PadicClosure2 p) :
    algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (PadicClosure2 p) (PadicClosure2 p)[X] (PadicRatFunc2 p), Polynomial.algebraMap_eq]

theorem gauss_constant_ne_zero {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) {x : PadicClosure2 p}
    (hx : x ≠ 0) : chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [ratfunc_constant_eq_map, gauss_map_polynomial, weighted_gauss_constant_ne_zero b s k hx]

theorem gauss_centered_linear {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) :
    chosenDirectionalValuation b true s k (linearFactor3 b) = mk s k := by
  unfold linearFactor3; rw [gauss_map_polynomial, weighted_gauss_centered_linear]

theorem gauss_constant_order {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (k : ℤ) (x : PadicClosure2 p) :
    secondaryOrder (chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, order_zero6]
  rw [gauss_constant_ne_zero b s k hx, order_mk, neg_zero]

theorem linear_factor_ne_zero {p : ℕ} [Fact p.Prime] (α : PadicClosure2 p) : linearFactor3 α ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)

theorem linear_factor_change_center {p : ℕ} [Fact p.Prime] (b α : PadicClosure2 p) :
    linearFactor3 α = linearFactor3 b + algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α) := by
  unfold linearFactor3; rw [ratfunc_constant_eq_map, ← map_add]; congr 1; rw [C_sub]; ring

theorem gauss_linear_factor_of_weight_ne_zero {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (α : PadicClosure2 p) : secondaryOrder (chosenDirectionalValuation b true s k (linearFactor3 α)) =
      if chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s k then -k else 0 := by
  rw [linear_factor_change_center b α]
  split_ifs with h
  · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [gauss_centered_linear]), gauss_centered_linear,
      order_mk]
  · have hNonzero : chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) ≠ mk s k := by
      intro he
      have := gauss_constant_order b s k (b - α)
      rw [he, order_mk] at this; exact hk (neg_eq_zero.mp this)
    have hlt : mk s k < chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) :=
      lt_of_le_of_ne (not_lt.mp h) (Ne.symm hNonzero)
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [gauss_centered_linear]), gauss_constant_order]

theorem map_polynomial_factorization {p : ℕ} [Fact p.Prime] (P : (PadicClosure2 p)[X]) :
    algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P =
      algebraMap (PadicClosure2 p) (PadicRatFunc2 p) P.leadingCoeff * (P.roots.map linearFactor3).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := PadicClosure2 p) (p := P))
  conv_lhs => rw [← h]
  rw [map_mul, map_multiset_prod, Multiset.map_map, ratfunc_constant_eq_map]; rfl

theorem valuation_order_mul8 {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ) {x y : PadicRatFunc2 p}
    (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (V (x * y)) = secondaryOrder (V x) + secondaryOrder (V y) := by
  rw [map_mul]; exact order_mul15 ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy)

theorem linear_factor_prod_ne_zero {p : ℕ} [Fact p.Prime] (M : Multiset (PadicClosure2 p)) :
    (M.map linearFactor3).prod ≠ 0 :=
  Multiset.prod_ne_zero (by simp [linear_factor_ne_zero])

theorem valuation_order_linear_factor_prod {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ) (M : Multiset (PadicClosure2 p)) :
    secondaryOrder (V (M.map linearFactor3).prod) = (M.map fun α => secondaryOrder (V (linearFactor3 α))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [order_one3]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      valuation_order_mul8 V (linear_factor_ne_zero a) (linear_factor_prod_ne_zero M), ih]
    simp

theorem valuation_order_eq_sum_roots {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ)
    (hV : ∀ x : PadicClosure2 p, secondaryOrder (V (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)) =
        0) (g : PadicRatFunc2 p) (hg : g ≠ 0) :
    secondaryOrder (V g) = (g.num.roots.map fun α => secondaryOrder (V (linearFactor3 α))).sum -
      (g.denom.roots.map fun α => secondaryOrder (V (linearFactor3 α))).sum := by
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn' : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) g.num.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hn
  have hd' : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) g.denom.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hd
  have hD : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) g.denom.leadingCoeff * (g.denom.roots.map linearFactor3).prod
      ≠ 0 := mul_ne_zero hd' (linear_factor_prod_ne_zero _)
  conv_lhs => rw [← RatFunc.num_div_denom g, map_polynomial_factorization g.num, map_polynomial_factorization g.denom]
  rw [div_eq_mul_inv, valuation_order_mul8 V (mul_ne_zero hn' (linear_factor_prod_ne_zero _))
      (inv_ne_zero hD), map_inv₀, order_inv4,
    valuation_order_mul8 V hn' (linear_factor_prod_ne_zero _),
    valuation_order_mul8 V hd' (linear_factor_prod_ne_zero _),
    hV, hV, valuation_order_linear_factor_prod, valuation_order_linear_factor_prod]
  ring

theorem gauss_linear_factor_positive_weight {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (α : PadicClosure2 p) :
    chosenDirectionalValuation b true s (-1) (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s (-1) ↔
        ‖α - b‖ < Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => Real.exp_pos s, fun _ => zero_lt_iff.mpr (mk_nonzero _ _)⟩
  rw [gauss_constant_ne_zero b s _ h, mk_lt_iff, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl h1

theorem gauss_linear_factor_negative_weight {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) (α : PadicClosure2 p) :
    chosenDirectionalValuation b true s 1 (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s 1 ↔ ‖α - b‖ ≤ Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => (Real.exp_pos s).le, fun _ => zero_lt_iff.mpr (mk_nonzero _ _)⟩
  rw [gauss_constant_ne_zero b s _ h, mk_lt_iff, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact h1.le
    · exact h1.le
  · intro h1
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by norm_num⟩

theorem norm_sub_le_max2 {p : ℕ} [Fact p.Prime] (x y z : PadicClosure2 p) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem disc_rep_dist_lt {p : ℕ} [Fact p.Prime] (s : ℝ) (x : PadicClosure2 p) :
    ‖chooseInOpenBall s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s) ⟨x, by simp [Real.exp_pos]⟩

theorem disc_rep_eq_of_dist_lt {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : PadicClosure2 p}
    (h : ‖x - y‖ < Real.exp s) : chooseInOpenBall s x = chooseInOpenBall s y := by
  unfold chooseInOpenBall; congr 1; funext z; apply propext; constructor
  · intro hz; exact lt_of_le_of_lt (norm_sub_le_max2 z x y) (max_lt hz h)
  · intro hz; exact lt_of_le_of_lt (norm_sub_le_max2 z y x) (max_lt hz (by rwa [norm_sub_rev]))

theorem disc_rep_idempotent {p : ℕ} [Fact p.Prime] (s : ℝ) (α : PadicClosure2 p) : chooseInOpenBall s
    (chooseInOpenBall s α) = chooseInOpenBall s α :=
  disc_rep_eq_of_dist_lt s (disc_rep_dist_lt s α)

theorem disc_rep_fixed_of_eq {p : ℕ} [Fact p.Prime] (s : ℝ) {x : PadicClosure2 p} (hx : chooseInOpenBall s x = x)
    (α : PadicClosure2 p) : ‖α - x‖ < Real.exp s ↔ chooseInOpenBall s α = x := by
  constructor
  · intro h; rw [disc_rep_eq_of_dist_lt s h, hx]
  · intro h; rw [← h, norm_sub_rev]; exact disc_rep_dist_lt s α

theorem mem_disc_representatives {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (s : ℝ) (x : PadicClosure2 p) :
    ‖discRepresentatives Z s x - x‖ < Real.exp s := by
  unfold discRepresentatives; split_ifs with h
  · obtain ⟨y, hy, h2⟩ := h
    exact (Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) ⟨y, hy, h2⟩).2
  · simp [Real.exp_pos]

theorem disc_rep_mem_of_dist_le {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (α : PadicClosure2 p) :
    secondaryOrder (chosenDirectionalValuation a true s 1 (linearFactor3 α)) = if ‖α - a‖ ≤ Real.exp s then -1 else 0 := by
  rw [gauss_linear_factor_of_weight_ne_zero a s one_ne_zero α]; simp only [gauss_linear_factor_negative_weight]

theorem disc_representative_fixed {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (s : ℝ) {x : PadicClosure2 p}
    (hx : chooseInOpenBall s x = x) (α : PadicClosure2 p) :
    secondaryOrder (chosenDirectionalValuation (discRepresentatives Z s x) true s (-1) (linearFactor3 α)) =
        if chooseInOpenBall s α = x then 1 else 0 := by
  rw [gauss_linear_factor_of_weight_ne_zero _ s (by norm_num) α]; simp only [gauss_linear_factor_positive_weight]
  have : ‖α - discRepresentatives Z s x‖ < Real.exp s ↔ chooseInOpenBall s α = x := by
    rw [← disc_rep_fixed_of_eq s hx α]; constructor
    · intro h
      exact lt_of_le_of_lt (norm_sub_le_max2 α (discRepresentatives Z s x) x) (max_lt h (mem_disc_representatives Z s x))
    · intro h
      exact lt_of_le_of_lt (norm_sub_le_max2 α x (discRepresentatives Z s x))
        (max_lt h (by rw [norm_sub_rev]; exact mem_disc_representatives Z s x))
  simp only [this, neg_neg]

def rootDirection {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (α : PadicClosure2 p) : DiscDirection a s :=
  if h : ‖chooseInOpenBall s α - a‖ ≤ Real.exp s ∧ chooseInOpenBall s (chooseInOpenBall s α) =
      chooseInOpenBall s α then some ⟨chooseInOpenBall s α, h⟩
  else none

theorem root_direction_mem {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a : PadicClosure2 p) (s : ℝ)
    (S : Finset (DiscDirection a s)) (α : PadicClosure2 p) (h0 : none ∈ S) (h1 : rootDirection a s α ∈ S) :
    ∑ d ∈ S, secondaryOrder (chosenDirectionalValuation (discDirections Z a s d) true s (directionSign d) (linearFactor3 α)) = 0 := by
  by_cases hα : ‖α - a‖ ≤ Real.exp s
  · have hWitness : ‖chooseInOpenBall s α - a‖ ≤ Real.exp s ∧ chooseInOpenBall s (chooseInOpenBall s α) = chooseInOpenBall s α :=
      ⟨le_trans (norm_sub_le_max2 _ α a) (max_le (disc_rep_dist_lt s α).le hα),
        disc_rep_idempotent s α⟩
    have hd : rootDirection a s α = some ⟨chooseInOpenBall s α, hWitness⟩ := by
      unfold rootDirection; rw [dif_pos hWitness]
    rw [hd] at h1
    have hPoint4 : ∀ d ∈ S, secondaryOrder (chosenDirectionalValuation (discDirections Z a s d) true s (directionSign d)
        (linearFactor3 α)) =
        (if d = none then -1 else 0) + (if d = some ⟨chooseInOpenBall s α, hWitness⟩ then 1 else 0) := by
      intro d _
      rcases d with _ | x
      · show secondaryOrder (chosenDirectionalValuation a true s 1 (linearFactor3 α)) = _
        rw [disc_rep_mem_of_dist_le, if_pos hα]; simp
      · show secondaryOrder (chosenDirectionalValuation (discRepresentatives Z s x.1) true s (-1) (linearFactor3 α)) = _
        rw [disc_representative_fixed Z s x.2.2 α, if_neg (Option.some_ne_none x), zero_add]
        by_cases hx : chooseInOpenBall s α = x.1
        · obtain rfl : x = ⟨chooseInOpenBall s α, hWitness⟩ := Subtype.ext hx.symm
          simp
        · rw [if_neg hx, if_neg (fun h => hx (congrArg Subtype.val (Option.some.inj h)).symm)]
    rw [Finset.sum_congr rfl hPoint4, Finset.sum_add_distrib, Finset.sum_ite_eq' S none,
      Finset.sum_ite_eq' S, if_pos h0, if_pos h1]
    norm_num
  · apply Finset.sum_eq_zero; intro d _
    rcases d with _ | x
    · show secondaryOrder (chosenDirectionalValuation a true s 1 (linearFactor3 α)) = 0
      rw [disc_rep_mem_of_dist_le, if_neg hα]
    · show secondaryOrder (chosenDirectionalValuation (discRepresentatives Z s x.1) true s (-1) (linearFactor3 α)) = 0
      rw [disc_representative_fixed Z s x.2.2 α, if_neg]; intro h; apply hα
      exact le_trans (norm_sub_le_max2 α x.1 a)
        (max_le ((disc_rep_fixed_of_eq s x.2.2 α).mpr h).le x.2.1)

theorem linear_factor_direction_order {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a : PadicClosure2 p) (s : ℝ)
    (x : {x : PadicClosure2 p // ‖x - a‖ ≤ Real.exp s ∧ chooseInOpenBall s x = x}) (α : PadicClosure2 p)
    (h : rootDirection a s α ≠ some x) :
    secondaryOrder (chosenDirectionalValuation (discRepresentatives Z s x.1) true s (-1) (linearFactor3 α)) = 0 := by
  rw [disc_representative_fixed Z s x.2.2 α, if_neg]; intro he; apply h
  unfold rootDirection
  rw [dif_pos (by rw [he]; exact x.2)]; congr 1; exact Subtype.ext he

theorem finset_sum_multiset_sum_comm {ι β : Type*} (S : Finset ι) (M : Multiset β) (f : ι → β → ℤ) :
    ∑ d ∈ S, (M.map (f d)).sum = (M.map fun α => ∑ d ∈ S, f d α).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Finset.sum_add_distrib, ih]

def ratfuncDirections {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (s : ℝ) (g : PadicRatFunc2 p) : Finset (DiscDirection a s) :=
  insert none ((g.num.roots + g.denom.roots).toFinset.image (rootDirection a s))

theorem sum_direction_orders_polynomial {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a : PadicClosure2 p) (s : ℝ)
    (g : PadicRatFunc2 p) (d : DiscDirection a s) (hd : d ∉ ratfuncDirections a s g) :
    secondaryOrder (chosenDirectionalValuation (discDirections Z a s d) true s (directionSign d) g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero, order_zero6]
  rcases d with _ | x
  · exact absurd (Finset.mem_insert_self _ _) hd
  rw [valuation_order_eq_sum_roots _ (gauss_constant_order _ _ _) g hg]
  have hz : ∀ α ∈ g.num.roots + g.denom.roots,
      secondaryOrder (chosenDirectionalValuation (discDirections Z a s (some x)) true s (directionSign (some x))
          (linearFactor3 α)) = 0 := by
    intro α hα; apply linear_factor_direction_order; intro he; apply hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, he⟩)
  rw [Multiset.sum_eq_zero, Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inr hα))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inl hα))

theorem sum_direction_orders_ratfunc {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a : PadicClosure2 p)
    (s : ℝ) (g : PadicRatFunc2 p) :
    {d : DiscDirection a s | secondaryOrder (chosenDirectionalValuation (discDirections Z a s d) true s
        (directionSign d) g) ≠ 0}.Finite :=
  (ratfuncDirections a s g).finite_toSet.subset fun d hd => by
    by_contra h; exact hd (sum_direction_orders_polynomial Z a s g d h)

theorem direction_order_vanishes_off_support {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a :
    PadicClosure2 p) (s : ℝ) (g : PadicRatFunc2 p) :
    ∑ᶠ d : DiscDirection a s, secondaryOrder (chosenDirectionalValuation (discDirections Z a s d) true s (directionSign d) g) = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := ratfuncDirections a s g) fun d hd => by
    by_contra h; exact (Function.mem_support.mp hd) (sum_direction_orders_polynomial Z a s g d h)]
  by_cases hg : g = 0
  · apply Finset.sum_eq_zero; intro d _; rw [hg, map_zero, order_zero6]
  rw [Finset.sum_congr rfl fun d _ => valuation_order_eq_sum_roots _ (gauss_constant_order _ _ _) g hg,
    Finset.sum_sub_distrib, finset_sum_multiset_sum_comm, finset_sum_multiset_sum_comm, Multiset.sum_eq_zero,
    Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact root_direction_mem Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact root_direction_mem Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩))

theorem valuation_dim_mul2 {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ) {x y : PadicRatFunc2 p}
    (hy : y ≠ 0) (h : V x < V y) : V (x / y) < 1 := by
  rw [Valuation.map_div]; exact (div_lt_one₀ (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hy))).mpr h

theorem valuation_order_inv6 {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ) {x : PadicRatFunc2 p}
    (h : V (x - 1) < 1) : V x = 1 := by
  have := Valuation.map_one_add_of_lt V h; rwa [add_sub_cancel] at this

theorem valuation_order_div12 {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ) {x y : PadicRatFunc2 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]; apply Valuation.map_add_lt V
  · rw [map_mul, valuation_order_inv6 V hx, one_mul]; exact hy
  · exact hx

theorem valuation_dim_div2 {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ) {x y : PadicRatFunc2 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_sub, Valuation.map_neg, map_one] at hy; exact lt_irrefl _ hy
  have : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [this, Valuation.map_div, valuation_order_inv6 V hy, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub V _ _) (max_lt hx hy)

theorem valuation_constant_order_zero {p : ℕ} [Fact p.Prime] (V : Valuation (PadicRatFunc2 p) Γ) (u : PadicClosure2 p → PadicRatFunc2 p)
    (hu : ∀ α, V (u α - 1) < 1) (M : Multiset (PadicClosure2 p)) : V ((M.map u).prod - 1) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact valuation_order_div12 V (hu a) ih

theorem valuation_order_pow9 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  induction n with
  | zero => simp [order_one3]
  | succ n ih => rw [pow_succ, order_mul15 (pow_ne_zero _ h) h, ih]; push_cast; ring

theorem ratfunc_linear_factor_product {p : ℕ} [Fact p.Prime] (y : PadicRatFunc2 p) (c : PadicClosure2 p →
    PadicClosure2 p) (e : PadicClosure2 p → ℕ)
    (u : PadicClosure2 p → PadicRatFunc2 p) (h : ∀ α, linearFactor3 α = algebraMap (PadicClosure2 p)
        (PadicRatFunc2 p) (c α) * y ^ e α * u α)
    (M : Multiset (PadicClosure2 p)) : (M.map linearFactor3).prod =
      algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (M.map c).prod * y ^ (M.map e).sum * (M.map u).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    rw [h a]; ring

theorem gauss_order_polynomial_of_ne_zero {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) (α : PadicClosure2 p)
    (h : ¬ chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s k) :
    mk s k < chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) ∧ b - α ≠ 0 := by
  have hNonzero : chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) ≠ mk s k := by
    intro he; have := gauss_constant_order b s k (b - α); rw [he, order_mk] at this
    exact hk (neg_eq_zero.mp this)
  refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm hNonzero), fun h0 => h ?_⟩
  rw [h0, map_zero, map_zero]; exact zero_lt_iff.mpr (mk_nonzero _ _)

theorem gauss_order_ratfunc_of_ne_zero {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (c : PadicClosure2 p → PadicClosure2 p) (e : PadicClosure2 p → ℕ) (u : PadicClosure2 p → PadicRatFunc2 p), (∀ α, c α ≠ 0) ∧
      (∀ α, linearFactor3 α = algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (c α) * linearFactor3 b ^ e α * u α) ∧
      ∀ α, chosenDirectionalValuation b true s k (u α - 1) < 1 := by
  have hLUpper : linearFactor3 b ≠ 0 := linear_factor_ne_zero b
  refine ⟨fun α => if chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p)
      (b - α)) < mk s k then 1 else b - α,
    fun α => if chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s k then 1 else 0,
    fun α => if chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s k then
      linearFactor3 α / linearFactor3 b else linearFactor3 α / algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α),
    ?_, ?_, ?_⟩
  · intro α; by_cases h : chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s k
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact (gauss_order_polynomial_of_ne_zero b s hk α h).2
  · intro α; by_cases h : chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s k
    · simp only [h, if_true]; rw [map_one, one_mul, pow_one, mul_div_cancel₀ _ hLUpper]
    · simp only [h, if_false]
      have hC : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (gauss_order_polynomial_of_ne_zero b s hk α h).2
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hC]
  · intro α; by_cases h : chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α)) < mk s k
    · simp only [h, if_true]
      have : linearFactor3 α / linearFactor3 b - 1 =
          algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α) / linearFactor3 b := by
        rw [linear_factor_change_center b α, add_div, div_self hLUpper]; ring
      rw [this]; exact valuation_dim_mul2 _ hLUpper (by rwa [gauss_centered_linear])
    · simp only [h, if_false]
      have hC : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (gauss_order_polynomial_of_ne_zero b s hk α h).2
      have : linearFactor3 α / algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α) - 1 =
          linearFactor3 b / algebraMap (PadicClosure2 p) (PadicRatFunc2 p) (b - α) := by
        rw [linear_factor_change_center b α, add_div, div_self hC]; ring
      rw [this]
      exact valuation_dim_mul2 _ hC (by rw [gauss_centered_linear]; exact (gauss_order_polynomial_of_ne_zero b s hk α h).1)

theorem gauss_order_as_root_sum {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (g : PadicRatFunc2 p) (hg1 : chosenDirectionalValuation b true s k g ≤ 1) :
    ∃ x : PadicClosure2 p, chosenDirectionalValuation b true s k (g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) < 1 := by
  by_cases hlt : chosenDirectionalValuation b true s k g < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hV1 : chosenDirectionalValuation b true s k g = 1 := le_antisymm hg1 (not_lt.mp hlt)
  have hg : g ≠ 0 := by rintro rfl; rw [map_zero] at hV1; exact zero_ne_one hV1
  obtain ⟨c, e, u, hc, hDecomp, hu⟩ := gauss_order_ratfunc_of_ne_zero b s hk
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hLUpper : linearFactor3 b ≠ 0 := linear_factor_ne_zero b
  set V := chosenDirectionalValuation b true s k with hV
  set ExtendedLabel := linearFactor3 b with hBDef5
  set UniformResiduesBelowDepth := (g.num.roots.map u).prod with hLengthAux2
  set denomRootProd := (g.denom.roots.map u).prod with hUAux3
  set nN := (g.num.roots.map e).sum with hnN
  set hErr := (g.denom.roots.map e).sum with hNormComparison
  set stepBound := (g.num.roots.map c).prod with hPrimePowLe
  set isChartPlace := (g.denom.roots.map c).prod with hNatDegEq
  have hNumRootsClose : V (UniformResiduesBelowDepth - 1) < 1 := valuation_constant_order_zero V u hu g.num.roots
  have hDenomRootsClose : V (denomRootProd - 1) < 1 := valuation_constant_order_zero V u hu g.denom.roots
  have hDenomProdNe : denomRootProd ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hDenomRootsClose; exact lt_irrefl _ hDenomRootsClose
  have hW : V (UniformResiduesBelowDepth / denomRootProd - 1) < 1 := valuation_dim_div2 V hNumRootsClose hDenomRootsClose
  have hWNeZero : UniformResiduesBelowDepth / denomRootProd ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hW; exact lt_irrefl _ hW
  have hPowPos4 : stepBound ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hProdNeZero2 : isChartPlace ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hln : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hLogD : g.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have hA : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num = algebraMap (PadicClosure2 p) (PadicRatFunc2 p) g.num.leadingCoeff *
      (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) stepBound * ExtendedLabel ^ nN * UniformResiduesBelowDepth) := by
    rw [map_polynomial_factorization, ratfunc_linear_factor_product ExtendedLabel c e u hDecomp]
  have hB : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom = algebraMap (PadicClosure2 p)
      (PadicRatFunc2 p) g.denom.leadingCoeff *
      (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) isChartPlace * ExtendedLabel ^ hErr * denomRootProd) := by
    rw [map_polynomial_factorization, ratfunc_linear_factor_product ExtendedLabel c e u hDecomp]
  set c0 := g.num.leadingCoeff * stepBound / (g.denom.leadingCoeff * isChartPlace) with hc0
  have hCZeroAux : c0 ≠ 0 := div_ne_zero (mul_ne_zero hln hPowPos4) (mul_ne_zero hLogD hProdNeZero2)
  have hCNonneg : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) c0 ≠ 0 := (_root_.map_ne_zero _).mpr hCZeroAux
  have hAux : g * ExtendedLabel ^ hErr = algebraMap (PadicClosure2 p) (PadicRatFunc2 p) c0 * ExtendedLabel ^ nN *
      (UniformResiduesBelowDepth / denomRootProd) := by
    have hg' := RatFunc.num_div_denom g
    rw [hA, hB] at hg'
    rw [← hg', hc0, map_div₀, map_mul, map_mul]
    have h1 : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) g.denom.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr hLogD
    have h2 : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) isChartPlace ≠ 0 := (_root_.map_ne_zero _).mpr hProdNeZero2
    field_simp
  have reduction_main2 : secondaryOrder (V (g * ExtendedLabel ^ hErr)) =
      secondaryOrder (V (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) c0 * ExtendedLabel ^ nN *
          (UniformResiduesBelowDepth / denomRootProd))) := by rw [hAux]
  rw [valuation_order_mul8 V hg (pow_ne_zero _ hLUpper),
    valuation_order_mul8 V (mul_ne_zero hCNonneg (pow_ne_zero _ hLUpper)) hWNeZero,
    valuation_order_mul8 V hCNonneg (pow_ne_zero _ hLUpper), map_pow, map_pow,
    valuation_order_pow9 ((V.ne_zero_iff).mpr hLUpper), valuation_order_pow9 ((V.ne_zero_iff).mpr hLUpper),
    gauss_constant_order, hV1, valuation_order_inv6 V hW, order_one3, hBDef5, gauss_centered_linear,
    order_mk] at reduction_main2
  have hnn : hErr = nN := by
    have : (hErr : ℤ) * -k = (nN : ℤ) * -k := by linarith
    exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hk) this
  rw [hnn] at hAux
  have hg2 : g = algebraMap (PadicClosure2 p) (PadicRatFunc2 p) c0 * (UniformResiduesBelowDepth / denomRootProd) := by
    apply mul_right_cancel₀ (pow_ne_zero nN hLUpper)
    rw [hAux]; ring
  refine ⟨c0, ?_⟩
  have hVc : V (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) c0) = 1 := by
    have := hV1; rw [hg2, map_mul, valuation_order_inv6 V hW, mul_one] at this; exact this
  rw [hg2, ← mul_sub_one, map_mul, hVc, one_mul]; exact hW

theorem gauss_dim_compare_centers {p : ℕ} [Fact p.Prime] (b b' : PadicClosure2 p) (s : ℝ) (k k' : ℤ) (x : PadicClosure2 p) :
    chosenDirectionalValuation b true s k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) =
        chosenDirectionalValuation b' true s k' (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [gauss_constant_ne_zero b s k hx, gauss_constant_ne_zero b' s k' hx]

theorem disc_direction_order_balance (p : ℕ) [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (a c : PadicClosure2 p) :
    (∀ (d : DiscDirection a (Real.log ‖c‖)) (g : PadicRatFunc2 p),
      chosenDirectionalValuation (discDirections Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directionSign d) g ≤ 1 →
      ∃ x : PadicClosure2 p, chosenDirectionalValuation (discDirections Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directionSign d)
        (g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) < 1) ∧
    (∀ g : PadicRatFunc2 p, {d : DiscDirection a (Real.log ‖c‖) |
      secondaryOrder (chosenDirectionalValuation (discDirections Z a (Real.log ‖c‖) d) true (Real.log ‖c‖)
          (directionSign d) g) ≠ 0}.Finite) ∧
    (∀ g : PadicRatFunc2 p, ∑ᶠ d : DiscDirection a (Real.log ‖c‖),
      secondaryOrder (chosenDirectionalValuation (discDirections Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directionSign d) g) = 0) ∧
    (∀ g : PadicRatFunc2 p, (∀ d : DiscDirection a (Real.log ‖c‖),
      chosenDirectionalValuation (discDirections Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directionSign d) g ≤ 1) →
      ∃ x : PadicClosure2 p, chosenDirectionalValuation a true (Real.log ‖c‖) 0 (g - algebraMap (PadicClosure2 p)
          (PadicRatFunc2 p) x) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d g hg
    rcases d with _ | x
    · exact gauss_order_as_root_sum (k := 1) a _ one_ne_zero g hg
    · exact gauss_order_as_root_sum (k := -1) (discRepresentatives Z _ x.1) _ (by norm_num) g hg
  · intro g; exact sum_direction_orders_ratfunc Z a _ g
  · intro g; exact direction_order_vanishes_off_support Z a _ g
  · intro g hreg
    set s := Real.log ‖c‖ with hs
    have hE := exists_disc_valuation_data p (fun y => y) Z a c
    obtain ⟨x, hx⟩ := gauss_order_as_root_sum (k := 1) a s one_ne_zero g (hreg none)
    refine ⟨x, ?_⟩
    set h := g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x with hh
    by_cases h0 : h = 0
    · rw [h0, map_zero]; exact zero_lt_one
    have hAtomCount2 : ∀ d : DiscDirection a s,
        size2 (chosenDirectionalValuation (discDirections Z a s d) true s (directionSign d) h) =
            size2 (chosenDirectionalValuation a true s 0 h) :=
      fun d => hE.2.2.2.1 _ _ h (hE.1 d)
    have hNonzero : ∀ (b : PadicClosure2 p) (k : ℤ), chosenDirectionalValuation b true s k h ≠ 0 :=
      fun b k => (Valuation.ne_zero_iff _).mpr h0
    by_cases hL : size2 (chosenDirectionalValuation a true s 0 h) < 0
    · rw [eq_mk_dim_neg_order (hNonzero a 0), ← mk_zero_eq_one, mk_lt_iff]; exact Or.inl hL
    exfalso
    have hDimEq15 : size2 (chosenDirectionalValuation a true s 1 h) = size2 (chosenDirectionalValuation a true s 0 h) := hAtomCount2 none
    have hInd2 := hx
    rw [eq_mk_dim_neg_order (hNonzero a 1), ← mk_zero_eq_one, mk_lt_iff, hDimEq15] at hInd2
    rcases hInd2 with hInd2 | ⟨hLBound, reduction_main2⟩
    · exact hL hInd2
    have hxv : chosenDirectionalValuation a true s 1 (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) ≤ 1 := by
      have : algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x = g - h := by rw [hh]; ring
      rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hreg none) hx.le)
    have hdn : ∀ y, 0 ≤ secondaryOrder (chosenDirectionalValuation (discDirections Z a s (some y)) true s
        (directionSign (some y)) h) := by
      intro y
      have h1 : chosenDirectionalValuation (discDirections Z a s (some y)) true s (directionSign (some y)) h ≤ 1 := by
        rw [hh]; refine le_trans (Valuation.map_sub _ _ _) (max_le (hreg (some y)) ?_)
        rw [gauss_dim_compare_centers _ a s _ 1]; exact hxv
      rw [eq_mk_dim_neg_order (hNonzero _ _), ← mk_zero_eq_one, mk_le_iff2, hAtomCount2 (some y),
        hLBound] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd h1 (lt_irrefl 0)
      · linarith
    have hsum := direction_order_vanishes_off_support Z a s h
    rw [finsum_eq_sum_of_support_subset _ (s := ratfuncDirections a s h) fun d hd => by
      by_contra hn; exact (Function.mem_support.mp hd) (sum_direction_orders_polynomial Z a s h d hn)] at hsum
    rw [← Finset.add_sum_erase _ _ (by unfold ratfuncDirections; exact Finset.mem_insert_self none _)]
      at hsum
    have hpos : 0 ≤ ∑ d ∈ (ratfuncDirections a s h).erase none,
        secondaryOrder (chosenDirectionalValuation (discDirections Z a s d) true s (directionSign d) h) := by
      apply Finset.sum_nonneg; intro d hd
      rcases d with _ | y
      · exact absurd rfl (Finset.ne_of_mem_erase hd)
      · exact hdn y
    have : 0 < secondaryOrder (chosenDirectionalValuation (discDirections Z a s none) true s (directionSign (none :
        DiscDirection a s)) h) := by
      show 0 < secondaryOrder (chosenDirectionalValuation a true s 1 h); linarith
    linarith

def star (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl : IsApproximateLogarithm p l) (Z :
    Finset (PadicClosure2 p)) (a c : PadicClosure2 p) :
    DirectionalValuationSystem p (PadicClosure2 p) (PadicRatFunc2 p) (ratFuncDerivation2 p) where
  projectedUnitValuation := chosenDirectionalValuation a true (Real.log ‖c‖) 0
  δ0 := ratFuncApproximateDerivation l a
  Dir := DiscDirection a (Real.log ‖c‖)
  w d := chosenDirectionalValuation (discDirections Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directionSign d)
  δ d := ratFuncApproximateDerivation l (discDirections Z a (Real.log ‖c‖) d)
  small := (exists_disc_valuation_data p l Z a c).2.1
  real2 := (exists_disc_valuation_data p l Z a c).2.2.1
  size d g := (exists_disc_valuation_data p l Z a c).2.2.2.1 _ _ g ((exists_disc_valuation_data p l Z a c).1 d)
  const _ x := (exists_disc_valuation_data p l Z a c).2.2.2.2.1 _ _ x
  scale := (exists_disc_valuation_data p l Z a c).2.2.2.2.2.1
  value := (disc_direction_order_balance p Z a c).1
  fin := (disc_direction_order_balance p Z a c).2.1
  sum := (disc_direction_order_balance p Z a c).2.2.1
  regular := (disc_direction_order_balance p Z a c).2.2.2
  alpha_grade_zero_projection := exists_bounded_generator_pencil p l hl a _ 0
  ap _ := exists_bounded_generator_pencil p l hl _ _ _
  compat d := ⟨_, generator_pencil_change_center_bound p l hl a _ _ ((exists_disc_valuation_data p l Z a c).1 d)⟩

def coefficientTieLogRadii {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (g : PadicRatFunc2 p) : Set ℝ :=
  {σ | ∃ P ∈ ({g.num, g.denom} : Set (PadicClosure2 p)[X]), ∃ Q ∈ ({g.num, g.denom} : Set (PadicClosure2 p)[X]),
    ∃ i j : ℕ, i ≠ j ∧ (ex b P).coeff i ≠ 0 ∧ (ex b Q).coeff j ≠ 0 ∧
      Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ}

def IsAdmissibleBase {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (base : Set (PadicRatFunc2 p)) : Prop :=
  ∀ g ∈ base, g ≠ 0 → ∀ x : PadicClosure2 p, g.num.eval x = 0 ∨ g.denom.eval x = 0 → x ∈ Z

theorem value_mul_mk (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem value_inv_mk (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem mk_div_mk (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  rw [div_eq_mul_inv, value_inv_mk, value_mul_mk, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem value_mk_ne_zero (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem value_one_eq_mk : (1 : Γ) = mk 0 0 := rfl

theorem value_mk_le_iff (x y : ℝ) (k j : ℤ) : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem value_mk_lt_iff (x y : ℝ) (k j : ℤ) : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem value_dim_mk (x : ℝ) (k : ℤ) : size2 (mk x k) = x := by
  unfold size2
  split_ifs with h
  · exact absurd h (value_mk_ne_zero x k)
  · rfl

theorem value_order_mk (x : ℝ) (k : ℤ) : secondaryOrder (mk x k) = -k := by
  unfold secondaryOrder
  split_ifs with h
  · exact absurd h (value_mk_ne_zero x k)
  · rfl

theorem valuation_map_eq_weighted_gauss {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (PadicClosure2 p)[X]) : chosenDirectionalValuation c t s k (algebraMap (PadicClosure2 p)[X]
        (PadicRatFunc2 p) P) = shiftedWeightedPolynomialValuation c t s k P :=
  Classical.choose_spec (exists_ratfunc_gauss_valuation p c t s k) P

theorem ratfunc_valuation_num_denom {p : ℕ} [Fact p.Prime] (v : Valuation (PadicRatFunc2 p) Γ) (g : PadicRatFunc2 p) :
    v g = v (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num) / v (algebraMap (PadicClosure2 p)[X]
        (PadicRatFunc2 p) g.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀]

theorem expansion_constant_coeff {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    (ex c P).comp (X - C c) = P := by
  simp [ex, Polynomial.comp_assoc]

theorem expansion_support_of_ne_zero {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) {P : (PadicClosure2 p)[X]} (hP : P ≠ 0) :
    ex c P ≠ 0 := by
  intro h
  apply hP
  rw [← expansion_constant_coeff c P, h, Polynomial.zero_comp]

theorem trivial_gauss_polynomial_bound {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (k : ℤ) (P : (PadicClosure2 p)[X]) :
    shiftedWeightedPolynomialValuation c false 0 k P = (ex c P).support.sup fun n => mk 0 (k * n) := by
  simp [shiftedWeightedPolynomialValuation]

theorem trivial_gauss_eq_dominant_term {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (k : ℤ) {P : (PadicClosure2 p)[X]}
    (hP : P ≠ 0) : ∃ i ∈ (ex c P).support, shiftedWeightedPolynomialValuation c false 0 k P = mk 0 (k * i) ∧
      ∀ n ∈ (ex c P).support, k * (n : ℤ) ≤ k * i := by
  rw [trivial_gauss_polynomial_bound]
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _
    (Polynomial.support_nonempty.2 (expansion_support_of_ne_zero c hP)) (fun n : ℕ => mk 0 (k * n))
  refine ⟨i, hi, h, fun n hn => ?_⟩
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) hn
  rw [h, value_mk_le_iff] at this
  rcases this with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact h1.2

theorem expansion_derivative {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (P : (PadicClosure2 p)[X]) :
    ex c (derivative P) = derivative (ex c P) := by
  simp [ex, Polynomial.derivative_comp]

theorem trivial_gauss_derivative_bound {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (k : ℤ) (P : (PadicClosure2 p)[X]) :
    shiftedWeightedPolynomialValuation c false 0 k (derivative P) ≤ shiftedWeightedPolynomialValuation c false 0 k P * mk 0 (-k) := by
  rw [trivial_gauss_polynomial_bound, trivial_gauss_polynomial_bound, expansion_derivative]
  refine Finset.sup_le fun n hn => ?_
  have h1 : n + 1 ∈ (ex c P).support := by
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro h
    apply hn
    rw [Polynomial.coeff_derivative, h, zero_mul]
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) h1
  calc mk 0 (k * n) = mk 0 (k * ((n + 1 : ℕ) : ℤ)) * mk 0 (-k) := by
        rw [value_mul_mk]
        congr 1
        · ring
        · push_cast
          ring
    _ ≤ _ := mul_le_mul_left this _

theorem expansion_log_twist_coeff {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (c :
    PadicClosure2 p) (P : (PadicClosure2 p)[X])
    (n : ℕ) : (ex c (shiftedCoefficientLogTransform l c P)).coeff n = (ex c P).coeff n * l ((ex c P).coeff n) := by
  have : ex c (shiftedCoefficientLogTransform l c P) = (ex c P).sum fun n x => C (x * l x) * X ^ n := by
    simp [ex, shiftedCoefficientLogTransform, Polynomial.comp_assoc]
  rw [this, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

theorem trivial_gauss_log_twist_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (c : PadicClosure2 p) (k : ℤ)
    (P : (PadicClosure2 p)[X]) : shiftedWeightedPolynomialValuation c false 0 k (shiftedCoefficientLogTransform l c P) ≤
        shiftedWeightedPolynomialValuation c false 0 k P := by
  rw [trivial_gauss_polynomial_bound, trivial_gauss_polynomial_bound]
  refine Finset.sup_mono fun n hn => ?_
  rw [Polynomial.mem_support_iff] at hn ⊢
  intro h
  apply hn
  rw [expansion_log_twist_coeff, h, zero_mul]

theorem map_constant_to_ratfunc {p : ℕ} [Fact p.Prime] (x : PadicClosure2 p) :
    algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (C x) := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem trivial_gauss_eq_mk_of_ne_zero {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (k : ℤ) {g : PadicRatFunc2 p} (hg : g ≠ 0) :
    ∃ j : ℤ, chosenDirectionalValuation c false 0 k g = mk 0 j := by
  rw [ratfunc_valuation_num_denom, valuation_map_eq_weighted_gauss, valuation_map_eq_weighted_gauss]
  obtain ⟨i, -, hi, -⟩ := trivial_gauss_eq_dominant_term c k (RatFunc.num_ne_zero hg)
  obtain ⟨j, -, hj, -⟩ := trivial_gauss_eq_dominant_term c k (RatFunc.denom_ne_zero g)
  exact ⟨_, by rw [hi, hj, mk_div_mk, sub_self]⟩

theorem trivial_gauss_dim_zero {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (k : ℤ) (g : PadicRatFunc2 p) :
    size2 (chosenDirectionalValuation c false 0 k g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp [size2]
  · obtain ⟨j, hj⟩ := trivial_gauss_eq_mk_of_ne_zero c k hg
    rw [hj, value_dim_mk]

theorem trivial_gauss_constant_order {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (k : ℤ) (x : PadicClosure2 p) :
    secondaryOrder (chosenDirectionalValuation c false 0 k (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    simp [secondaryOrder]
  · rw [map_constant_to_ratfunc, valuation_map_eq_weighted_gauss, trivial_gauss_polynomial_bound]
    simp [ex, Polynomial.support_C hx, value_order_mk]

theorem derivation_map_eq_map_derivative {p : ℕ} [Fact p.Prime] (P : (PadicClosure2 p)[X]) :
    ratFuncDerivation2 p (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) = algebraMap (PadicClosure2 p)[X]
        (PadicRatFunc2 p) (derivative P) :=
  (Classical.choose_spec (exists_padic_ratfunc_derivation p)).2 P

theorem trivial_gauss_derivation_bound {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) (k : ℤ) (g : PadicRatFunc2 p) :
    chosenDirectionalValuation c false 0 k (ratFuncDerivation2 p g) ≤ chosenDirectionalValuation c false 0 k g * mk 0 (-k) := by
  have mem_closure_int : ∀ P : (PadicClosure2 p)[X], chosenDirectionalValuation c false 0 k (ratFuncDerivation2 p
      (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P)) ≤
      chosenDirectionalValuation c false 0 k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) * mk 0 (-k) := by
    intro P
    rw [derivation_map_eq_map_derivative, valuation_map_eq_weighted_gauss, valuation_map_eq_weighted_gauss]
    exact trivial_gauss_derivative_bound c k P
  have hMBound : chosenDirectionalValuation c false 0 k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [ratfunc_valuation_num_denom]
  set u := chosenDirectionalValuation c false 0 k
  set N := algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num
  set M := algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : u (M * ratFuncDerivation2 p N - N * ratFuncDerivation2 p M) ≤ u M * u N * mk 0 (-k) := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul_right (mem_closure_int _) _
    · rw [map_mul, mul_comm (u M) (u N), mul_assoc]
      exact mul_le_mul_right (mem_closure_int _) _
  rw [map_mul, map_pow, map_inv₀]
  calc (u M)⁻¹ ^ 2 * u (M * ratFuncDerivation2 p N - N * ratFuncDerivation2 p M) ≤ (u M)⁻¹ ^ 2 * (u M * u N * mk 0 (-k)) :=
        mul_le_mul_right h1 _
    _ = (u M)⁻¹ * u M * ((u M)⁻¹ * u N * mk 0 (-k)) := by rw [pow_two]; ac_rfl
    _ = u N / u M * mk 0 (-k) := by
      rw [inv_mul_cancel₀ hMBound, one_mul, div_eq_mul_inv, mul_comm (u N)]

theorem trivial_gauss_pencil_bound {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (c :
    PadicClosure2 p) (k : ℤ) (g : PadicRatFunc2 p) :
    chosenDirectionalValuation c false 0 k (ratFuncApproximateDerivation l c g) ≤ chosenDirectionalValuation c false 0 k g := by
  have hMBound : chosenDirectionalValuation c false 0 k (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_rhs => rw [ratfunc_valuation_num_denom]
  unfold ratFuncApproximateDerivation
  set u := chosenDirectionalValuation c false 0 k
  have hd : ∀ P : (PadicClosure2 p)[X], u (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (shiftedCoefficientLogTransform l c P)) ≤
      u (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) := by
    intro P
    rw [valuation_map_eq_weighted_gauss, valuation_map_eq_weighted_gauss]
    exact trivial_gauss_log_twist_bound l c k P
  set N := algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.num
  set M := algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom
  have h1 : u (M * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (shiftedCoefficientLogTransform l c g.num) -
      N * algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (shiftedCoefficientLogTransform l c g.denom)) ≤ u M * u N := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_right (hd _) _
    · rw [map_mul, mul_comm (u M) (u N)]
      exact mul_le_mul_right (hd _) _
  rw [map_div₀, map_pow, div_eq_mul_inv]
  calc _ ≤ u M * u N * (u M ^ 2)⁻¹ := mul_le_mul_left h1 _
    _ = (u M)⁻¹ * u M * (u N * (u M)⁻¹) := by rw [pow_two, mul_inv]; ac_rfl
    _ = u N / u M := by rw [inv_mul_cancel₀ hMBound, one_mul, div_eq_mul_inv]

theorem mk_int_le_iff (a b : ℤ) : mk 0 a ≤ mk 0 b ↔ a ≤ b := by
  rw [value_mk_le_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem mk_int_lt_iff (a b : ℤ) : mk 0 a < mk 0 b ↔ a < b := by
  rw [value_mk_lt_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem trivial_gauss_order_of_ne_zero {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) {k : ℤ} (hk : k ≠ 0) {g : PadicRatFunc2 p}
    (hg : chosenDirectionalValuation c false 0 k g ≤ 1) :
    ∃ x : PadicClosure2 p, chosenDirectionalValuation c false 0 k (g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) < 1 := by
  obtain ⟨i, hi, hScale29, hmax⟩ := trivial_gauss_eq_dominant_term c k (RatFunc.denom_ne_zero g)
  have hci : (ex c g.denom).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  refine ⟨(ex c g.num).coeff i / (ex c g.denom).coeff i, ?_⟩
  set x := (ex c g.num).coeff i / (ex c g.denom).coeff i with hxDef
  set R := g.num - C x * g.denom with hRDef
  have hM : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsub : g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x =
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) R / algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom := by
    rw [hRDef, map_sub, map_mul, sub_div, mul_div_assoc, div_self hM, mul_one,
      RatFunc.num_div_denom, map_constant_to_ratfunc]
  have hNM : shiftedWeightedPolynomialValuation c false 0 k g.num ≤ mk 0 (k * i) := by
    rw [ratfunc_valuation_num_denom, valuation_map_eq_weighted_gauss, valuation_map_eq_weighted_gauss, hScale29] at hg
    calc shiftedWeightedPolynomialValuation c false 0 k g.num = shiftedWeightedPolynomialValuation c false 0 k g.num /
        mk 0 (k * i) * mk 0 (k * i) := by
          rw [div_mul_cancel₀ _ (value_mk_ne_zero _ _)]
      _ ≤ 1 * mk 0 (k * i) := mul_le_mul_left hg _
      _ = _ := one_mul _
  have hExR : ex c R = ex c g.num - C x * ex c g.denom := by
    simp [hRDef, ex, Polynomial.sub_comp, Polynomial.mul_comp]
  have hlt : ∀ n ∈ (ex c R).support, k * (n : ℤ) < k * i := by
    intro n hn
    rw [Polynomial.mem_support_iff, hExR, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hn
    have hni : n ≠ i := by
      rintro rfl
      apply hn
      rw [hxDef, div_mul_cancel₀ _ hci, sub_self]
    have hle : k * (n : ℤ) ≤ k * i := by
      by_cases hN : (ex c g.num).coeff n = 0
      · have : (ex c g.denom).coeff n ≠ 0 := by
          intro h
          apply hn
          rw [hN, h, mul_zero, sub_zero]
        exact hmax n (Polynomial.mem_support_iff.2 this)
      · have h1 := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) (Polynomial.mem_support_iff.2 hN)
        rw [← trivial_gauss_polynomial_bound] at h1
        exact (mk_int_le_iff _ _).1 (h1.trans hNM)
    refine lt_of_le_of_ne hle fun h => hni ?_
    have := mul_left_cancel₀ hk h
    exact_mod_cast this
  rw [hsub, map_div₀, valuation_map_eq_weighted_gauss, valuation_map_eq_weighted_gauss, hScale29]
  by_cases hR : R = 0
  · have h0 : shiftedWeightedPolynomialValuation c false 0 k 0 = 0 := by simp [shiftedWeightedPolynomialValuation, ex]
    rw [hR, h0, zero_div]
    exact zero_lt_one
  · obtain ⟨j, hj, hRAux6, -⟩ := trivial_gauss_eq_dominant_term c k hR
    rw [hRAux6, mk_div_mk, sub_self, value_one_eq_mk, mk_int_lt_iff]
    linarith [hlt j hj]

theorem signed_degree_gap {k : ℤ} (hk : k = 1 ∨ k = -1) {i j : ℕ} (hij : k * (j : ℤ) < k * i)
    (logarithmicIntegral dimBound2 s : ℝ) (h : logarithmicIntegral + i * s ≤ dimBound2 + j * s) :
    ∃ σ : ℝ, logarithmicIntegral + i * σ = dimBound2 + j * σ ∧ (k : ℝ) * s ≤ k * σ := by
  have hNonzero : (i : ℝ) - j ≠ 0 := by
    intro h'
    have : (i : ℤ) = j := by exact_mod_cast sub_eq_zero.1 h'
    rw [this] at hij
    exact lt_irrefl _ hij
  set σ := (dimBound2 - logarithmicIntegral) / ((i : ℝ) - j)
  have hσ : ((i : ℝ) - j) * σ = dimBound2 - logarithmicIntegral := mul_div_cancel₀ _ hNonzero
  refine ⟨σ, by linear_combination hσ, ?_⟩
  rcases hk with rfl | rfl
  · have hij' : (j : ℝ) < i := by exact_mod_cast (by linarith : (j : ℤ) < i)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left (by linarith : σ < s) (by linarith : (0 : ℝ) < i - j)
    linarith
  · have hij' : (i : ℝ) < j := by exact_mod_cast (by linarith : (i : ℤ) < j)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_neg_left (by linarith : s < σ) (by linarith : (i : ℝ) - j < 0)
    linarith

theorem unit_weight_derivative_estimate {p : ℕ} [Fact p.Prime] (c : PadicClosure2 p) {k : ℤ} (hk : k = 1 ∨ k = -1) (s : ℝ)
    (g : PadicRatFunc2 p) (hRoot6 : ∀ σ ∈ coefficientTieLogRadii c g, (k : ℝ) * σ < k * s) {P : (PadicClosure2 p)[X]}
    (hP : P ∈ ({g.num, g.denom} : Set (PadicClosure2 p)[X])) (hP0 : P ≠ 0) :
    ∃ i ∈ (ex c P).support, shiftedWeightedPolynomialValuation c false 0 k P = mk 0 (k * i) ∧
      shiftedWeightedPolynomialValuation c true s k P = mk (Real.log ‖(ex c P).coeff i‖ + i * s) (k * i) := by
  obtain ⟨i, hi, hu, hmax⟩ := trivial_gauss_eq_dominant_term c k hP0
  refine ⟨i, hi, hu, ?_⟩
  have hdom : ∀ n ∈ (ex c P).support, n ≠ i →
      Real.log ‖(ex c P).coeff n‖ + n * s < Real.log ‖(ex c P).coeff i‖ + i * s := by
    intro n hn hni
    by_contra hle
    rw [not_lt] at hle
    have hlt : k * (n : ℤ) < k * i :=
      lt_of_le_of_ne (hmax n hn) (fun h => hni (by rcases hk with rfl | rfl <;> omega))
    obtain ⟨σ, hσ, hEqOn⟩ := signed_degree_gap hk hlt _ _ s hle
    have := hRoot6 σ ⟨P, hP, P, hP, i, n, fun h => hni h.symm, Polynomial.mem_support_iff.1 hi,
      Polynomial.mem_support_iff.1 hn, hσ⟩
    linarith
  show ((ex c P).support.sup fun n =>
    mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) = _
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    by_cases hni : n = i
    · rw [hni]
    · rw [value_mk_le_iff]
      exact Or.inl (hdom n hn hni)
  · exact Finset.le_sup (f := fun n : ℕ =>
      mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) hi

theorem unit_weight_log_twist_estimate {p : ℕ} [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (c : PadicClosure2 p) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (s : ℝ) (T : Set (PadicRatFunc2 p)) (n : ℤ) (hn : n = 1 + k)
    (hT : ∀ g ∈ T, ∀ σ ∈ coefficientTieLogRadii c g, (k : ℝ) * σ < k * s) :
    ∃ u : Valuation (PadicRatFunc2 p) Γ, (∀ g, size2 (u g) = 0) ∧
      (∀ x : PadicClosure2 p, secondaryOrder (u (algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)) = 0) ∧
      (∀ g, ratFuncDerivation2 p g ≠ 0 → (0 ≤ secondaryOrder (u g) → n ≤ secondaryOrder (u (ratFuncDerivation2 p g))) ∧
        n - 1 ≤ secondaryOrder (u (ratFuncDerivation2 p g)) - secondaryOrder (u g)) ∧
      (∀ g, u (ratFuncApproximateDerivation l c g) ≤ u g) ∧
      ∀ g ∈ T, secondaryOrder (chosenDirectionalValuation c true s k g) = secondaryOrder (u g) ∧
          (chosenDirectionalValuation c true s k g ≤ 1 → u g ≤ 1) := by
  subst hn
  refine ⟨chosenDirectionalValuation c false 0 k, trivial_gauss_dim_zero c k, trivial_gauss_constant_order c k,
      ?_, trivial_gauss_pencil_bound l c k,
    ?_⟩
  · intro g hKey
    have hg : g ≠ 0 := by
      rintro rfl
      exact hKey (map_zero _)
    obtain ⟨j, hj⟩ := trivial_gauss_eq_mk_of_ne_zero c k hg
    obtain ⟨j', hj'⟩ := trivial_gauss_eq_mk_of_ne_zero c k hKey
    have h1 := trivial_gauss_derivation_bound c k g
    rw [hj, hj', value_mul_mk, zero_add, mk_int_le_iff] at h1
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [hj, value_order_mk] at h0
      have hle : chosenDirectionalValuation c false 0 k g ≤ 1 := by
        rw [hj, value_one_eq_mk, mk_int_le_iff]
        omega
      obtain ⟨x, hx⟩ := trivial_gauss_order_of_ne_zero c (by rcases hk with rfl | rfl <;> norm_num) hle
      have hD : ratFuncDerivation2 p (g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x) = ratFuncDerivation2 p g := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      have hNonzero : g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x ≠ 0 := by
        intro h
        rw [h, map_zero] at hD
        exact hKey hD.symm
      obtain ⟨m, hm⟩ := trivial_gauss_eq_mk_of_ne_zero c k hNonzero
      have h2 := trivial_gauss_derivation_bound c k (g - algebraMap (PadicClosure2 p) (PadicRatFunc2 p) x)
      rw [hD, hj', hm, value_mul_mk, zero_add, mk_int_le_iff] at h2
      rw [hm, value_one_eq_mk, mk_int_lt_iff] at hx
      rw [hj', value_order_mk]
      omega
    · rw [hj, hj', value_order_mk, value_order_mk]
      omega
  · intro g hg
    by_cases hStepAux5 : g = 0
    · subst hStepAux5
      simp only [map_zero]
      exact ⟨trivial, fun h => h⟩
    have hUpper2 := hT g hg
    obtain ⟨i, hi, hui, hwi⟩ :=
      unit_weight_derivative_estimate c hk s g hUpper2 (P := g.num) (by simp) (RatFunc.num_ne_zero hStepAux5)
    obtain ⟨j, hj, huNonzero2, hwj⟩ :=
      unit_weight_derivative_estimate c hk s g hUpper2 (P := g.denom) (by simp) (RatFunc.denom_ne_zero g)
    rw [ratfunc_valuation_num_denom (chosenDirectionalValuation c true s k), ratfunc_valuation_num_denom
        (chosenDirectionalValuation c false 0 k), valuation_map_eq_weighted_gauss,
      valuation_map_eq_weighted_gauss, valuation_map_eq_weighted_gauss, valuation_map_eq_weighted_gauss, hui, huNonzero2, hwi, hwj,
      mk_div_mk, mk_div_mk, value_order_mk, value_order_mk]
    refine ⟨rfl, fun hle => ?_⟩
    rw [value_one_eq_mk, value_mk_le_iff] at hle
    rw [sub_self, value_one_eq_mk, mk_int_le_iff]
    by_contra hlt
    rw [not_le] at hlt
    have hij : k * (j : ℤ) < k * i := by linarith
    have hgt : Real.log ‖(ex c g.denom).coeff j‖ + j * s <
        Real.log ‖(ex c g.num).coeff i‖ + i * s := by
      by_contra hMapLe
      rw [not_lt] at hMapLe
      obtain ⟨σ, hσ, hEqOn⟩ := signed_degree_gap hk hij _ _ s hMapLe
      have hNonzero : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      have := hUpper2 σ ⟨g.num, by simp, g.denom, by simp, i, j, hNonzero, Polynomial.mem_support_iff.1 hi,
        Polynomial.mem_support_iff.1 hj, hσ⟩
      linarith
    rcases hle with h | h
    · linarith
    · linarith [h.1]

theorem trivial_gauss_pencil_estimates (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (Z : Finset (PadicClosure2 p))
    (a c : PadicClosure2 p) (T : Set (PadicRatFunc2 p)) :
    ((∀ g ∈ T, ∀ σ ∈ coefficientTieLogRadii a g, σ < Real.log ‖c‖) →
      (star p l hl Z a c).hasCompatibleOrderValuation T 2 (none : DiscDirection a (Real.log ‖c‖))) ∧
    ∀ d : DiscDirection a (Real.log ‖c‖), d ≠ none →
      (∀ g ∈ T, ∀ σ ∈ coefficientTieLogRadii (discDirections Z a (Real.log ‖c‖) d) g, Real.log ‖c‖ < σ) →
      (star p l hl Z a c).hasCompatibleOrderValuation T 0 d := by
  refine ⟨fun h => ?_, ?_⟩
  · exact unit_weight_log_twist_estimate l a (Or.inl rfl) _ T 2 (by norm_num) fun g hg σ hσ => by
      have := h g hg σ hσ
      push_cast
      linarith
  · rintro (_ | x) hd h
    · exact absurd rfl hd
    · exact unit_weight_log_twist_estimate l _ (Or.inr rfl) _ T 0 (by norm_num) fun g hg σ hσ => by
        have := h g hg σ hσ
        push_cast
        linarith

theorem mk_product_coords (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem mk_inverse_coords (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk
  rw [← WithZero.coe_inv, ← ofAdd_neg]
  rfl

theorem mk_order_eq_neg (x : ℝ) (k : ℤ) : secondaryOrder (mk x k) = -k := by
  unfold secondaryOrder mk
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem mk_le_of_lex_le {x y : ℝ} {k j : ℤ} (h : toLex (x, k) ≤ toLex (y, j)) :
    mk x k ≤ mk y j := by
  unfold mk
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

def polePolynomial {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) : (PadicClosure2 p)[X] := ∏ y ∈ Z, (X - C y)

theorem pole_polynomial_ne_zero {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) : polePolynomial Z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => X_sub_C_ne_zero y

def poleSubalgebra {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) : Subalgebra (PadicClosure2 p) (PadicRatFunc2 p) where
  carrier := {g | ∃ (P : (PadicClosure2 p)[X]) (n : ℕ), g = algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P *
    (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (polePolynomial Z ^ n))⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    exact ⟨P * P', n + n', by simp only [map_mul, map_pow, pow_add, mul_inv]; ring⟩
  add_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    refine ⟨P * polePolynomial Z ^ n' + P' * polePolynomial Z ^ n, n + n', ?_⟩
    have hq : algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (polePolynomial Z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pole_polynomial_ne_zero Z)
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨C c, 0, by
    rw [pow_zero, map_one, inv_one, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]⟩

theorem map_polynomial_mem_pole_subalgebra {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (P : (PadicClosure2 p)[X]) :
    algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P ∈ poleSubalgebra Z :=
  ⟨P, 0, by simp⟩

theorem inv_mem_of_dvd_pole_polynomial {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) {P : (PadicClosure2 p)[X]} {n : ℕ}
    (hP : P ≠ 0) (h : P ∣ polePolynomial Z ^ n) :
    (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P)⁻¹ ∈ poleSubalgebra Z := by
  obtain ⟨S, hS⟩ := h
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact pow_ne_zero n (pole_polynomial_ne_zero Z) hS
  refine ⟨S, n, ?_⟩
  have h1 := RatFunc.algebraMap_ne_zero hP
  have h2 := RatFunc.algebraMap_ne_zero hS0
  rw [hS, map_mul]
  field_simp

theorem inv_mem_of_roots_subset {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) {P : (PadicClosure2 p)[X]} (hP : P ≠ 0)
    (hDataZ : ∀ x, P.eval x = 0 → x ∈ Z) : P ∣ polePolynomial Z ^ Multiset.card P.roots := by
  have key : ∀ s : Multiset (PadicClosure2 p), (∀ a ∈ s, a ∈ Z) →
      (s.map fun a => X - C a).prod ∣ polePolynomial Z ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      unfold polePolynomial
      exact Finset.dvd_prod_of_mem (fun y => X - C y) (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP).isUnit).mul_left_dvd]
  exact key _ fun a ha => hDataZ a ((mem_roots hP).mp ha)

theorem adjoin_le_pole_subalgebra {p : ℕ} [Fact p.Prime] {Z : Finset (PadicClosure2 p)} {base : Set (PadicRatFunc2 p)}
    (hB : IsAdmissibleBase Z base) {g : PadicRatFunc2 p} (hg : g ∈ base) :
    g ∈ poleSubalgebra Z ∧ g⁻¹ ∈ poleSubalgebra Z := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  have hn : g.num ≠ 0 := fun h => h0 (RatFunc.num_eq_zero_iff.mp h)
  have hd := g.denom_ne_zero
  have hnm := inv_mem_of_dvd_pole_polynomial Z hn (inv_mem_of_roots_subset Z hn fun x hx => hB g hg h0 x (Or.inl hx))
  have hdm := inv_mem_of_dvd_pole_polynomial Z hd (inv_mem_of_roots_subset Z hd fun x hx => hB g hg h0 x (Or.inr hx))
  have e := RatFunc.num_div_denom g
  constructor
  · rw [← e, div_eq_mul_inv]
    exact mul_mem (map_polynomial_mem_pole_subalgebra Z _) hdm
  · rw [← e, inv_div, div_eq_mul_inv]
    exact mul_mem (map_polynomial_mem_pole_subalgebra Z _) hnm

theorem exists_pole_denominator {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) {g : PadicRatFunc2 p}
    (hg : g ∈ poleSubalgebra Z) : (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) g.denom)⁻¹ ∈ poleSubalgebra Z := by
  obtain ⟨P, n, rfl⟩ := hg
  refine inv_mem_of_dvd_pole_polynomial Z (n := n) (RatFunc.denom_ne_zero _) ?_
  have := RatFunc.denom_div_dvd P (polePolynomial Z ^ n)
  rwa [div_eq_mul_inv] at this

theorem denom_roots_subset_poles {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) {g : PadicRatFunc2 p}
    (hg : g ∈ poleSubalgebra Z) : ratFuncDerivation2 p g ∈ poleSubalgebra Z := by
  obtain ⟨P, n, rfl⟩ := hg
  have hD : ∀ P : (PadicClosure2 p)[X], ratFuncDerivation2 p (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) P) =
      algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (derivative P) := (Classical.choose_spec (exists_padic_ratfunc_derivation p)).2
  have hu : (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (polePolynomial Z ^ n))⁻¹ ∈ poleSubalgebra Z :=
    ⟨1, n, by simp⟩
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hD]
  exact add_mem (mul_mem (map_polynomial_mem_pole_subalgebra Z _) (mul_mem (neg_mem (pow_mem hu 2))
    (map_polynomial_mem_pole_subalgebra Z _))) (mul_mem hu (map_polynomial_mem_pole_subalgebra Z _))

theorem generator_pencil_mem_pole_subalgebra {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (l : PadicClosure2 p →
    PadicClosure2 p) (b : PadicClosure2 p)
    {g : PadicRatFunc2 p} (hg : g ∈ poleSubalgebra Z) : ratFuncApproximateDerivation l b g ∈ poleSubalgebra Z := by
  have hd := exists_pole_denominator Z hg
  unfold ratFuncApproximateDerivation
  rw [div_eq_mul_inv, pow_two, mul_inv]
  exact mul_mem (sub_mem (mul_mem (map_polynomial_mem_pole_subalgebra Z _) (map_polynomial_mem_pole_subalgebra Z _))
    (mul_mem (map_polynomial_mem_pole_subalgebra Z _) (map_polynomial_mem_pole_subalgebra Z _))) (mul_mem hd hd)

theorem linear_factor_bound_outside_disc {p : ℕ} [Fact p.Prime] (z y : PadicClosure2 p) (s : ℝ)
    (h : Real.exp s ≤ ‖y - z‖) : shiftedWeightedPolynomialValuation z true s (-1) (X - C y) = mk (Real.log ‖z - y‖) 0 := by
  have he : ex z (X - C y) = X + C (z - y) := by
    unfold ex
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hL : s ≤ Real.log ‖z - y‖ := by
    have := Real.log_le_log (Real.exp_pos s) h
    rwa [Real.log_exp, norm_sub_rev] at this
  have hzy : z - y ≠ 0 := by
    intro h0
    rw [← norm_neg, neg_sub, h0, norm_zero] at h
    exact absurd h (not_le.mpr (Real.exp_pos s))
  unfold shiftedWeightedPolynomialValuation
  rw [he]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [mem_support_iff] at hn
    rcases n with _ | _ | n
    · simp
    · simp
      exact mk_le_of_lex_le (Prod.Lex.toLex_le_toLex.mpr
        (hL.lt_or_eq.imp id fun h => ⟨h, by norm_num⟩))
    · exfalso
      apply hn
      simp [coeff_X]
  · have h0 : (0 : ℕ) ∈ (X + C (z - y)).support := by
      rw [mem_support_iff]
      simpa using hzy
    refine le_trans (le_of_eq ?_) (Finset.le_sup h0)
    simp

theorem polynomial_order_of_roots_outside {p : ℕ} [Fact p.Prime] (z : PadicClosure2 p) (s : ℝ) {P : (PadicClosure2 p)[X]}
    (hP : P ≠ 0) : ∃ (x : ℝ) (m : ℕ), shiftedWeightedPolynomialValuation z true s (-1) P = mk x (-(m : ℤ)) := by
  have hNonzero : (ex z P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    intro h
    unfold ex at h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hP h
    · have := congrArg natDegree h
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  unfold shiftedWeightedPolynomialValuation
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ hNonzero
    (fun n => mk ((if true then Real.log ‖(ex z P).coeff n‖ else 0) + (n : ℝ) * s)
      (-1 * (n : ℤ)))
  exact ⟨_, n, by rw [hn, neg_one_mul]⟩

theorem pole_polynomial_order_bound {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (z : PadicClosure2 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) (n : ℕ) :
    ∃ x : ℝ, chosenDirectionalValuation z true s (-1) (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p)
        (polePolynomial Z ^ n)) = mk x 0 := by
  have hWitness : ∀ P : (PadicClosure2 p)[X], chosenDirectionalValuation z true s (-1) (algebraMap (PadicClosure2 p)[X]
      (PadicRatFunc2 p) P) =
      shiftedWeightedPolynomialValuation z true s (-1) P := Classical.choose_spec (exists_ratfunc_gauss_valuation p z true s (-1))
  have h1 : ∃ x : ℝ, chosenDirectionalValuation z true s (-1) (algebraMap (PadicClosure2 p)[X] (PadicRatFunc2 p) (polePolynomial Z)) =
      mk x 0 := by
    unfold polePolynomial
    rw [map_prod, map_prod]
    refine Finset.prod_induction _ (fun γ => ∃ x : ℝ, γ = mk x 0) ?_ ⟨0, ?_⟩ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [mk_product_coords, add_zero]⟩
    · rfl
    · intro y hy
      exact ⟨_, (hWitness _).trans (linear_factor_bound_outside_disc z y s (hz y hy))⟩
  obtain ⟨x, hx⟩ := h1
  rw [map_pow, map_pow, hx]
  clear hx
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [pow_succ, hy, mk_product_coords, add_zero]⟩

theorem pole_subalgebra_order_bound {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (z : PadicClosure2 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) {g : PadicRatFunc2 p} (hg : g ∈ poleSubalgebra Z) :
    0 ≤ secondaryOrder (chosenDirectionalValuation z true s (-1) g) := by
  obtain ⟨P, n, rfl⟩ := hg
  by_cases hP : P = 0
  · subst hP
    simp [secondaryOrder]
  have hWitness : ∀ P : (PadicClosure2 p)[X], chosenDirectionalValuation z true s (-1) (algebraMap (PadicClosure2 p)[X]
      (PadicRatFunc2 p) P) =
      shiftedWeightedPolynomialValuation z true s (-1) P := Classical.choose_spec (exists_ratfunc_gauss_valuation p z true s (-1))
  obtain ⟨x, m, hx⟩ := polynomial_order_of_roots_outside z s hP
  obtain ⟨y, hy⟩ := pole_polynomial_order_bound Z z s hz n
  rw [map_mul, map_inv₀, hy, hWitness, hx, mk_inverse_coords, mk_product_coords, mk_order_eq_neg]
  simp

theorem pencil_order_bound_away_from_poles (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (Z : Finset (PadicClosure2 p))
    (base : Set (PadicRatFunc2 p)) (hB : IsAdmissibleBase Z base) (a c : PadicClosure2 p)
    (z : {x : PadicClosure2 p // ‖x - a‖ ≤ Real.exp (Real.log ‖c‖) ∧ chooseInOpenBall (Real.log ‖c‖) x = x})
    (hz : ∀ y ∈ Z, Real.exp (Real.log ‖c‖) ≤ ‖y - z.1‖) :
    (star p l hl Z a c).HasStableIntegralSubalgebra base (some z : DiscDirection a (Real.log ‖c‖)) := by
  have hc : discDirections Z a (Real.log ‖c‖) (some z) = z.1 := by
    show discRepresentatives Z _ z.1 = z.1
    unfold discRepresentatives
    rw [if_neg]
    rintro ⟨y, hy, hlt⟩
    exact absurd (hz y hy) (not_le.mpr hlt)
  refine ⟨poleSubalgebra Z, fun g hg => adjoin_le_pole_subalgebra hB hg,
    fun g hg => ⟨denom_roots_subset_poles Z hg, generator_pencil_mem_pole_subalgebra Z l (discDirections Z a
        (Real.log ‖c‖) (some z)) hg, ?_⟩⟩
  show 0 ≤ secondaryOrder (chosenDirectionalValuation (discDirections Z a (Real.log ‖c‖) (some z)) true (Real.log ‖c‖) (-1) g)
  rw [hc]
  exact pole_subalgebra_order_bound Z z.1 _ hz hg

def Good (p : ℕ) [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (T : PadicClosure2 p → Set (PadicRatFunc2 p)) (m : ℕ)
    (radius2 : ℕ → PadicClosure2 p) : Prop :=
  0 ∈ Z ∧ (∀ j ≤ m, radius2 j ≠ 0) ∧ (∀ j < m, ‖radius2 (j + 1)‖ < ‖radius2 j‖) ∧
  (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ‖radius2 m‖ < ‖a - b‖ ∧ ‖a - b‖ < ‖radius2 0‖ ∧ ∃ j ≤ m, ‖radius2 j‖ = ‖a - b‖) ∧
  ∀ b ∈ Z, ∀ g ∈ T b, ∀ σ ∈ coefficientTieLogRadii b g, Real.log ‖radius2 m‖ < σ ∧ σ < Real.log ‖radius2 0‖ ∧
    ∀ j < m, ¬ (Real.log ‖radius2 (j + 1)‖ < σ ∧ σ < Real.log ‖radius2 j‖)

theorem log_norm_div_eq_sub {p : ℕ} [Fact p.Prime] {a b : PadicClosure2 p} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 0 < n) {σ : ℝ} (h : (n : ℝ) * σ = Real.log ‖a‖ - Real.log ‖b‖) :
    ∃ x : PadicClosure2 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact div_ne_zero ha hb hz.symm
  refine ⟨z, hZNeZero, ?_⟩
  have h1 : ‖z‖ ^ n = Real.exp σ ^ n := by
    rw [← norm_pow, hz, norm_div, ← Real.exp_nat_mul, h, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 ha), Real.exp_log (norm_pos_iff.2 hb)]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').1 h1

theorem breakpoint_eq_log_norm_ratio {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (g : PadicRatFunc2 p) {σ : ℝ}
    (hσ : σ ∈ coefficientTieLogRadii b g) : ∃ x : PadicClosure2 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨P, -, Q, -, i, j, hij, hi, hj, h⟩ := hσ
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine log_norm_div_eq_sub hi hj (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination -h
  · refine log_norm_div_eq_sub hj hi (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem breakpoints_finite {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (g : PadicRatFunc2 p) :
    (coefficientTieLogRadii b g).Finite := by
  set M := max (ex b g.num).natDegree (ex b g.denom).natDegree
  have hS : ({g.num, g.denom} : Set (PadicClosure2 p)[X]).Finite := Set.toFinite _
  refine (((hS.prod hS).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).image
    (fun q => (Real.log ‖(ex b q.1.2).coeff q.2.2‖ - Real.log ‖(ex b q.1.1).coeff q.2.1‖) /
      ((q.2.1 : ℝ) - q.2.2))).subset ?_
  rintro σ ⟨P, hP, Q, hQ, i, j, hij, hi, hj, h⟩
  have hM : ∀ R ∈ ({g.num, g.denom} : Set (PadicClosure2 p)[X]), (ex b R).natDegree ≤ M := by
    rintro R (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨((P, Q), (i, j)), ⟨⟨hP, hQ⟩, (le_natDegree_of_ne_zero hi).trans (hM P hP),
    (le_natDegree_of_ne_zero hj).trans (hM Q hQ)⟩, ?_⟩
  have hNonzero : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij)
  show (Real.log ‖(ex b Q).coeff j‖ - Real.log ‖(ex b P).coeff i‖) / ((i : ℝ) - j) = σ
  rw [div_eq_iff hNonzero]
  linear_combination -h

theorem exists_gap_in_finite_set {p : ℕ} [Fact p.Prime] (W : Finset ℝ) (hNonzero : W.Nonempty)
    (hW : ∀ w ∈ W, ∃ x : PadicClosure2 p, x ≠ 0 ∧ ‖x‖ = w) :
    ∃ (m : ℕ) (radius2 : ℕ → PadicClosure2 p), (∀ j ≤ m, radius2 j ≠ 0) ∧
      (∀ i j, i < j → j ≤ m → ‖radius2 j‖ < ‖radius2 i‖) ∧ (∀ j ≤ m, ‖radius2 j‖ ∈ W) ∧
      ∀ w ∈ W, ∃ j ≤ m, ‖radius2 j‖ = w := by
  revert hNonzero hW
  refine Finset.induction_on_max W (fun h => absurd h Finset.not_nonempty_empty) ?_
  intro a s has_transfer ih _ hW
  obtain ⟨x, hx0, hx⟩ := hW a (Finset.mem_insert_self a s)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun _ => x, fun _ _ => hx0, fun i j hij hj => by omega, ?_, ?_⟩
    · intro j _
      rw [hx]
      exact Finset.mem_insert_self a _
    · intro w hw
      have hwa : w = a := by simpa using hw
      exact ⟨0, le_rfl, hx.trans hwa.symm⟩
  · obtain ⟨m, radius2, h0, hlt, hmem, imported_bound_spec⟩ :=
      ih hs (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    refine ⟨m + 1, fun j => match j with | 0 => x | k + 1 => radius2 k, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hx0
      | succ k => exact h0 k (by omega)
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          show ‖radius2 k‖ < ‖x‖
          rw [hx]
          exact has_transfer _ (hmem k (by omega))
        | succ i => exact hlt i k (by omega) (by omega)
    · intro j hj
      cases j with
      | zero =>
        show ‖x‖ ∈ insert a s
        rw [hx]
        exact Finset.mem_insert_self a s
      | succ k => exact Finset.mem_insert_of_mem (hmem k (by omega))
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, Nat.zero_le _, hx⟩
      · obtain ⟨j, hj, e⟩ := imported_bound_spec w hw
        exact ⟨j + 1, by omega, e⟩

theorem exists_common_breakpoint_bounds (p : ℕ) [Fact p.Prime] (base : Set (PadicRatFunc2 p)) (T : PadicClosure2 p →
    Set (PadicRatFunc2 p))
    (hb : base.Finite) (hT : ∀ b, (T b).Finite) :
    ∃ (Z : Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p), IsAdmissibleBase Z base ∧ Good p Z T m radius2 := by
  let Z : Finset (PadicClosure2 p) := insert 0
    (hb.toFinset.biUnion fun g => g.num.roots.toFinset ∪ g.denom.roots.toFinset)
  have hDataZ : IsAdmissibleBase Z base := by
    intro g hg hg0 x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, hb.mem_toFinset.2 hg, ?_⟩)
    rcases hx with hx | hx
    · exact Finset.mem_union_left _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.num_ne_zero hg0)).2 hx))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.denom_ne_zero g)).2 hx))
  let S : Set ℝ := ((fun q : PadicClosure2 p × PadicClosure2 p => ‖q.1 - q.2‖) ''
      (((Z : Set (PadicClosure2 p)) ×ˢ (Z : Set (PadicClosure2 p))) ∩ {q | q.1 ≠ q.2})) ∪
    ⋃ b ∈ (Z : Set (PadicClosure2 p)), ⋃ g ∈ T b, Real.exp '' coefficientTieLogRadii b g
  have hFinite5 : S.Finite := by
    refine Set.Finite.union
      ((((Z.finite_toSet).prod Z.finite_toSet).inter_of_left _).image _) ?_
    exact Z.finite_toSet.biUnion fun b _ =>
      (hT b).biUnion fun g _ => (breakpoints_finite b g).image _
  have hSPos : ∀ w ∈ S, ∃ x : PadicClosure2 p, x ≠ 0 ∧ ‖x‖ = w := by
    rintro w (⟨q, ⟨-, hq⟩, rfl⟩ | hw)
    · exact ⟨q.1 - q.2, sub_ne_zero.2 hq, rfl⟩
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, -, g, -, σ, hσ, rfl⟩ := hw
      exact breakpoint_eq_log_norm_ratio b g hσ
  obtain ⟨M, hM⟩ := hFinite5.bddAbove
  obtain ⟨M', hM'⟩ := (hFinite5.image fun w => w⁻¹).bddAbove
  obtain ⟨guardedPhi, hxt⟩ := NormedField.exists_lt_norm (PadicClosure2 p) (max (max M M') 0)
  have hPosAux5 : 0 < ‖guardedPhi‖ := lt_of_le_of_lt (le_max_right _ _) hxt
  have hPhiNe4 : guardedPhi ≠ 0 := norm_pos_iff.1 hPosAux5
  have hwPos : ∀ w ∈ S, 0 < w := fun w hw => by
    obtain ⟨x, hx0, rfl⟩ := hSPos w hw
    exact norm_pos_iff.2 hx0
  have hInd2 : ∀ w ∈ S, w < ‖guardedPhi‖ := fun w hw =>
    lt_of_le_of_lt ((hM hw).trans ((le_max_left _ _).trans (le_max_left _ _))) hxt
  have hCompare2 : ∀ w ∈ S, ‖guardedPhi⁻¹‖ < w := fun w hw => by
    rw [norm_inv, inv_lt_comm₀ hPosAux5 (hwPos w hw)]
    exact lt_of_le_of_lt ((hM' ⟨w, hw, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hxt
  let W : Finset ℝ := insert ‖guardedPhi‖ (insert ‖guardedPhi⁻¹‖ hFinite5.toFinset)
  have hMemW7 : ∀ w ∈ S, w ∈ W := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hFinite5.mem_toFinset.2 hw))
  have hWr : ∀ w ∈ W, ∃ x : PadicClosure2 p, x ≠ 0 ∧ ‖x‖ = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨guardedPhi, hPhiNe4, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨guardedPhi⁻¹, inv_ne_zero hPhiNe4, rfl⟩
    exact hSPos w (hFinite5.mem_toFinset.1 hw)
  obtain ⟨m, radius2, h0, hlt, -, imported_bound_spec⟩ :=
    exists_gap_in_finite_set W ⟨_, Finset.mem_insert_self _ _⟩ hWr
  have hanti : ∀ i j, i ≤ j → j ≤ m → ‖radius2 j‖ ≤ ‖radius2 i‖ := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · exact (hlt i j h hj).le
    · exact le_rfl
  have hpos : ∀ k ≤ m, 0 < ‖radius2 k‖ := fun k hk => norm_pos_iff.2 (h0 k hk)
  obtain ⟨aevalTower_aeval_scaled, hjAux, intervalProjection2⟩ := imported_bound_spec _ (Finset.mem_insert_self _ _)
  obtain ⟨indexEmbed, hJ6, hIdentity5⟩ :=
    imported_bound_spec _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htop : ∀ w ∈ S, w < ‖radius2 0‖ := fun w hw =>
    lt_of_lt_of_le (intervalProjection2 ▸ hInd2 w hw) (hanti 0 aevalTower_aeval_scaled (Nat.zero_le _) hjAux)
  have hbot : ∀ w ∈ S, ‖radius2 m‖ < w := fun w hw =>
    lt_of_le_of_lt (hanti indexEmbed m hJ6 le_rfl) (hIdentity5 ▸ hCompare2 w hw)
  refine ⟨Z, m, radius2, hDataZ, Finset.mem_insert_self 0 _, h0,
    fun j hj => hlt j (j + 1) (Nat.lt_succ_self j) hj, ?_, ?_⟩
  · intro a ha b hb' hab
    have hw : ‖a - b‖ ∈ S := Or.inl ⟨(a, b), ⟨⟨ha, hb'⟩, hab⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := imported_bound_spec _ (hMemW7 _ hw)
    exact ⟨hbot _ hw, htop _ hw, j, hj, e⟩
  · intro b hbAux11 g hg σ hσ
    have hw : Real.exp σ ∈ S := by
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨b, hbAux11, g, hg, σ, hσ, rfl⟩
    obtain ⟨j, hj, e⟩ := imported_bound_spec _ (hMemW7 _ hw)
    have hSigmaNeZero : σ = Real.log ‖radius2 j‖ := by rw [e, Real.log_exp]
    refine ⟨(Real.log_lt_iff_lt_exp (hpos m le_rfl)).2 (hbot _ hw),
      (Real.lt_log_iff_exp_lt (hpos 0 (Nat.zero_le _))).2 (htop _ hw), ?_⟩
    rintro k hk ⟨h1, h2⟩
    rw [hSigmaNeZero] at h1 h2
    have hFirst := (Real.log_lt_log_iff (hpos _ hk) (hpos j hj)).1 h1
    have h2' := (Real.log_lt_log_iff (hpos j hj) (hpos k hk.le)).1 h2
    rcases le_or_gt j k with hjk | hjk
    · exact absurd (hanti j k hjk hk.le) (not_le.2 h2')
    · exact absurd (hanti (k + 1) j hjk hj) (not_le.2 hFirst)

def discCluster {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (s : ℝ) (b : PadicClosure2 p) : PadicClosure2 p :=
  Classical.epsilon fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s

theorem norm_add_le_max5 {p : ℕ} [Fact p.Prime] (x y : PadicClosure2 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem mem_disc_cluster_self {p : ℕ} [Fact p.Prime] {Z : Finset (PadicClosure2 p)} (s : ℝ) {b : PadicClosure2 p} (h : b ∈ Z) :
    discCluster Z s b ∈ Z ∧ ‖discCluster Z s b - b‖ ≤ Real.exp s :=
  Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s)
    ⟨b, h, by simpa using (Real.exp_pos s).le⟩

theorem disc_cluster_eq_of_dist_lt {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (s : ℝ) {b b' : PadicClosure2 p}
    (h : ‖b - b'‖ ≤ Real.exp s) : discCluster Z s b = discCluster Z s b' := by
  unfold discCluster
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := norm_add_le_max5 (y - b) (b - b')
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := norm_add_le_max5 (y - b') (b' - b)
    rw [sub_add_sub_cancel, ← norm_neg (b' - b), neg_sub] at this
    exact this.trans (max_le h1 h)

def vec2 {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p) : Type :=
  {x : ℕ × PadicClosure2 p // x.1 ≤ m ∧ x.2 ∈ Z ∧ discCluster Z (Real.log ‖radius2 x.1‖) x.2 = x.2}

def rootDiscCluster {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ →
    PadicClosure2 p) (h0 : (0 : PadicClosure2 p) ∈ Z) :
    vec2 Z m radius2 :=
  ⟨(0, discCluster Z (Real.log ‖radius2 0‖) 0), Nat.zero_le _, (mem_disc_cluster_self _ h0).1,
    disc_cluster_eq_of_dist_lt Z _ (mem_disc_cluster_self _ h0).2⟩

def starFamily (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl : IsApproximateLogarithm p l)
    (Z : Finset (PadicClosure2 p)) (m : ℕ)
    (radius2 : ℕ → PadicClosure2 p) (x : vec2 Z m radius2) : DirectionalValuationSystem p (PadicClosure2 p)
        (PadicRatFunc2 p) (ratFuncDerivation2 p) :=
  star p l hl Z x.1.2 (radius2 x.1.1)

def familyDirection {p : ℕ} [Fact p.Prime] {Z : Finset (PadicClosure2 p)} {m : ℕ} {radius2 : ℕ → PadicClosure2 p} (x : vec2 Z m radius2)
    (d : DiscDirection x.1.2 (Real.log ‖radius2 x.1.1‖)) (y : vec2 Z m radius2) : Prop :=
  y.1.1 = x.1.1 + 1 ∧ ∃ z, d = some z ∧ ‖z.1 - y.1.2‖ < ‖radius2 x.1.1‖

def signedStarFamily (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl : IsApproximateLogarithm p l)
    (Z : Finset (PadicClosure2 p)) (m : ℕ)
    (radius2 : ℕ → PadicClosure2 p) (e e' : Σ x : vec2 Z m radius2, (starFamily p l hl Z m radius2 x).Dir) : Prop :=
  (familyDirection e.1 e.2 e'.1 ∧ e'.2 = none) ∨ (familyDirection e'.1 e'.2 e.1 ∧ e.2 = none)

theorem representative_dist_lt {p : ℕ} [Fact p.Prime] (s : ℝ) (x : PadicClosure2 p) :
    ‖chooseInOpenBall s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem representative_eq_of_near {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : PadicClosure2 p}
    (h : ‖y - x‖ < Real.exp s) : chooseInOpenBall s y = chooseInOpenBall s x := by
  unfold chooseInOpenBall
  congr 1
  funext w
  apply propext
  constructor
  · intro hw
    have := norm_add_le_max5 (w - y) (y - x)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hw h)
  · intro hw
    have := norm_add_le_max5 (w - x) (x - y)
    rw [sub_add_sub_cancel, ← norm_neg (x - y), neg_sub] at this
    exact lt_of_le_of_lt this (max_lt hw h)

theorem representative_idempotent {p : ℕ} [Fact p.Prime] (s : ℝ) (x : PadicClosure2 p) :
    chooseInOpenBall s (chooseInOpenBall s x) = chooseInOpenBall s x :=
  representative_eq_of_near s (representative_dist_lt s x)

theorem signed_star_family_estimates (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (base : Set (PadicRatFunc2 p))
    (pairing_radical_bound : (PadicRatFunc2 p → PadicRatFunc2 p) → Set (PadicRatFunc2 p)) (Z :
        Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p)
    (hG : Good p Z (fun b => pairing_radical_bound (ratFuncApproximateDerivation l b)) m radius2) (hB :
        IsAdmissibleBase Z base) (x : vec2 Z m radius2)
    (d : (starFamily p l hl Z m radius2 x).Dir) :
    (∃ e', signedStarFamily p l hl Z m radius2 ⟨x, d⟩ e') ∨ (starFamily p l hl Z m radius2 x).HasStableIntegralSubalgebra base d ∨
      ∃ n : ℤ, 0 ≤ n ∧ (starFamily p l hl Z m radius2 x).hasCompatibleOrderValuation (pairing_radical_bound
          ((starFamily p l hl Z m radius2 x).δ d)) n d := by
  obtain ⟨⟨j, a⟩, hj, ha, hca⟩ := x
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖radius2 i‖) = ‖radius2 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.mpr (hG.2.1 i hi))
  change DiscDirection a (Real.log ‖radius2 j‖) at d
  rcases d with _ | z
  · rcases j with _ | j
    · right; right
      refine ⟨2, by norm_num, ?_⟩
      exact (trivial_gauss_pencil_estimates p l hl Z a (radius2 0) _).1
        (fun g hg σ hσ => (hG.2.2.2.2 a ha g hg σ hσ).2.1)
    · left
      have h1 : ‖chooseInOpenBall (Real.log ‖radius2 j‖) a - discCluster Z (Real.log ‖radius2 j‖) a‖ ≤
          Real.exp (Real.log ‖radius2 j‖) := by
        have := norm_add_le_max5 (chooseInOpenBall (Real.log ‖radius2 j‖) a - a) (a - discCluster Z (Real.log ‖radius2 j‖) a)
        rw [sub_add_sub_cancel, ← norm_neg (a - _), neg_sub] at this
        exact this.trans (max_le (representative_dist_lt _ a).le (mem_disc_cluster_self _ ha).2)
      refine ⟨⟨⟨(j, discCluster Z (Real.log ‖radius2 j‖) a), by omega, (mem_disc_cluster_self _ ha).1,
        disc_cluster_eq_of_dist_lt Z _ (mem_disc_cluster_self _ ha).2⟩,
        (some ⟨chooseInOpenBall (Real.log ‖radius2 j‖) a, h1, representative_idempotent _ a⟩ :
          DiscDirection (discCluster Z (Real.log ‖radius2 j‖) a) (Real.log ‖radius2 j‖))⟩, ?_⟩
      refine Or.inr ⟨⟨rfl, _, rfl, ?_⟩, rfl⟩
      have := representative_dist_lt (Real.log ‖radius2 j‖) a
      rwa [hr j (by omega)] at this
  · by_cases hb : ∃ y ∈ Z, ‖y - z.1‖ < Real.exp (Real.log ‖radius2 j‖)
    · obtain ⟨b, hbAux11, hbz⟩ := hb
      rcases lt_or_eq_of_le hj with hjm | rfl
      · left
        refine ⟨⟨⟨(j + 1, discCluster Z (Real.log ‖radius2 (j + 1)‖) b), hjm, (mem_disc_cluster_self _ hbAux11).1,
          disc_cluster_eq_of_dist_lt Z _ (mem_disc_cluster_self _ hbAux11).2⟩, none⟩, Or.inl ⟨⟨rfl, z, rfl, ?_⟩, rfl⟩⟩
        have h2 := norm_add_le_max5 (z.1 - b) (b - discCluster Z (Real.log ‖radius2 (j + 1)‖) b)
        rw [sub_add_sub_cancel] at h2
        have h3 : ‖z.1 - b‖ < ‖radius2 j‖ := by
          rw [← norm_neg, neg_sub]
          exact lt_of_lt_of_eq hbz (hr j hj)
        have h4 : ‖b - discCluster Z (Real.log ‖radius2 (j + 1)‖) b‖ < ‖radius2 j‖ := by
          rw [← norm_neg, neg_sub]
          have := (mem_disc_cluster_self (Real.log ‖radius2 (j + 1)‖) hbAux11).2
          rw [hr (j + 1) hjm] at this
          exact lt_of_le_of_lt this (hG.2.2.1 j hjm)
        exact lt_of_le_of_lt h2 (max_lt h3 h4)
      · right; right
        refine ⟨0, le_rfl, ?_⟩
        refine (trivial_gauss_pencil_estimates p l hl Z a (radius2 j) _).2 (some z) (by simp) ?_
        intro g hg σ hσ
        have hc : discDirections Z a (Real.log ‖radius2 j‖) (some z) ∈ Z := by
          show discRepresentatives Z _ z.1 ∈ Z
          unfold discRepresentatives
          rw [ite_cond_eq_true _ _ (eq_true ⟨b, hbAux11, hbz⟩)]
          exact (Classical.epsilon_spec
            (p := fun y => y ∈ Z ∧ ‖y - z.1‖ < Real.exp (Real.log ‖radius2 j‖)) ⟨b, hbAux11, hbz⟩).1
        exact (hG.2.2.2.2 _ hc g hg σ hσ).1
    · right; left
      push Not at hb
      exact pencil_order_bound_away_from_poles p l hl Z base hB a (radius2 j) z hb

theorem coord_mk_ne_zero (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem coord_dim_mk (x : ℝ) (k : ℤ) : size2 (mk x k) = x := by
  simp [size2, mk]

theorem coord_order_mk (x : ℝ) (k : ℤ) : secondaryOrder (mk x k) = -k := by
  simp [secondaryOrder, mk]

theorem coord_mk_le_iff (x x' : ℝ) (k k' : ℤ) :
    mk x k ≤ mk x' k' ↔ x < x' ∨ (x = x' ∧ k ≤ k') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem coord_one_eq_mk : (1 : Γ) = mk 0 0 := rfl

theorem coord_mk_div (x x' : ℝ) (k k' : ℤ) : mk x k / mk x' k' = mk (x - x') (k - k') := by
  unfold mk
  rw [← WithZero.coe_div]
  rfl

theorem gauss_valuation_eq_polynomial_sup {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (PadicClosure2 p)[X]) : chosenDirectionalValuation a t s k (algebraMap (PadicClosure2 p)[X]
        (PadicRatFunc2 p) P) = shiftedWeightedPolynomialValuation a t s k P :=
  Classical.choose_spec (exists_ratfunc_gauss_valuation p a t s k) P

theorem gauss_valuation_eq_ratfunc_quotient {p : ℕ} [Fact p.Prime] (a : PadicClosure2 p) (t : Bool) (s : ℝ) (k : ℤ)
    (g : PadicRatFunc2 p) : chosenDirectionalValuation a t s k g = shiftedWeightedPolynomialValuation a t s k g.num /
        shiftedWeightedPolynomialValuation a t s k g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, gauss_valuation_eq_polynomial_sup, gauss_valuation_eq_polynomial_sup]

theorem exists_affine_zero_of_sign_change (A B lo hi : ℝ) (hle : lo ≤ hi) (h1 : A + B * lo < 0)
    (h2 : 0 < A + B * hi) : ∃ σ, lo < σ ∧ σ < hi ∧ A + B * σ = 0 := by
  have hc : ContinuousOn (fun σ : ℝ => A + B * σ) (Set.Icc lo hi) := by fun_prop
  obtain ⟨σ, ⟨hs1, hSqrtLe4⟩, hs⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨σ, hs1, hSqrtLe4, hs⟩

theorem exists_dominant_expansion_coeff {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (P : (PadicClosure2 p)[X]) (hP : P ≠ 0) :
    ex b P ≠ 0 := by
  intro h
  apply hP
  have : (ex b P).comp (X - C b) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← this, h, Polynomial.zero_comp]

theorem dominant_coeff_stable_on_interval {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (P : (PadicClosure2 p)[X]) (hP : P ≠ 0)
    (lo hi : ℝ) (hlt : lo < hi)
    (hc : ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ) :
    ∃ n ∈ (ex b P).support,
      shiftedWeightedPolynomialValuation b true hi (-1) P = mk (Real.log ‖(ex b P).coeff n‖ + n * hi) (-1 * n) ∧
      shiftedWeightedPolynomialValuation b true lo 1 P = mk (Real.log ‖(ex b P).coeff n‖ + n * lo) (1 * n) := by
  have hNonzero : (ex b P).support.Nonempty :=
    Polynomial.support_nonempty.2 (exists_dominant_expansion_coeff b P hP)
  set L : ℕ → ℝ := fun i => Real.log ‖(ex b P).coeff i‖ with hL
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo < mid := by rw [hmid]; linarith
  have hHalfBound : mid < hi := by rw [hmid]; linarith
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i : ℕ => L i + i * mid) hNonzero
  have hstrict : ∀ i ∈ (ex b P).support, i ≠ n → L i + i * mid < L n + n * mid := fun i hi hBounds2 =>
    lt_of_le_of_ne (hmax i hi) (hc i hi n hn hBounds2 mid hm1 hHalfBound)
  have hHiDominant : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * hi < L n + n * hi ∨ (L i + i * hi = L n + n * hi ∧ n < i) := by
    intro i hi' hBounds2
    have hs := hstrict i hi' hBounds2
    rcases lt_trichotomy (L i + i * hi) (L n + n * hi) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - hi) > 0 := by nlinarith
      have h2 : (n : ℝ) - i < 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (n : ℝ) < i by linarith)
    · exfalso
      obtain ⟨σ, hs1, hSqrtLe4, hAuxBound2⟩ := exists_affine_zero_of_sign_change (L i - L n) ((i : ℝ) - n) mid hi hHalfBound.le
        (by linarith) (by linarith)
      exact hc i hi' n hn hBounds2 σ (by linarith) hSqrtLe4 (by linarith)
  have hLoDominant : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * lo < L n + n * lo ∨ (L i + i * lo = L n + n * lo ∧ i < n) := by
    intro i hi' hBounds2
    have hs := hstrict i hi' hBounds2
    rcases lt_trichotomy (L i + i * lo) (L n + n * lo) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - lo) > 0 := by nlinarith
      have h2 : (n : ℝ) - i > 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (i : ℝ) < n by linarith)
    · exfalso
      obtain ⟨σ, hs1, hSqrtLe4, hAuxBound2⟩ := exists_affine_zero_of_sign_change (L n - L i) ((n : ℝ) - i) lo mid hm1.le
        (by linarith) (by linarith)
      exact hc i hi' n hn hBounds2 σ hs1 (by linarith) (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · unfold shiftedWeightedPolynomialValuation
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases hBounds2 : i = n
      · rw [hBounds2]
      · rw [coord_mk_le_iff]
        rcases hHiDominant i hi' hBounds2 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * hi) (-1 * (i : ℤ)))
        hn
  · unfold shiftedWeightedPolynomialValuation
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases hBounds2 : i = n
      · rw [hBounds2]
      · rw [coord_mk_le_iff]
        rcases hLoDominant i hi' hBounds2 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * lo) (1 * (i : ℤ)))
        hn

theorem ratfunc_affine_of_dominant_coeffs {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (g : PadicRatFunc2 p) (P Q : (PadicClosure2 p)[X])
    (hP : P = g.num ∨ P = g.denom) (hQ : Q = g.num ∨ Q = g.denom) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ (ex b P).support) (hj : j ∈ (ex b Q).support) (σ : ℝ)
    (h : Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ) :
    σ ∈ coefficientTieLogRadii b g :=
  ⟨P, by rcases hP with rfl | rfl <;> simp, Q, by rcases hQ with rfl | rfl <;> simp, i, j, hij,
    Polynomial.mem_support_iff.1 hi, Polynomial.mem_support_iff.1 hj, h⟩

theorem gauss_affine_between_breakpoints {p : ℕ} [Fact p.Prime] (b : PadicClosure2 p) (lo hi : ℝ) (hlt : lo < hi)
    (g : PadicRatFunc2 p) (hc : ∀ σ ∈ coefficientTieLogRadii b g, ¬ (lo < σ ∧ σ < hi)) :
    secondaryOrder (chosenDirectionalValuation b true lo 1 g) = -secondaryOrder (chosenDirectionalValuation b true hi (-1) g) ∧
    size2 (chosenDirectionalValuation b true lo 1 g) = size2 (chosenDirectionalValuation b true hi (-1) g) -
        (hi - lo) * secondaryOrder (chosenDirectionalValuation b true hi (-1) g) ∧
    (chosenDirectionalValuation b true hi (-1) g ≤ 1 ↔ chosenDirectionalValuation b true lo 1 g ≤ 1) := by
  by_cases hg : g = 0
  · subst hg
    simp [secondaryOrder, size2]
  have hnum := RatFunc.num_ne_zero hg
  have hden := RatFunc.denom_ne_zero g
  have own : ∀ P : (PadicClosure2 p)[X], (P = g.num ∨ P = g.denom) →
      ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
        Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ :=
    fun P hP i hi j hj hij σ h1 h2 h =>
      hc σ (ratfunc_affine_of_dominant_coeffs b g P P hP hP i j hij hi hj σ h) ⟨h1, h2⟩
  obtain ⟨n1, hn1, hHIdentity, hNumDom⟩ := dominant_coeff_stable_on_interval b g.num hnum lo hi hlt (own _ (Or.inl rfl))
  obtain ⟨hFirstBound4, hn2, hDenDom, hProductLeX⟩ := dominant_coeff_stable_on_interval b g.denom hden lo hi hlt (own _ (Or.inr rfl))
  have cross : n1 ≠ hFirstBound4 → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b g.num).coeff n1‖ + n1 * σ ≠ Real.log ‖(ex b g.denom).coeff hFirstBound4‖ + hFirstBound4 * σ :=
    fun hNonzero σ h1 h2 h =>
      hc σ (ratfunc_affine_of_dominant_coeffs b g _ _ (Or.inl rfl) (Or.inr rfl) n1 hFirstBound4 hNonzero hn1 hn2 σ h) ⟨h1, h2⟩
  set A1 := Real.log ‖(ex b g.num).coeff n1‖
  set A2 := Real.log ‖(ex b g.denom).coeff hFirstBound4‖
  rw [gauss_valuation_eq_ratfunc_quotient, gauss_valuation_eq_ratfunc_quotient, hHIdentity, hNumDom, hDenDom, hProductLeX, coord_mk_div,
    coord_mk_div, coord_order_mk, coord_order_mk, coord_dim_mk, coord_dim_mk,
    coord_one_eq_mk, coord_mk_le_iff, coord_mk_le_iff]
  refine ⟨by ring, by push_cast; ring, ?_⟩
  by_cases hn : n1 = hFirstBound4
  · subst hn
    constructor
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
  · have cr := cross hn
    have hlen : 0 < hi - lo := by linarith
    rcases lt_or_gt_of_ne hn with h12 | h12
    · have hB : (n1 : ℝ) < hFirstBound4 := by exact_mod_cast h12
      have hd : A1 + n1 * lo - (A2 +      hFirstBound4 * lo) - (A1 + n1 * hi - (A2 + hFirstBound4 * hi)) =
          (hi - lo) * (hFirstBound4 - n1) := by ring
      have hpos : 0 < (hi - lo) * ((hFirstBound4 : ℝ) - n1) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨_, h'⟩)
        · by_cases hl : A1 + n1 * lo      - (A2 + hFirstBound4 * lo) ≤ 0
          · rcases hl.lt_or_eq with hl    | hl
            · exact Or.inl hl
            · exact Or.inr ⟨hl, by omega⟩
          · exfalso
            push Not at hl
            obtain ⟨σ, s1, s2, hSumEstimate3⟩ := exists_affine_zero_of_sign_change (A2 - A1) ((hFirstBound4 : ℝ) - n1) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    · have hB : (hFirstBound4 : ℝ) < n1 := by exact_mod_cast h12
      have hd : A1 + n1 * hi - (A2 +      hFirstBound4 * hi) - (A1 + n1 * lo - (A2 + hFirstBound4 * lo)) =
          (hi - lo) * (n1 - hFirstBound4) := by ring
      have hpos : 0 < (hi - lo) * ((n1    : ℝ) - hFirstBound4) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | ⟨_, h'⟩)
        · by_cases hh : A1 + n1 * hi      - (A2 + hFirstBound4 * hi) ≤ 0
          · rcases hh.lt_or_eq with hh    | hh
            · exact Or.inl hh
            · exact Or.inr ⟨hh, by omega⟩
          · exfalso
            push Not at hh
            obtain ⟨σ, s1, s2, hSumEstimate3⟩ := exists_affine_zero_of_sign_change (A1 - A2) ((n1 : ℝ) - hFirstBound4) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega

theorem finite_range_of_radius_sequence {p : ℕ} [Fact p.Prime] (m : ℕ) (radius2 : ℕ → PadicClosure2 p)
    (h : ∀ j < m, ‖radius2 (j + 1)‖ < ‖radius2 j‖) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ m) :
    ‖radius2 i'‖ ≤ ‖radius2 i‖ := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).le.trans (ih (by omega))

theorem exists_common_affine_intervals {p : ℕ} [Fact p.Prime] (T : PadicClosure2 p → Set (PadicRatFunc2 p)) (Z : Finset (PadicClosure2 p))
    (m : ℕ) (radius2 : ℕ → PadicClosure2 p) (hG : Good p Z T m radius2) (j : ℕ) (y : vec2 Z m radius2)
    (hy : y.1.1 = j + 1) (z : PadicClosure2 p) (hz : ‖z - y.1.2‖ < ‖radius2 j‖) :
    discRepresentatives Z (Real.log ‖radius2 j‖) z = y.1.2 := by
  have hjm : j < m := by have := y.2.1; omega
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖radius2 i‖) = ‖radius2 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.2 (hG.2.1 i hi))
  have hyMemZ : y.1.2 ∈ Z := y.2.2.1
  have hlt : ‖radius2 (j + 1)‖ < ‖radius2 j‖ := hG.2.2.1 j hjm
  unfold discRepresentatives
  have hex : ∃ w ∈ Z, ‖w - z‖ < Real.exp (Real.log ‖radius2 j‖) :=
    ⟨y.1.2, hyMemZ, by rw [hr j hjm.le, ← norm_neg, neg_sub]; exact hz⟩
  simp only [hex, ↓reduceIte]
  calc _ = discCluster Z (Real.log ‖radius2 y.1.1‖) y.1.2 := ?_
    _ = y.1.2 := y.2.2.2
  unfold discCluster
  congr 1
  funext w
  apply propext
  rw [hr j hjm.le, hr _ y.2.1, hy]
  constructor
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    by_cases hwy : w = y.1.2
    · rw [hwy, sub_self, norm_zero]; exact norm_nonneg _
    obtain ⟨-, -, i, hMapAux4, hi⟩ := hG.2.2.2.1 w hw y.1.2 hyMemZ hwy
    have h2 : ‖w - y.1.2‖ < ‖radius2 j‖ := by
      have := norm_add_le_max5 (w - z) (z - y.1.2)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt h1 hz)
    rw [← hi] at h2 ⊢
    have hji : j < i := by
      by_contra hh
      exact absurd (finite_range_of_radius_sequence m radius2 hG.2.2.1 i j (by omega) hjm.le) (not_le.2 h2)
    exact finite_range_of_radius_sequence m radius2 hG.2.2.1 (j + 1) i (by omega) hMapAux4
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    have := norm_add_le_max5 (w - y.1.2) (y.1.2 - z)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt (h1.trans_lt hlt) ?_)
    rw [← norm_neg, neg_sub]
    exact hz

theorem star_family_affine_on_intervals (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl : IsApproximateLogarithm p l)
    (pairing_radical_bound : (PadicRatFunc2 p → PadicRatFunc2 p) → Set (PadicRatFunc2 p)) (Z :
        Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p)
    (hG : Good p Z (fun b => pairing_radical_bound (ratFuncApproximateDerivation l b)) m radius2) (e e' : Σ x :
        vec2 Z m radius2, (starFamily p l hl Z m radius2 x).Dir)
    (h : signedStarFamily p l hl Z m radius2 e e') :
    (starFamily p l hl Z m radius2 e.1).δ e.2 = (starFamily p l hl Z m radius2 e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
      ∀ g ∈ pairing_radical_bound ((starFamily p l hl Z m radius2 e.1).δ e.2),
        secondaryOrder ((starFamily p l hl Z m radius2 e'.1).w e'.2 g) = -secondaryOrder ((starFamily p l hl Z m radius2 e.1).w e.2 g) ∧
        size2 ((starFamily p l hl Z m radius2 e'.1).w e'.2 g) =
          size2 ((starFamily p l hl Z m radius2 e.1).w e.2 g) - len * secondaryOrder ((starFamily p l hl Z m radius2 e.1).w e.2 g) ∧
        ((starFamily p l hl Z m radius2 e.1).w e.2 g ≤ 1 ↔ (starFamily p l hl Z m radius2 e'.1).w e'.2 g ≤ 1) := by
  rcases h with ⟨hd, heBound2⟩ | ⟨hd, he⟩
  · obtain ⟨x, d⟩ := e
    obtain ⟨y, d'⟩ := e'
    dsimp only at hd heBound2
    subst heBound2
    obtain ⟨hComp2, z, rfl, hz⟩ := hd
    have hc := exists_common_affine_intervals _ Z m radius2 hG x.1.1 y hComp2 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have hyMemZ : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖radius2 (x.1.1 + 1)‖ < Real.log ‖radius2 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖radius2 x.1.1‖ - Real.log ‖radius2 y.1.1‖, by rw [hComp2]; linarith,
      fun g hg => ?_⟩
    · show ratFuncApproximateDerivation l (discRepresentatives Z (Real.log ‖radius2 x.1.1‖) z.1) = ratFuncApproximateDerivation l y.1.2
      rw [hc]
    · change g ∈ pairing_radical_bound (ratFuncApproximateDerivation l (discRepresentatives Z (Real.log ‖radius2 x.1.1‖) z.1)) at hg
      rw [hc] at hg
      have hUpper2 : ∀ σ ∈ coefficientTieLogRadii y.1.2 g,
          ¬ (Real.log ‖radius2 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖radius2 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ hyMemZ g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := gauss_affine_between_breakpoints y.1.2 _ _ hlt g hUpper2
      rw [← hComp2] at c1 c2 finiteness_branch_of_auxiliary_results
      have hw1 : (starFamily p l hl Z m radius2 x).w (some z) g =
          chosenDirectionalValuation y.1.2 true (Real.log ‖radius2 x.1.1‖) (-1) g := by
        show chosenDirectionalValuation (discRepresentatives Z (Real.log ‖radius2 x.1.1‖) z.1) true (Real.log ‖radius2 x.1.1‖) (-1) g = _
        rw [hc]
      have hWeightAux4 : (starFamily p l hl Z m radius2 y).w none g = chosenDirectionalValuation y.1.2 true
          (Real.log ‖radius2 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, hWeightAux4]
      exact ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩
  · obtain ⟨y, d'⟩ := e
    obtain ⟨x, d⟩ := e'
    dsimp only at hd he
    subst he
    obtain ⟨hComp2, z, rfl, hz⟩ := hd
    have hc := exists_common_affine_intervals _ Z m radius2 hG x.1.1 y hComp2 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have hyMemZ : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖radius2 (x.1.1 + 1)‖ < Real.log ‖radius2 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖radius2 x.1.1‖ - Real.log ‖radius2 y.1.1‖, by rw [hComp2]; linarith,
      fun g hg => ?_⟩
    · show ratFuncApproximateDerivation l y.1.2 = ratFuncApproximateDerivation l (discRepresentatives Z (Real.log ‖radius2 x.1.1‖) z.1)
      rw [hc]
    · change g ∈ pairing_radical_bound (ratFuncApproximateDerivation l y.1.2) at hg
      have hUpper2 : ∀ σ ∈ coefficientTieLogRadii y.1.2 g,
          ¬ (Real.log ‖radius2 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖radius2 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ hyMemZ g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := gauss_affine_between_breakpoints y.1.2 _ _ hlt g hUpper2
      rw [← hComp2] at c1 c2 finiteness_branch_of_auxiliary_results
      have hw1 : (starFamily p l hl Z m radius2 x).w (some z) g =
          chosenDirectionalValuation y.1.2 true (Real.log ‖radius2 x.1.1‖) (-1) g := by
        show chosenDirectionalValuation (discRepresentatives Z (Real.log ‖radius2 x.1.1‖) z.1) true (Real.log ‖radius2 x.1.1‖) (-1) g = _
        rw [hc]
      have hWeightAux4 : (starFamily p l hl Z m radius2 y).w none g = chosenDirectionalValuation y.1.2 true
          (Real.log ‖radius2 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, hWeightAux4]
      refine ⟨by omega, ?_, finiteness_branch_of_auxiliary_results.symm⟩
      rw [c2, c1]
      push_cast
      ring


theorem disc_representative_close {p : ℕ} [Fact p.Prime] (s : ℝ) (x : PadicClosure2 p) :
    ‖chooseInOpenBall s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem disc_representatives_eq_of_close {p : ℕ} [Fact p.Prime] (s : ℝ) {x x' : PadicClosure2 p}
    (h : ‖x - x'‖ < Real.exp s) : chooseInOpenBall s x = chooseInOpenBall s x' := by
  unfold chooseInOpenBall
  congr 1
  funext y
  apply propext
  constructor
  · intro h1
    have := norm_add_le_max5 (y - x) (x - x')
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt h1 h)
  · intro h1
    have := norm_add_le_max5 (y - x') (x' - x)
    rw [sub_add_sub_cancel, ← norm_neg (x' - x), neg_sub] at this
    exact this.trans_lt (max_lt h1 h)

theorem growth_function_disc_compatibility {p : ℕ} [Fact p.Prime] {Z : Finset (PadicClosure2 p)} {T : PadicClosure2 p →
    Set (PadicRatFunc2 p)}
    {m : ℕ} {radius2 : ℕ → PadicClosure2 p} (hG : Good p Z T m radius2) {j : ℕ} (hj : j ≤ m) :
    Real.exp (Real.log ‖radius2 j‖) = ‖radius2 j‖ :=
  Real.exp_log (norm_pos_iff.mpr (hG.2.1 j hj))

theorem growth_function_interval_bound {p : ℕ} [Fact p.Prime] {Z : Finset (PadicClosure2 p)} {T : PadicClosure2 p → Set (PadicRatFunc2 p)}
    {m : ℕ} {radius2 : ℕ → PadicClosure2 p} (hG : Good p Z T m radius2) (x : vec2 Z m radius2) (hx : x.1.1 = 0) :
    x = rootDiscCluster Z m radius2 hG.1 := by
  obtain ⟨⟨j, a⟩, hjm, ha, hc⟩ := x
  simp only at hx
  subst hx
  have hc' : discCluster Z (Real.log ‖radius2 0‖) a = a := hc
  have hd : ‖a - 0‖ ≤ Real.exp (Real.log ‖radius2 0‖) := by
    rw [growth_function_disc_compatibility hG (Nat.zero_le m)]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hG.2.2.2.1 a ha 0 hG.1 h0).2.1.le
  apply Subtype.ext
  show ((0 : ℕ), a) = (0, discCluster Z (Real.log ‖radius2 0‖) 0)
  rw [Prod.mk.injEq]
  exact ⟨rfl, hc'.symm.trans (disc_cluster_eq_of_dist_lt Z _ hd)⟩

theorem growth_function_direction_bound {p : ℕ} [Fact p.Prime] {Z : Finset (PadicClosure2 p)} {T : PadicClosure2 p →
    Set (PadicRatFunc2 p)}
    {m : ℕ} {radius2 : ℕ → PadicClosure2 p} (hG : Good p Z T m radius2) (x : vec2 Z m radius2) (i : ℕ)
    (hi : x.1.1 = i + 1) :
    ∃ (y : vec2 Z m radius2) (d : DiscDirection y.1.2 (Real.log ‖radius2 y.1.1‖)),
      d ≠ none ∧ familyDirection y d x := by
  have hMapAux4 : i ≤ m := by have := x.2.1; omega
  have hcs := mem_disc_cluster_self (Real.log ‖radius2 i‖) x.2.2.1
  have hr := disc_representative_close (Real.log ‖radius2 i‖) x.1.2
  have hrSq := disc_representatives_eq_of_close (Real.log ‖radius2 i‖) hr
  have hz : ‖chooseInOpenBall (Real.log ‖radius2 i‖) x.1.2 - discCluster Z (Real.log ‖radius2 i‖) x.1.2‖ ≤
      Real.exp (Real.log ‖radius2 i‖) := by
    have := norm_add_le_max5 (chooseInOpenBall (Real.log ‖radius2 i‖) x.1.2 - x.1.2)
      (x.1.2 - discCluster Z (Real.log ‖radius2 i‖) x.1.2)
    rw [sub_add_sub_cancel] at this
    refine this.trans (max_le hr.le ?_)
    rw [← norm_neg, neg_sub]
    exact hcs.2
  refine ⟨⟨(i, discCluster Z (Real.log ‖radius2 i‖) x.1.2), hMapAux4, hcs.1, disc_cluster_eq_of_dist_lt Z _ hcs.2⟩,
    some ⟨chooseInOpenBall (Real.log ‖radius2 i‖) x.1.2, hz, hrSq⟩, Option.some_ne_none _, hi, _, rfl, ?_⟩
  show ‖chooseInOpenBall (Real.log ‖radius2 i‖) x.1.2 - x.1.2‖ < ‖radius2 i‖
  exact hr.trans_eq (growth_function_disc_compatibility hG hMapAux4)

theorem star_family_growth_estimates (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl :
    IsApproximateLogarithm p l) (Z : Finset (PadicClosure2 p))
    (T : PadicClosure2 p → Set (PadicRatFunc2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p) (hG : Good p Z T m radius2) :
    (∀ x, Relation.ReflTransGen (fun y z => ∃ d d', signedStarFamily p l hl Z m radius2 ⟨y, d⟩ ⟨z, d'⟩)
      (rootDiscCluster Z m radius2 hG.1) x) ∧
    (∀ x, x ≠ rootDiscCluster Z m radius2 hG.1 → ∃ (y : vec2 Z m radius2) (d : (starFamily p l hl Z m radius2 y).Dir),
      d ≠ none ∧ signedStarFamily p l hl Z m radius2 ⟨x, none⟩ ⟨y, d⟩ ∧ m - x.1.1 < m - y.1.1) ∧
    (∀ x (d : (starFamily p l hl Z m radius2 x).Dir) e', d ≠ none → signedStarFamily p l hl Z m radius2 ⟨x, d⟩ e' →
      e'.2 = none ∧ m - e'.1.1.1 < m - x.1.1) ∧
    (∀ x e', signedStarFamily p l hl Z m radius2 ⟨x, none⟩ e' → e'.2 ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices h : ∀ (n : ℕ) (x : vec2 Z m radius2), x.1.1 = n →
        Relation.ReflTransGen (fun y z => ∃ d d', signedStarFamily p l hl Z m radius2 ⟨y, d⟩ ⟨z, d'⟩)
          (rootDiscCluster Z m radius2 hG.1) x from fun x => h _ x rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl := growth_function_interval_bound hG x hx
      exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro x hx
      obtain ⟨y, d, _, hd⟩ := growth_function_direction_bound hG x i hx
      exact (ih y (by have := hd.1; omega)).tail ⟨d, none, Or.inl ⟨hd, rfl⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.1.1 = i + 1 := by
      rcases h : x.1.1 with _ | i
      · exact absurd (growth_function_interval_bound hG x h) hx
      · exact ⟨i, rfl⟩
    obtain ⟨y, d, hdn, hd⟩ := growth_function_direction_bound hG x i hi
    refine ⟨y, d, hdn, Or.inr ⟨hd, rfl⟩, ?_⟩
    have := x.2.1
    have := hd.1
    omega
  · rintro x d e' hdn (⟨hd, he⟩ | ⟨_, hd⟩)
    · refine ⟨he, ?_⟩
      have h1 : e'.1.1.1 ≤ m := e'.1.2.1
      have h2 : e'.1.1.1 = x.1.1 + 1 := hd.1
      omega
    · exact absurd hd hdn
  · rintro x e' (⟨⟨_, z, hz, _⟩, _⟩ | ⟨⟨_, z, hz, _⟩, _⟩)
    · cases hz
    · rw [hz]
      exact Option.some_ne_none _

theorem signed_family_compatibility {p : ℕ} [Fact p.Prime] (Z : Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p) :
    Finite (vec2 Z m radius2) :=
  Finite.of_injective (β := Fin (m + 1) × Z)
    (fun x => (⟨x.1.1, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1.2, x.2.2.1⟩)) (by
      rintro ⟨⟨j, a⟩, h⟩ ⟨⟨j', a'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)

def discClusterComplex (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl : IsApproximateLogarithm p l)
    (base : Set (PadicRatFunc2 p))
    (pairing_radical_bound : (PadicRatFunc2 p → PadicRatFunc2 p) → Set (PadicRatFunc2 p)) (Z :
        Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p)
    (hG : Good p Z (fun b => pairing_radical_bound (ratFuncApproximateDerivation l b)) m radius2) (hB : IsAdmissibleBase Z base) :
    Complex p (PadicClosure2 p) (PadicRatFunc2 p) (ratFuncDerivation2 p) base pairing_radical_bound where
  V := vec2 Z m radius2
  finite := signed_family_compatibility Z m radius2
  root := rootDiscCluster Z m radius2 hG.1
  S := starFamily p l hl Z m radius2
  Edge := signedStarFamily p l hl Z m radius2
  symm _ _ h := h.symm
  kinds x d := signed_star_family_estimates p l hl base pairing_radical_bound Z m radius2 hG hB x d
  edge e e' h := star_family_affine_on_intervals p l hl pairing_radical_bound Z m radius2 hG e e' h
  conn := (star_family_growth_estimates p l hl Z _ m radius2 hG).1

def combinedStarData (p : ℕ) [Fact p.Prime] (l : PadicClosure2 p → PadicClosure2 p) (hl : IsApproximateLogarithm p l)
    (base : Set (PadicRatFunc2 p))
    (pairing_radical_bound : (PadicRatFunc2 p → PadicRatFunc2 p) → Set (PadicRatFunc2 p)) (Z :
        Finset (PadicClosure2 p)) (m : ℕ) (radius2 : ℕ → PadicClosure2 p)
    (hG : Good p Z (fun b => pairing_radical_bound (ratFuncApproximateDerivation l b)) m radius2) (hB : IsAdmissibleBase Z base) :
    (discClusterComplex p l hl base pairing_radical_bound Z m radius2 hG hB).RootedPolynomialStructure
        (Algebra.adjoin (PadicClosure2 p) {(RatFunc.X : PadicRatFunc2 p)}) where
  up _ := none
  height x := m - x.1.1
  independence x := (exists_disc_valuation_data p l Z x.1.2 (radius2 x.1.1)).2.2.2.2.2.2.1
  top := (trivial_gauss_pencil_estimates p l hl Z _ _ _).1 fun g hg σ hσ =>
    (hG.2.2.2.2 _ (mem_disc_cluster_self _ hG.1).1 g hg σ hσ).2.1
  parent := (star_family_growth_estimates p l hl Z _ m radius2 hG).2.1
  child := (star_family_growth_estimates p l hl Z _ m radius2 hG).2.2.1
  hEdgeUp := (star_family_growth_estimates p l hl Z _ m radius2 hG).2.2.2
  poly x g hg := by
    obtain ⟨h1, h2, h3⟩ := (exists_disc_valuation_data p l Z x.1.2 (radius2 x.1.1)).2.2.2.2.2.2.2 g hg
    refine ⟨h1, h2 _, fun d => ⟨h2 _, ?_⟩⟩
    rcases d with _ | d
    · intro h
      exact absurd rfl h
    · intro _
      exact h3 _

end combined_consequences_of_approx_logs

theorem combined_consequences_of_approx_logs : RatFuncComplexExistenceReduction := by
  intro hE p hp
  obtain ⟨l, hl⟩ := hE p
  refine ⟨ArithmeticCore.ValuationComplexes.combined_consequences_of_approx_logs.ratFuncDerivation2 p,
    (Classical.choose_spec (ArithmeticCore.ValuationComplexes.combined_consequences_of_approx_logs.exists_padic_ratfunc_derivation p)).1, ?_⟩
  intro base pairing_radical_bound hb ht
  obtain ⟨Z, m, radius2, hB, hG⟩ := ArithmeticCore.ValuationComplexes.combined_consequences_of_approx_logs.exists_common_breakpoint_bounds p base
    (fun b => pairing_radical_bound (ArithmeticCore.ValuationComplexes.combined_consequences_of_approx_logs.ratFuncApproximateDerivation l b)) hb (fun b => ht _)
  exact ⟨ArithmeticCore.ValuationComplexes.combined_consequences_of_approx_logs.discClusterComplex p l hl base
      pairing_radical_bound Z m radius2 hG hB,
    ⟨ArithmeticCore.ValuationComplexes.combined_consequences_of_approx_logs.combinedStarData p l hl base
        pairing_radical_bound Z m radius2 hG hB⟩⟩

end ArithmeticCore.ValuationComplexes
