/- Reading edition
Encodes local Jacobian integrality using finite sets of integral and strictly small
elements and derives finite-place bounds for specialized coefficients.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.P.PartialHomomorphismValueRules
import P.Arithmetic.F.FinitePlaceNormEstimates

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.JacobianHeightComparison

open ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound (mem_and_val_mul val_pow_of_mem4 val_one2 val_inv_of_mem val_ne_zero_of_inv_mem one_lt_abs_norm_maximal_ideal3
  place_le_inv_norm_of_lt_one)

inductive ValuationCase (k K : Type) (p M c s : ℕ) where
  | unit (u : Fin p → K)
  | small (u : Fin p → K) (x : K)
  | eqn (u : Fin p → K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | const (a : k)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y) {p : ℕ}
  (D : Fin p → Derivation k K K) (E : Set K) (m : ℕ) (f : Fin (p + 1) → K)

abbrev ModelValuationCase : Type := ValuationCase k K p Y.M Δ.count Δ.size

def equationValue (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def normalizedEquationValue (j : Fin Δ.count) (b : Fin (Y.M + 1)) (l : Fin Δ.size) : K := equationValue Δ j l / Y.x b ^ Δ.deg j

def differenceQuotient (u : Fin p → K) (y : K) (i : Fin (p + 1)) : K := (f i / logJacobian4 D u ^ m) ^ Δ.level / y ^ m

def eventual_base_mem : ModelValuationCase Δ (p := p) → Option (Fin p → K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ => some u
  | .const _ => none

def IsStandard : ModelValuationCase Δ (p := p) → Prop
  | .unit u => logJacobian4 D u ≠ 0 ∧ ∀ i, u i ∈ E
  | .small u x => logJacobian4 D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ x ≠ 0
  | .eqn u j _ l => logJacobian4 D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ equationValue Δ j l ≠ 0
  | .const a => a ≠ 0

open Classical in
def integralTests : ModelValuationCase Δ (p := p) → Finset K
  | .unit u => Finset.univ.image (differenceQuotient Δ D m f u 1) ∪ Finset.univ.image u ∪ Finset.univ.image (fun i => (u i)⁻¹)
  | .small u x => Finset.univ.image (differenceQuotient Δ D m f u (x ^ Δ.level))
  | .eqn u j b l => Finset.univ.image (differenceQuotient Δ D m f u (normalizedEquationValue Δ j b l ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪ Finset.univ.image (fun l' => equationValue Δ j l' / equationValue Δ j l)
  | .const _ => ∅

open Classical in
def strictTests : ModelValuationCase Δ (p := p) → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ j b l => {normalizedEquationValue Δ j b l}
  | .const a => {algebraMap k K a}

open Classical in
def checkedIntegralTests (c : ModelValuationCase Δ (p := p)) : Finset K := if IsStandard Δ D E c then integralTests Δ D m f c else ∅

open Classical in
def checkedStrictTests (c : ModelValuationCase Δ (p := p)) : Finset K := if IsStandard Δ D E c then strictTests Δ c else {1}

theorem jacobian_ne_zero_and_frame_mem {c : ModelValuationCase Δ (p := p)} {u : Fin p → K} (hc : IsStandard Δ D E c) (hu : eventual_base_mem Δ c = some u) :
    logJacobian4 D u ≠ 0 ∧ ∀ i, u i ∈ E := by
  cases c <;> simp only [eventual_base_mem, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [IsStandard] at hc <;> first | exact hc | exact ⟨hc.1, hc.2.1⟩

theorem exists_const_of_frame_none {c : ModelValuationCase Δ (p := p)} (hc : eventual_base_mem Δ c = none) : ∃ a, c = .const a := by
  cases c <;> simp only [eventual_base_mem, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem mem_valuation_subring_of_pow_mem2 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem mem_of_pow_div_pow_mem {O : ValuationSubring K} {a y : K} {e n : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ n ∈ O) : a ∈ O := by
  refine mem_valuation_subring_of_pow_mem2 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero n hy0)]
  exact mul_mem h (pow_mem hy n)

theorem frame_integrality_of_certificate {O : ValuationSubring K} {c : ModelValuationCase Δ (p := p)} {u : Fin p → K} (hc : IsStandard Δ D E c)
    (hu : eventual_base_mem Δ c = some u) (hA : ∀ a ∈ checkedIntegralTests Δ D E m f c, a ∈ O) (hB : ∀ b ∈ checkedStrictTests Δ D E c, O.valuation b < 1)
    (i : Fin (p + 1)) : f i / logJacobian4 D u ^ m ∈ O := by
  have hA' : ∀ a ∈ integralTests Δ D m f c, a ∈ O := by simpa only [checkedIntegralTests, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ strictTests Δ c, O.valuation b < 1 := by simpa only [checkedStrictTests, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have hq := hA' (differenceQuotient Δ D m f u' 1 i) (by simp [integralTests])
    exact mem_of_pow_div_pow_mem Δ.levelPos (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [strictTests])).le
    have hq := hA' (differenceQuotient Δ D m f u' (x ^ Δ.level) i) (by simp [integralTests])
    exact mem_of_pow_div_pow_mem Δ.levelPos (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' j b l =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have he0 : normalizedEquationValue Δ j b l ≠ 0 := div_ne_zero hc.2.2 (pow_ne_zero _ (Y.x_ne b))
    have he : normalizedEquationValue Δ j b l ∈ O := (O.valuation_le_one_iff _).mp (hB' _ (by simp [strictTests])).le
    have hq := hA' (differenceQuotient Δ D m f u' (normalizedEquationValue Δ j b l ^ Δ.weight j) i) (by simp [integralTests])
    exact mem_of_pow_div_pow_mem Δ.levelPos (pow_mem he _) (pow_ne_zero _ he0) hq
  | const a => simp [eventual_base_mem] at hu

theorem frame_isSome_of_strict_tests {O : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ O) {c : ModelValuationCase Δ (p := p)}
    (hc : IsStandard Δ D E c) (hB : ∀ b ∈ checkedStrictTests Δ D E c, O.valuation b < 1) : (eventual_base_mem Δ c).isSome := by
  cases c with
  | const a =>
    exfalso
    have ha : a ≠ 0 := hc
    have hlt : O.valuation (algebraMap k K a) < 1 := hB _ (by simp [checkedStrictTests, hc, strictTests])
    have hinv : O.valuation (algebraMap k K a)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (O.valuation_le_one_iff _).mpr (hk a⁻¹)
    have h1 := (O.valuation.one_lt_val_iff (inv_ne_zero ((map_ne_zero (algebraMap k K)).mpr ha))).mpr
      (by rwa [inv_inv])
    exact (not_lt.mpr hinv) h1
  | _ => rfl

theorem exists_valuation_case_of_restriction (hLocal52 : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ E) ∧ logJacobian4 D u ≠ 0 ∧ y ≠ 0 ∧ (∀ i, (f i / logJacobian4 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.IsLocalEquationValue O j x ∧ y = x ^ Δ.weight j)))
    (O : ValuationSubring K) : ∃ c : ModelValuationCase Δ (p := p), IsStandard Δ D E c ∧ (∀ a ∈ checkedIntegralTests Δ D E m f c, a ∈ O) ∧
      ∀ b ∈ checkedStrictTests Δ D E c, O.valuation b < 1 := by
  classical
  by_cases hk : ∀ a : k, algebraMap k K a ∈ O
  swap
  · obtain ⟨a, ha⟩ := not_forall.mp hk
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (by rw [map_zero]; exact zero_mem O)
    have hgt : 1 < O.valuation (algebraMap k K a) := not_le.mp fun h => ha ((O.valuation_le_one_iff _).mp h)
    have hlt : O.valuation (algebraMap k K a⁻¹) < 1 := by
      rw [map_inv₀]
      exact (O.valuation.one_lt_val_iff ((map_ne_zero (algebraMap k K)).mpr ha0)).mp hgt
    have hV : IsStandard Δ D E (.const a⁻¹ : ModelValuationCase Δ (p := p)) := inv_ne_zero ha0
    refine ⟨.const a⁻¹, hV, ?_, ?_⟩
    · simp [checkedIntegralTests, hV, integralTests]
    · simpa [checkedStrictTests, hV, strictTests] using hlt
  obtain ⟨u, y, hE, hIndexJ, hy0, hq, hCases⟩ := hLocal52 O hk
  rcases hCases with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, hWitness, hmax⟩, rfl⟩⟩
  · have hV : IsStandard Δ D E (.unit u : ModelValuationCase Δ (p := p)) := ⟨hIndexJ, hE⟩
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [checkedIntegralTests, hV, ↓reduceIte, integralTests, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [checkedStrictTests, hV, strictTests]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.levelPos.ne')
    have hV : IsStandard Δ D E (.small u x : ModelValuationCase Δ (p := p)) := ⟨hIndexJ, hE, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [checkedIntegralTests, hV, ↓reduceIte, integralTests, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [checkedStrictTests, hV, strictTests] using hx
  · have hv' : O.valuation x = O.valuation (normalizedEquationValue Δ j b l) := hWitness
    have hDetNe46 : equationValue Δ j l ≠ 0 := by
      intro hDetNe46
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hDetNe46, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hV : IsStandard Δ D E (.eqn u j b l : ModelValuationCase Δ (p := p)) := ⟨hIndexJ, hE, hDetNe46⟩
    refine ⟨.eqn u j b l, hV, ?_, ?_⟩
    · simp only [checkedIntegralTests, hV, ↓reduceIte, integralTests, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨l', rfl⟩)
      · refine (O.valuation_le_one_iff _).mp ?_
        have h := (O.valuation_le_one_iff _).mpr (hq i)
        simpa only [differenceQuotient, map_div₀, map_pow, hv'] using h
      · exact hb i
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simp only [checkedStrictTests, hV, ↓reduceIte, strictTests, Finset.mem_singleton, forall_eq]
      rw [← hv']
      exact hx

private theorem log_iSup_le_of_pow_le {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

private theorem coeff_pow_le_of_quotient_bound {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (w : FinitePlace F)
    (u : Fin p → K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : differenceQuotient Δ D m f u y i ∈ z.A) (hQuotLe : w (z.val (differenceQuotient Δ D m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (hIndexJ : logJacobian4 D u ∈ z.A) (hValPos13 : logJacobian4 D u ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (logJacobian4 D u)) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = differenceQuotient Δ D m f u y i * y ^ m * logJacobian4 D u ^ (m * Δ.level) := by
    simp only [differenceQuotient, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← val_pow_of_mem4 z hfi, key, mem_and_val_mul z (mul_mem hq (pow_mem hy m)) (pow_mem hIndexJ _),
    mem_and_val_mul z hq (pow_mem hy m), val_pow_of_mem4 z hy, val_pow_of_mem4 z hIndexJ, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (logJacobian4 D u)) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (differenceQuotient Δ D m f u y i)) * (w (z.val y) ^ m * w (z.val (logJacobian4 D u)) ^ (m * Δ.level)) := by
        ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (logJacobian4 D u)) ^ (m * Δ.level)) := mul_le_mul_of_nonneg_right hQuotLe h0
    _ = _ := by ring

open Classical in
theorem finite_place_bound_of_valuation_case {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (w : FinitePlace F)
    (c : ModelValuationCase Δ (p := p)) (u : Fin p → K) (hc : IsStandard Δ D E c) (hu : eventual_base_mem Δ c = some u)
    (hA : ∀ a ∈ checkedIntegralTests Δ D E m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ checkedStrictTests Δ D E c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (hBoundNonneg10 : z.val (f 0) ≠ 0)
    (hIndexJ : logJacobian4 D u ∈ z.A) (hJ' : (logJacobian4 D u)⁻¹ ∈ z.A) (hu' : ∀ i, u i ∈ z.A ∧ (u i)⁻¹ ∈ z.A)
    (hSystem7 : Δ.IsGeometricallyGood z w) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (logJacobian4 D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_abs_norm_maximal_ideal3 w
  have hLogNormBound : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have hNPos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have hValPos13 : logJacobian4 D u ≠ 0 := (jacobian_ne_zero_and_frame_mem Δ D E hc hu).1
  have hWeighted : 0 < w (z.val (logJacobian4 D u)) := FinitePlace.pos_iff.2 (val_ne_zero_of_inv_mem z hIndexJ hJ' hValPos13)
  have hL : Δ.level ≠ 0 := Δ.levelPos.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hFin4 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (logJacobian4 D u)) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤ m * (Real.log (w (z.val (logJacobian4 D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_iSup_le_of_pow_le w (fun i => z.val (f i)) hL hBoundNonneg10 (mul_pos (pow_pos hWeighted m) (pow_pos hNPos m)).le h
    rw [Real.log_mul (pow_pos hWeighted m).ne' (pow_pos hNPos m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hA' : ∀ a ∈ integralTests Δ D m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [checkedIntegralTests, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ strictTests Δ c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [checkedStrictTests, hc, ↓reduceIte] using hb)
  cases c with
  | const a => simp [eventual_base_mem] at hu
  | unit u' =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply hValPos13
      unfold logJacobian4
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hw1 : ∀ i, w (z.val (u' i)) = 1 := by
      intro i
      obtain ⟨ha, hA7⟩ := hA' (u' i) (by simp [integralTests])
      obtain ⟨hb, hb1⟩ := hA' (u' i)⁻¹ (by simp [integralTests])
      have hNonzero : z.val (u' i) ≠ 0 := val_ne_zero_of_inv_mem z ha hb (hu0 i)
      rw [val_inv_of_mem z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 hNonzero)] at hb1
      exact le_antisymm hA7 hb1
    have hno : ¬ ∃ i, w (z.val (u' i)) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
    have hS := log_iSup_le_of_pow_le w (fun i => z.val (f i)) hL hBoundNonneg10 (pow_pos hWeighted m).le fun i => by
      have hq := hA' (differenceQuotient Δ D m f u' 1 i) (by simp [integralTests])
      refine (coeff_pow_le_of_quotient_bound Δ D m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) hIndexJ hValPos13).trans ?_
      rw [val_one2, map_one, one_pow, mul_one, pow_mul]
    rw [Real.log_pow] at hS
    simp only [hno, ↓reduceIte, sub_zero]
    exact hS
  | small u' x =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [strictTests])
    have hxLe := place_le_inv_norm_of_lt_one w hx1
    refine hFin4 fun i => ?_
    have hq := hA' (differenceQuotient Δ D m f u' (x ^ Δ.level) i) (by simp [integralTests])
    refine (coeff_pow_le_of_quotient_bound Δ D m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2.2) hq.1 hq.2 (hf i)
      hIndexJ hValPos13).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) hxLe _
    rw [val_pow_of_mem4 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg hWeighted.le _) _)
  | eqn u' j b l =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, -, hEl⟩ := hc
    have he0 : normalizedEquationValue Δ j b l ≠ 0 := div_ne_zero hEl (pow_ne_zero _ (Y.x_ne b))
    obtain ⟨heAux3, he1⟩ := hB' (normalizedEquationValue Δ j b l) (by simp [strictTests])
    have hg := hSystem7 j b l hEl (fun i => hA' (Y.x i / Y.x b) (by simp [integralTests]))
      (fun l' => hA' (equationValue Δ j l' / equationValue Δ j l) (by simp [integralTests])) heAux3 he1
    have hg' : w (z.val (normalizedEquationValue Δ j b l)) ^ Δ.weight j ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      exact hg
    refine hFin4 fun i => ?_
    have hq := hA' (differenceQuotient Δ D m f u' (normalizedEquationValue Δ j b l ^ Δ.weight j) i) (by simp [integralTests])
    have h := coeff_pow_le_of_quotient_bound Δ D m f z w u' (normalizedEquationValue Δ j b l ^ Δ.weight j) i (pow_mem heAux3 _)
      (pow_ne_zero _ he0) hq.1 hq.2 (hf i) hIndexJ hValPos13
    rw [val_pow_of_mem4 z heAux3, map_pow] at h
    calc _ ≤ w (z.val (logJacobian4 D u')) ^ (m * Δ.level) * (w (z.val (normalizedEquationValue Δ j b l)) ^ Δ.weight j) ^ m := h
      _ ≤ w (z.val (logJacobian4 D u')) ^ (m * Δ.level) *
            (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hg' m)
            (pow_nonneg hWeighted.le _)
      _ = _ := by ring

end ArithmeticCore.ImportedLogarithmicSpecialAck.JacobianHeightComparison
