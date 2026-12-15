/- Reading edition
Defines certificate codes with integrality and strictness test sets, shows codes without
base point are integer codes, and deduces integrality of normalized frame coordinates when
all tests succeed.
-/

import P.Arithmetic.H.HeightBoundReductionChain
import P.Arithmetic.P.PartialHomomorphismValueRules
import P.Arithmetic.F.FinitePlaceNormEstimates
import P.Arithmetic.E.ExceptionalPlacesForEquationRatios

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

inductive LocalConditionIndex (K L : Type) (n M c s : ℕ) where
  | unit (u : Fin n → L)
  | small (u : Fin n → L) (x : K)
  | eqn (u : Fin n → L) (x : K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | integer (n : ℕ)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y) (P : StatementData.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

abbrev LocalCondition : Type := LocalConditionIndex K P.K P.n Y.M Δ.count Δ.size

def evalEquation (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def differenceQuotient (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) : K := (f i / ι (P.logJacobian2 u) ^ m) ^ Δ.level / y ^ m

def eventual_base_mem : LocalCondition Δ P → Option (Fin P.n → P.K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ _ => some u
  | .integer _ => none

def IsStandard : LocalCondition Δ P → Prop
  | .unit u => P.logJacobian2 u ≠ 0
  | .small u x => P.logJacobian2 u ≠ 0 ∧ x ≠ 0
  | .eqn u x j _ l => P.logJacobian2 u ≠ 0 ∧ x ≠ 0 ∧ evalEquation Δ j l ≠ 0
  | .integer _ => True

open Classical in
def integralElements : LocalCondition Δ P → Finset K
  | .unit u => Finset.univ.image (differenceQuotient Δ P ι m f u 1) ∪ Finset.univ.image (fun i => ι (u i)) ∪
      Finset.univ.image (fun i => (ι (u i))⁻¹)
  | .small u x => Finset.univ.image (differenceQuotient Δ P ι m f u (x ^ Δ.level))
  | .eqn u x j b l => Finset.univ.image (differenceQuotient Δ P ι m f u (x ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪
      {x * Y.x b ^ Δ.deg j / evalEquation Δ j l, evalEquation Δ j l / (x * Y.x b ^ Δ.deg j)} ∪
      Finset.univ.image (fun l' => evalEquation Δ j l' / evalEquation Δ j l)
  | .integer _ => ∅

open Classical in
def smallElements : LocalCondition Δ P → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ x _ _ _ => {x}
  | .integer n => {((n + 2 : ℕ) : K)}

open Classical in
def standardIntegralElements (c : LocalCondition Δ P) : Finset K := if IsStandard Δ P c then integralElements Δ P ι m f c else ∅

open Classical in
def standardSmallElements (c : LocalCondition Δ P) : Finset K := if IsStandard Δ P c then smallElements Δ P c else {1}

theorem log_jacobian_ne_zero_of_standard {c : LocalCondition Δ P} {u : Fin P.n → P.K} (hc : IsStandard Δ P c)
    (hu : eventual_base_mem Δ P c = some u) : P.logJacobian2 u ≠ 0 := by
  cases c <;> simp only [eventual_base_mem, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [IsStandard] at hc <;> first | exact hc | exact hc.1

theorem eq_integer_of_base_none {c : LocalCondition Δ P} (hc : eventual_base_mem Δ P c = none) : ∃ n, c = .integer n := by
  cases c <;> simp only [eventual_base_mem, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem mem_of_pow_mem2 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem mem_of_pow_div_pow_mem {O : ValuationSubring K} {a y : K} {e m : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ m ∈ O) : a ∈ O := by
  refine mem_of_pow_mem2 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero m hy0)]
  exact mul_mem h (pow_mem hy m)

theorem div_log_jacobian_pow_mem {O : ValuationSubring K} {c : LocalCondition Δ P} {u : Fin P.n → P.K} (hc : IsStandard Δ P c)
    (hu : eventual_base_mem Δ P c = some u) (hA : ∀ a ∈ standardIntegralElements Δ P ι m f c, a ∈ O)
    (hB : ∀ b ∈ standardSmallElements Δ P c, O.valuation b < 1) (i : Fin (p + 1)) : f i / ι (P.logJacobian2 u) ^ m ∈ O := by
  have hA' : ∀ a ∈ integralElements Δ P ι m f c, a ∈ O := by simpa only [standardIntegralElements, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ smallElements Δ P c, O.valuation b < 1 := by simpa only [standardSmallElements, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have hq := hA' (differenceQuotient Δ P ι m f u' 1 i) (by simp [integralElements])
    exact mem_of_pow_div_pow_mem Δ.levelPos (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [smallElements])).le
    have hq := hA' (differenceQuotient Δ P ι m f u' (x ^ Δ.level) i) (by simp [integralElements])
    exact mem_of_pow_div_pow_mem Δ.levelPos (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' x j b l =>
    simp only [eventual_base_mem, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.1
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [smallElements])).le
    have hq := hA' (differenceQuotient Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [integralElements])
    exact mem_of_pow_div_pow_mem Δ.levelPos (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | integer n => simp [eventual_base_mem] at hu

theorem height_bound_of_level_downward_closed [NumberField k] (hLocalIntegrality : LocalLogJacobianIntegrality) {τ : Fin p → K} (hIndepPowers : Δ.HasIndependentRegularPowers m τ f)
    {h : P.n = p} {τ₀ : Fin P.n → P.K} {f₀ : Fin (p + 1) → P.K} (hbase : IsExplicitPairDescent (k := k) τ f P ι h τ₀ f₀)
    (O : ValuationSubring K) : ∃ c : LocalCondition Δ P, IsStandard Δ P c ∧ (∀ a ∈ standardIntegralElements Δ P ι m f c, a ∈ O) ∧
      ∀ b ∈ standardSmallElements Δ P c, O.valuation b < 1 := by
  classical
  rcases nat_valuation_lt_one_or_base_integral (k := k) O with ⟨n, hn⟩ | hk
  · refine ⟨.integer n, trivial, ?_, ?_⟩
    · simp [standardIntegralElements, IsStandard, integralElements]
    · simpa [standardSmallElements, IsStandard, smallElements] using hn
  obtain ⟨u, y, hBound, hy0, hq, hYSpec⟩ := hLocalIntegrality k K Y Δ p m τ f P ι h τ₀ f₀ hIndepPowers hbase O hk
  rcases hYSpec with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, hWitness, hmax⟩, rfl⟩⟩
  · have hV : IsStandard Δ P (.unit u) := hBound
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [standardIntegralElements, hV, ↓reduceIte, integralElements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [standardSmallElements, hV, smallElements]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.levelPos.ne')
    have hV : IsStandard Δ P (.small u x) := ⟨hBound, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [standardIntegralElements, hV, ↓reduceIte, integralElements, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [standardSmallElements, hV, smallElements] using hx
  · have hxb : Y.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (Y.x_ne b)
    have hv' : O.valuation x = O.valuation (evalEquation Δ j l / Y.x b ^ Δ.deg j) := hWitness
    have hE : evalEquation Δ j l ≠ 0 := by
      intro hE
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hValNeZero : O.valuation (evalEquation Δ j l / Y.x b ^ Δ.deg j) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero hE hxb)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv'
      exact hValNeZero hv'.symm
    have hV : IsStandard Δ P (.eqn u x j b l) := ⟨hBound, hx0, hE⟩
    have hunit : O.valuation (x * Y.x b ^ Δ.deg j / evalEquation Δ j l) = 1 := by
      rw [show x * Y.x b ^ Δ.deg j / evalEquation Δ j l = x / (evalEquation Δ j l / Y.x b ^ Δ.deg j) by
        field_simp, map_div₀, hv', div_self hValNeZero]
    refine ⟨.eqn u x j b l, hV, ?_, ?_⟩
    · simp only [standardIntegralElements, hV, ↓reduceIte, integralElements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro a (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨l', rfl⟩)
      · exact hq i
      · exact hb i
      · exact (O.valuation_le_one_iff _).mp hunit.le
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [← inv_div, map_inv₀, hunit, inv_one]
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simpa [standardSmallElements, hV, smallElements] using hx

end ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound
