/- Reading edition
Defines elements whose logarithmic derivatives behave like powers of a coordinate at a
valuation, shows this class is closed under products and inverses, and extends it to
generated elements.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
public import P.Arithmetic.A.AlgebraicClosureBaseChange
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.Complete2

namespace LogDerivativeExtension

variable {K : Type} [Field K] [CharZero K]

def isAdapted (O : ValuationSubring K) {n : ℕ} (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (i : Fin n)
    (g : K) : Prop :=
  g ≠ 0 ∧ (∃ k : ℤ, O.valuation g = O.valuation (z i) ^ k ∧ O.valuation (z i * D i g / g - k) < 1) ∧
    ∀ j, j ≠ i → O.valuation (D j g / g) ≤ 1

variable {O : ValuationSubring K} {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem log_deriv_mul (δ : Derivation ℚ K K) {g h : K} (hg : g ≠ 0) (hh : h ≠ 0) :
    δ (g * h) / (g * h) = δ g / g + δ h / h := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_inv (δ : Derivation ℚ K K) {g : K} (hg : g ≠ 0) : δ g⁻¹ / g⁻¹ = -(δ g / g) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem zpow_eq_one_of_lt_one {a : O.ValueGroup} (h0 : 0 < a) (h1 : a < 1) {k : ℤ} (h : a ^ k = 1) :
    k = 0 := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · exact absurd h (one_lt_zpow_of_neg₀ h0 h1 hk).ne'
  · exact hk
  · exact absurd h (zpow_lt_one₀ h0 h1 hk).ne

theorem isAdapted.one2 : isAdapted O z D i 1 := by
  refine ⟨one_ne_zero, ⟨0, by simp, by simp⟩, fun j _ => by simp⟩

theorem isAdapted.mul (hz : z i ≠ 0) {g h : K} (hg : isAdapted O z D i g) (hh : isAdapted O z D i h) :
    isAdapted O z D i (g * h) := by
  obtain ⟨hg0, ⟨k, hk, hk'⟩, hGMul⟩ := hg
  obtain ⟨hhNonneg2, ⟨l, hl, hl'⟩, hCoeffSucc⟩ := hh
  have hWitness : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  refine ⟨mul_ne_zero hg0 hhNonneg2, ⟨k + l, ?_, ?_⟩, fun j hj => ?_⟩
  · rw [map_mul, hk, hl, zpow_add₀ hWitness]
  · have e : z i * D i (g * h) / (g * h) - ((k + l : ℤ) : K) =
        (z i * D i g / g - k) + (z i * D i h / h - l) := by
      rw [mul_div_assoc, log_deriv_mul _ hg0 hhNonneg2]
      push_cast
      ring
    rw [e]
    exact Valuation.map_add_lt _ hk' hl'
  · rw [log_deriv_mul _ hg0 hhNonneg2]
    exact Valuation.map_add_le _ (hGMul j hj) (hCoeffSucc j hj)

theorem isAdapted.inv2 {g : K} (hg : isAdapted O z D i g) : isAdapted O z D i g⁻¹ := by
  obtain ⟨hg0, ⟨k, hk, hk'⟩, hGMul⟩ := hg
  refine ⟨inv_ne_zero hg0, ⟨-k, ?_, ?_⟩, fun j hj => ?_⟩
  · rw [map_inv₀, hk, zpow_neg]
  · have e : z i * D i g⁻¹ / g⁻¹ - ((-k : ℤ) : K) = -(z i * D i g / g - k) := by
      rw [mul_div_assoc, log_deriv_inv _ hg0]
      push_cast
      ring
    rw [e, Valuation.map_neg]
    exact hk'
  · rw [log_deriv_inv _ hg0, Valuation.map_neg]
    exact hGMul j hj

theorem isAdapted.pow (hz : z i ≠ 0) {g : K} (hg : isAdapted O z D i g) (m : ℕ) :
    isAdapted O z D i (g ^ m) := by
  induction m with
  | zero => simpa using isAdapted.one2
  | succ m ih => rw [pow_succ]; exact ih.mul hz hg

theorem adapted_rat_cast (hQ : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (hq : q ≠ 0) : isAdapted O z D i q := by
  have hq' : (q : K) ≠ 0 := Rat.cast_ne_zero.2 hq
  have hD : ∀ j, D j (q : K) = 0 := fun j => by
    rw [← eq_ratCast (algebraMap ℚ K) q, Derivation.map_algebraMap]
  have hWitness : O.valuation (q : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hQ q)) ?_
    rw [Valuation.one_le_val_iff _ hq', ← Rat.cast_inv]
    exact (O.valuation_le_one_iff _).2 (hQ q⁻¹)
  refine ⟨hq', ⟨0, by simp [hWitness], by simp [hD]⟩, fun j _ => by simp [hD]⟩

theorem adapted_coordinate (hD : isDualDerivationBasis D z) (hz : z i ≠ 0) : isAdapted O z D i (z i) := by
  refine ⟨hz, ⟨1, by simp, ?_⟩, fun j hj => ?_⟩
  · rw [hD i i, if_pos rfl, mul_one, div_self hz]
    simp
  · rw [hD j i, if_neg hj, zero_div, map_zero]
    exact zero_le'

theorem aeval_mem (hD : isDualDerivationBasis D z) (hc : ContainsCoords O z) (q : MvPolynomial (Fin n) ℤ) :
    aeval z q ∈ O ∧ ∀ j, D j (aeval z q) ∈ O := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact ⟨by simpa using hc.1 a, fun j => by rw [Derivation.map_intCast]; exact O.zero_mem⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨add_mem hp.1 hq.1, fun j => by rw [map_add]; exact add_mem (hp.2 j) (hq.2 j)⟩
  | mul_X p k hp =>
    rw [map_mul, aeval_X]
    refine ⟨mul_mem hp.1 (hc.2 k), fun j => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j k]
    refine add_mem (mul_mem hp.1 ?_) (mul_mem (hc.2 k) (hp.2 j))
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem

theorem exists_bounded4 (q : MvPolynomial (Fin n) ℤ) : ∃ h, Bounded2 h q := by
  refine ⟨q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs, by omega, ?_⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le

theorem adapted_aeval_of_not_dvd (hD : isDualDerivationBasis D z) (hLocalCondition5 : isCoordinateDivisorial O z i)
    {q : MvPolynomial (Fin n) ℤ}
    (hq : ¬ X i ∣ q) : isAdapted O z D i (aeval z q) := by
  obtain ⟨h, hb⟩ := exists_bounded4 q
  obtain ⟨hc, hzAux2, hunit⟩ := hLocalCondition5 h
  have hu : O.valuation (aeval z q) = 1 := hunit q hb hq
  have hu0 : aeval z q ≠ 0 := fun h0 => by simp [h0] at hu
  have hmem := aeval_mem hD hc q
  refine ⟨hu0, ⟨0, by simp [hu], ?_⟩, fun j _ => ?_⟩
  · rw [Int.cast_zero, sub_zero, map_div₀, map_mul, hu, div_one]
    exact mul_lt_of_lt_of_le_one hzAux2 ((O.valuation_le_one_iff _).2 (hmem.2 i))
  · rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff _).2 (hmem.2 j)

theorem exists_factor_pow_X (i : Fin n) (d : ℕ) : ∀ p : MvPolynomial (Fin n) ℤ, p ≠ 0 → p.totalDegree ≤ d →
    ∃ (a : ℕ) (q : MvPolynomial (Fin n) ℤ), p = X i ^ a * q ∧ ¬ X i ∣ q := by
  induction d with
  | zero =>
    intro p hp hd
    refine ⟨0, p, by simp, ?_⟩
    rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := by rintro rfl; simp at hp
    rw [totalDegree_mul_of_isDomain (X_ne_zero i) hr, totalDegree_X] at hd
    omega
  | succ d ih =>
    intro p hp hd
    by_cases h : X i ∣ p
    · obtain ⟨r, rfl⟩ := h
      have hr : r ≠ 0 := by rintro rfl; simp at hp
      rw [totalDegree_mul_of_isDomain (X_ne_zero i) hr, totalDegree_X] at hd
      obtain ⟨a, q, rfl, hq⟩ := ih r hr (by omega)
      exact ⟨a + 1, q, by ring, hq⟩
    · exact ⟨0, p, by simp, h⟩

theorem exists_clear_denominators3 (p : MvPolynomial (Fin n) ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ p' : MvPolynomial (Fin n) ℤ, map (Int.castRingHom ℚ) p' = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, ?_⟩
    rw [map_C, ← C_mul, eq_intCast, mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, p₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, p₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, C (N₂ : ℤ) * p₁ + C (N₁ : ℤ) * p₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, h₁, h₂]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  | mul_X p k hp =>
    obtain ⟨N, hN, p', h⟩ := hp
    exact ⟨N, hN, p' * X k, by rw [map_mul, map_X, h, mul_assoc]⟩

theorem adapted_aeval_rat (hz : IsTranscendenceBasis ℚ z) (hD : isDualDerivationBasis D z) (hLocalCondition5 :
    isCoordinateDivisorial O z i)
    {r : MvPolynomial (Fin n) ℚ} (hr : aeval z r ≠ 0) : isAdapted O z D i (aeval z r) := by
  have hc := (hLocalCondition5 0).1
  have hzi : z i ≠ 0 := hz.1.ne_zero i
  obtain ⟨N, hN, p, hp⟩ := exists_clear_denominators3 r
  have hVal2 : aeval z p = (N : K) * aeval z r := by
    rw [← aeval_map_algebraMap ℚ, algebraMap_int_eq, hp, map_mul, aeval_C, map_natCast]
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hVal2
    exact mul_ne_zero hN' hr hVal2.symm
  obtain ⟨a, q, rfl, hq⟩ := exists_factor_pow_X i _ p hp0 le_rfl
  have e : aeval z r = ((N : ℚ) : K)⁻¹ * (z i ^ a * aeval z q) := by
    rw [map_mul, map_pow, aeval_X] at hVal2
    rw [Rat.cast_natCast, hVal2]
    field_simp
  rw [e]
  exact (adapted_rat_cast hc.1 (Nat.cast_ne_zero.2 hN)).inv2.mul hzi
    (((adapted_coordinate hD hzi).pow hzi a).mul hzi (adapted_aeval_of_not_dvd hD hLocalCondition5 hq))

theorem extends_on_generated (hz : IsTranscendenceBasis ℚ z) (hD : isDualDerivationBasis D z) (hLocalCondition5 :
    isCoordinateDivisorial O z i) {g : K}
    (hg : g ∈ gen z) :
    TensorValuationExtension.LogDerivBounded O True (z i • D i) g ∧ ∀ j, j ≠ i →
        TensorValuationExtension.LogDerivBounded O False (D j) g := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [TensorValuationExtension.LogDerivBounded]
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ z g).1 hg
  have hr : aeval z r ≠ 0 := fun h => hg0 (by rw [h, zero_div])
  have hs : aeval z s ≠ 0 := fun h => hg0 (by rw [h, div_zero])
  have hc := (hLocalCondition5 0).1
  have hzAux2 := (hLocalCondition5 0).2.1
  have hzi : z i ≠ 0 := hz.1.ne_zero i
  obtain ⟨-, ⟨k, hk, hk'⟩, hj⟩ : isAdapted O z D i (aeval z r / aeval z s) := by
    rw [div_eq_mul_inv]
    exact (adapted_aeval_rat hz hD hLocalCondition5 hr).mul hzi (adapted_aeval_rat hz hD hLocalCondition5 hs).inv2
  set g := aeval z r / aeval z s
  have hConstantsIntegral : O.valuation (k : K) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hc.1 k)
  have e : (z i • D i) g / g = (z i * D i g / g - k) + k := by
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨?_, fun _ h1 => ?_⟩, fun j hji => ⟨hj j hji, fun h => h.elim⟩⟩
  · rw [e]
    exact Valuation.map_add_le _ hk'.le hConstantsIntegral
  · rw [h1] at hk
    have h0 : 0 < O.valuation (z i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hzi)
    have hkReal := zpow_eq_one_of_lt_one h0 hzAux2 hk.symm
    subst hkReal
    rw [e]
    simpa using hk'

theorem extend_iff_algebraic_closure {O' : ValuationSubring (AlgebraicClosure K)}
    (hO : ∀ a : K, algebraMap K _ a ∈ O' ↔ a ∈ O) {δ : Derivation ℚ K K}
    {δ' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)}
    (hδ : ∀ a : K, δ' (algebraMap K _ a) = algebraMap K _ (δ a)) (s : Prop) (a : K) :
    TensorValuationExtension.LogDerivBounded O' s δ' (algebraMap K _ a) ↔ TensorValuationExtension.LogDerivBounded O s δ a := by
  have hle : ∀ b : K, O'.valuation (algebraMap K _ b) ≤ 1 ↔ O.valuation b ≤ 1 := fun b => by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, hO]
  have heq : ∀ b : K, O'.valuation (algebraMap K _ b) = 1 ↔ O.valuation b = 1 := fun b => by
    refine ⟨fun h => ?_, EffectiveDerivationBounds.HasBoundedGaussianWitness.valuation_algebraMap_eq_one6 hO⟩
    have hb : b ≠ 0 := by rintro rfl; simp at h
    refine le_antisymm ((hle b).1 h.le) ?_
    rw [Valuation.one_le_val_iff _ hb, ← hle, map_inv₀, map_inv₀, h, inv_one]
  have hlt : ∀ b : K, O'.valuation (algebraMap K _ b) < 1 ↔ O.valuation b < 1 := fun b => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle, ne_eq, ne_eq, heq]
  have h : δ' (algebraMap K _ a) / algebraMap K _ a = algebraMap K _ (δ a / a) := by rw [hδ, map_div₀]
  simp only [TensorValuationExtension.LogDerivBounded, h, hle, heq, hlt]

end LogDerivativeExtension

open LogDerivativeExtension in
theorem log_derivative_extension : LogDerivativeExtension := by
  intro halg hlift K _ _ O n z D i hz hD hLocalCondition5 x
  have hc : ContainsCoords O z := (hLocalCondition5 0).1
  obtain ⟨O', hOAux⟩ := EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_extension_valuationSubring O
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  let K₀ := (gen z).map φ
  have hQ : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, hOAux]
    exact hc.1 q
  have hx : IsAlgebraic K₀ (algebraMap K (AlgebraicClosure K) x) := by
    have : Algebra.IsAlgebraic (gen z) K := hz.isAlgebraic_field
    have hxi : IsIntegral (gen z) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    let ψ : gen z →+* K₀ := (φ.toRingHom.comp (gen z).val.toRingHom).codRestrict K₀
      fun a => (IntermediateField.mem_map _).2 ⟨a, a.2, rfl⟩
    exact (IsIntegral.map_of_comp_eq ψ (algebraMap K (AlgebraicClosure K)) (RingHom.ext fun _ => rfl)
      hxi).isAlgebraic
  have key : ∀ (s : Prop) (δ : Derivation ℚ K K), (∀ a ∈ gen z, TensorValuationExtension.LogDerivBounded O s δ a) →
      TensorValuationExtension.LogDerivBounded O s δ x := by
    intro s δ hδ
    obtain ⟨δ', hDeltaPos⟩ := hlift K δ
    obtain ⟨Ξ, hXiSpec, hbound⟩ := halg (AlgebraicClosure K) O' hQ K₀ _ hx
    rw [← extend_iff_algebraic_closure hOAux hDeltaPos]
    refine hbound s δ' fun g hg => ?_
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 (hXiSpec g hg)
    exact (extend_iff_algebraic_closure hOAux hDeltaPos s a).2 (hδ a ha)
  exact ⟨key True _ fun a ha => (extends_on_generated hz hD hLocalCondition5 ha).1,
    fun j hj => key False _ fun a ha => (extends_on_generated hz hD hLocalCondition5 ha).2 j hj⟩

end ArithmeticCore.ProofSteps
