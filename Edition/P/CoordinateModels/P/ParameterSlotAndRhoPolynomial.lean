/- Reading edition
Introduces a parameter coordinate and the binomial ρ, a power of it minus the last-slot
variable, showing ρ has exact weight one, is fixed by integer translations, and that
parameter powers divide embedded polynomials.
-/

module
public import P.CoordinateModels.S.SevenSlotEmbeddingControl

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def parameterSlot : CoordIndex (sevenSlotDepth (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def rho2 : CoordPolynomial K (sevenSlotDepth (m + 1)) := X (parameterSlot m) ^ p ^ m - X (lastSlotCoordinate (m + 1))

theorem pow_mul_coordWeight_parameter : ((p ^ m : ℕ) : ℝ) * coordWeight p (parameterSlot m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : coordWeight p (parameterSlot m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem coordWeight_lastSlot : coordWeight p (lastSlotCoordinate (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : coordWeight p (lastSlotCoordinate (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem rho_mem_exactWeight_one {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6 : ω 6 = 1) : rho2 p K m ∈ exactWeight p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (parameterSlot m) (p ^ m)
    rwa [show ω (parameterSlot m).1.1 = 1 from h4, one_mul, pow_mul_coordWeight_parameter] at this
  · have := X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (lastSlotCoordinate (m + 1)) 1
    rwa [show ω (lastSlotCoordinate (m + 1)).1.1 = 1 from h6, coordWeight_lastSlot, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem lastSlot_pow_mem_exactWeight {ω : Fin 7 → ℝ} (h6 : ω 6 = 1) (k : ℕ) :
    (X (lastSlotCoordinate (m + 1)) ^ k : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K ω k := by
  have := X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (lastSlotCoordinate (m + 1)) k
  rwa [show ω (lastSlotCoordinate (m + 1)).1.1 = 1 from h6, coordWeight_lastSlot, mul_one, mul_one] at this

theorem translateWitt_X_zeroDigit {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : CoordIndex dep) (h : w.1.2 = 0) :
    translateWitt dep K (integerWittPoint p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (wittVariables p dep K w.1.1).coeff w.1.2 = X w := by rw [← ev_X (K := K), ev_witt_variables]
  rw [translateWitt, ev_X, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, CoordinateFamily.map,
      WittVector.map_coeff, integerWittPoint_coeff_zero]

theorem translateWitt_rho [CharP K p] (z : Fin 3 → ℤ) : translateWitt _ K (integerWittPoint p K (sig v e z))
    (rho2 p K m) = rho2 p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : translateWitt _ K (integerWittPoint p K (sig v e z)) (X (parameterSlot m)) = C (z 1 :
      K) + X (parameterSlot m) := translateWitt_X_zeroDigit (sig v e z) _ rfl
  have h6 : translateWitt _ K (integerWittPoint p K (sig v e z)) (X (lastSlotCoordinate (m + 1))) = C (z 1 :
      K) + X (lastSlotCoordinate (m + 1)) :=
    translateWitt_X_zeroDigit (sig v e z) _ rfl
  rw [rho2, map_sub, map_pow, h4, h6, add_pow_char_pow, ← map_pow, hz]
  ring

theorem rho_pow_mem_translatedAbove [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    rho2 p K m ^ i ∈ translatedWeightAbove _ K (integerWittPoint p K (sig v e z)) (indicatorWeight2 one2) θ := by
  show translateWitt _ K (integerWittPoint p K (sig v e z)) (rho2 p K m ^ i) ∈ weightAbove p _ K (indicatorWeight2 one2) θ
  rw [map_pow, translateWitt_rho]
  have h := rho_mem_exactWeight_one (p := p) (K := K) (m := m) (ω := indicatorWeight2 one2) (by simp [indicatorWeight2,
      one2]) (by simp [indicatorWeight2, one2])
  exact mem_weightAbove_of_atLeast (mem_weightAtLeast_of_exact (weightedHomog_pow_mem h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : CoordPolynomial K (sevenSlotDepth (m + 1))}
    (hB : X (parameterSlot m) ^ (p ^ m * k) * B ∈ truncatedSpace p _ K N) :
    X (parameterSlot m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, translatedWeightAbove _ K (integerWittPoint p K
        (sig v e z)) (indicatorWeight2 one2) θ) ⊓ truncatedSpace p _ K N) ⊔
      (weightAbove p _ K (indicatorWeight2 {6}) g ⊓ truncatedSpace p _ K N) := by
  have hB' : B ∈ weightBelow p _ K 1 (N - k) := by
    have := mem_weightBelow_of_X_pow_mul hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, pow_mul_coordWeight_parameter, one_mul] at this
  have hx : (X (parameterSlot m) ^ p ^ m : CoordPolynomial K (sevenSlotDepth (m + 1))) =
      rho2 p K m + X (lastSlotCoordinate (m + 1)) := by rw [rho2, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : rho2 p K m ^ i * X (lastSlotCoordinate (m + 1)) ^ (k - i) * B ∈ truncatedSpace p _ K N := by
    have h := weightedHomog_mul_mem (weightedHomog_pow_mem (rho_mem_exactWeight_one (p := p) (K := K) (m :=
        m) (ω := 1) rfl rfl) i) (lastSlot_pow_mem_exactWeight rfl (k - i))
    convert mul_mem_weight_lt_of_le_lt (exactWeight_implies_upper_bound h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mul_mem_vanishing_space (indicatorWeight_nonneg _) (rho_pow_mem_translatedAbove v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (rho2 p K m ^ i), mul_assoc]
    refine mul_mem_weightAbove (indicatorWeight_nonneg _) (mem_weightAbove_of_atLeast (mem_weightAtLeast_of_exact
        (lastSlot_pow_mem_exactWeight (by simp [indicatorWeight2]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem embed_X_parameter : coordLevel K m v (X (parameterCoord m)) = X (parameterSlot m) := rename_X _ _

theorem parameter_pow_dvd_embed {A : CoordPolynomial K (constantDepth 3 (m + 1))} {s : ℝ} (hA : A ∈ supportLowerBound p K m s) :
    X (parameterSlot m) ^ (p ^ m * ⌊s⌋₊) ∣ coordLevel K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← embed_X_parameter v, ← map_pow]
  refine map_dvd _ (exists_X_pow_mul_of_support_le fun a ha => ?_)
  have h1 : s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
