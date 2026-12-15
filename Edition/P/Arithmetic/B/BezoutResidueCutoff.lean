/- Reading edition
Uses a polynomial Bézout identity and local integrality bounds to replace a residue sum
supported at exceptional places by a weighted sum at infinity.
-/

module
public import P.Arithmetic.P.PoleSupportedTraceCoefficientFormulas
public import P.Arithmetic.L.LocalDerivativeValuationBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial
open scoped WithZero
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [hasGraphSizeBound k K] [CharP K p]

open Classical in
def exceptionalPlaceCutoff (x n g : K) : Place2 k K → K := fun P => if P.1 x ≤ 1 ∧ P.1 n = 1 then 0 else g

theorem residue_cutoff_eq_bezout_infinity {x : K} (hx : IsSeparatingElement k x) {a b n m : k[X]} (hab : a * n + b * m = 1) {g : K}
    {N : ℕ} (hN : N ≤ 3 * p) (hg : ∀ P : Place2 k K, P.1 x ≤ 1 → P.1 (g * aeval x n ^ N * aeval x m ^ p) ≤ 1) :
    residueSum k x (exceptionalPlaceCutoff x (aeval x n) g) = residueSum k x (archChart x (aeval x (a * n) ^ (3 * p) * g)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ = aeval x (a * n) ^ (3 * p) := ⟨_, rfl⟩
  rw [← hψ]
  obtain ⟨α, hα⟩ : ∃ α : Place2 k K → K, ∀ P, α P = exceptionalPlaceCutoff x (aeval x n) g P - archChart (k := k) x (ψ * g) P + ψ * g - g :=
    ⟨_, fun _ => rfl⟩
  have hab' : aeval x a * aeval x n + aeval x b * aeval x m = 1 := by simpa using congrArg (aeval x) hab
  have hfin : ∀ P : Place2 k K, P.1 x ≤ 1 → P.1 (α P) ≤ 1 := by
    intro P hP
    have hgAux2 := hg P hP
    have hn1 := valuation_aeval_le_one4 P hP n
    by_cases hn : P.1 (aeval x n) = 1
    · have h1 : aeval x (a * n) = 1 - aeval x b * aeval x m := by
        rw [map_mul]; exact eq_sub_of_add_eq hab'
      have h3 : ψ = (1 - (aeval x b * aeval x m) ^ p) ^ 3 := by
        rw [hψ, mul_comm 3 p, pow_mul, h1, sub_pow_char, one_pow]
      have e : α P = aeval x (-(b ^ p * (3 - 3 * (b * m) ^ p + (b * m) ^ p * (b * m) ^ p))) *
          (g * aeval x m ^ p) := by
        rw [hα]
        simp only [exceptionalPlaceCutoff, archChart, hP, hn, and_self, ↓reduceIte, map_neg, map_mul, map_sub, map_add, map_pow,
          map_ofNat]
        linear_combination g * h3
      have hMemSpan : P.1 (g * aeval x m ^ p) ≤ 1 := by
        simpa only [map_mul, map_pow, hn, one_pow, mul_one] using hgAux2
      rw [e, map_mul]
      exact mul_le_one' (valuation_aeval_le_one4 P hP _) hMemSpan
    · have hlt : P.1 (aeval x n) < 1 := lt_of_le_of_ne hn1 hn
      have hAN : P.1 (aeval x (a * n)) < 1 := by
        rw [map_mul, map_mul]
        calc P.1 (aeval x a) * P.1 (aeval x n) ≤ 1 * P.1 (aeval x n) :=
              mul_le_mul_left (valuation_aeval_le_one4 P hP a) _
          _ < 1 := by rwa [one_mul]
      have hCardLeM : P.1 (aeval x b * aeval x m) = 1 := by
        have : aeval x b * aeval x m = 1 - aeval x (a * n) := by rw [map_mul]; linear_combination hab'
        rw [this]
        exact Valuation.map_one_sub_of_lt _ hAN
      have hPowBound8 : aeval x n ^ (3 * p) = aeval x n ^ (3 * p - N) * aeval x n ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have key : ψ * g * (aeval x b * aeval x m) ^ p =
          aeval x (a ^ (3 * p) * n ^ (3 * p - N) * b ^ p) * (g * aeval x n ^ N * aeval x m ^ p) := by
        simp only [hψ, map_mul, map_pow, mul_pow, hPowBound8]
        ring
      have e : α P = ψ * g := by
        rw [hα]
        simp only [exceptionalPlaceCutoff, archChart, hP, hn, and_false, ↓reduceIte]
        ring
      have hWitness : P.1 (ψ * g) = P.1 (ψ * g * (aeval x b * aeval x m) ^ p) := by
        rw [map_mul P.1 (ψ * g), map_pow, hCardLeM, one_pow, mul_one]
      rw [e, hWitness, key, map_mul]
      exact mul_le_one' (valuation_aeval_le_one4 P hP _) hgAux2
  have hAlphaAux : α ∈ boundedAdeleSpace (differentialDivisor k x) := by
    intro P
    by_cases hP : P.1 x ≤ 1
    · refine (hfin P hP).trans ?_
      have h := valuation_deriv_le_of_integral hx P hP
      rwa [derivative_self hx, map_one] at h
    · have h0 : α P = 0 := by
        rw [hα]
        simp [exceptionalPlaceCutoff, archChart, hP]
      simp [h0]
  have hAlphaMem7 : α ∈ adeleSpace k K := ⟨_, hAlphaAux⟩
  have hi := pole_supported_function_mem (k := k) x (ψ * g)
  have hsplit : exceptionalPlaceCutoff x (aeval x n) g = (α + archChart (k := k) x (ψ * g) + fun _ => g) - fun _ => ψ * g := by
    funext P
    simp only [Pi.add_apply, Pi.sub_apply, hα]
    ring
  rw [hsplit, residueSum_sub hx (add_mem (add_mem hAlphaMem7 hi) (constant_mem_adeles _)) (constant_mem_adeles _),
    residueSum_add hx (add_mem hAlphaMem7 hi) (constant_mem_adeles _), residueSum_add hx hAlphaMem7 hi, residueSum_of_mem_divisorSpace hx hAlphaAux,
    residueSum_const hx, residueSum_const hx]
  ring

end ArithmeticCore.FrobeniusProjectiveFiltration
