/- Reading edition
Proves by induction that a Wronskian vanishes exactly when the underlying family admits a
nontrivial linear relation with coefficients annihilated by the derivation.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

namespace ArithmeticCore.Deduction2.RationalValues2

namespace WronskianCriterion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K)

def derivativeLinearCombination {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) : K :=
  ∑ i, c i * D^[j] (φ i)

theorem wronskian_mulVec_apply {n : ℕ} (φ : Fin n → K) (c : Fin n → K) (j : Fin n) :
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).mulVec c j = derivativeLinearCombination D φ j c := by
  simp [Matrix.mulVec, dotProduct, derivativeLinearCombination, mul_comm]

theorem deriv_genericLinearForm {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) :
    D (derivativeLinearCombination D φ j c) =
      derivativeLinearCombination D φ j (fun i => D (c i)) + derivativeLinearCombination D φ (j + 1) c := by
  simp only [derivativeLinearCombination, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply']
  ring

theorem genericLinearForm_mul_coeff {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (a : K) (c : ι → K) :
    derivativeLinearCombination D φ j (fun i => a * c i) = a * derivativeLinearCombination D φ j c := by
  simp only [derivativeLinearCombination, Finset.mul_sum, mul_assoc]

theorem genericLinearForm_fin_succ {n : ℕ} (φ : Fin (n + 1) → K) (j : ℕ) (c : Fin (n + 1) → K) :
    derivativeLinearCombination D φ j c =
      derivativeLinearCombination D (fun i : Fin n => φ i.castSucc) j (fun i => c i.castSucc) +
      c (Fin.last n) * D^[j] (φ (Fin.last n)) := by
  simp only [derivativeLinearCombination, Fin.sum_univ_castSucc]

theorem genericLinearForm_eq_zero_of_relation {ι : Type} [Fintype ι] (φ : ι → K) (c : ι → K)
    (hc : ∀ i, D (c i) = 0)
    (h : ∑ i, c i * φ i = 0) (j : ℕ) : derivativeLinearCombination D φ j c = 0 := by
  induction j with
  | zero => simpa [derivativeLinearCombination] using h
  | succ j ih =>
    have := deriv_genericLinearForm D φ j c
    simp only [hc, ih, map_zero] at this
    simpa [derivativeLinearCombination] using this.symm

theorem exists_constant_relation_of_det_zero : ∀ (n : ℕ) (φ : Fin n → K),
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det = 0 →
      ∃ c : Fin n → K, (∀ i, D (c i) = 0) ∧ ∑ i, c i * φ i = 0 ∧ c ≠ 0
  | 0, φ, h => by simp [Matrix.det_isEmpty] at h
  | n + 1, φ, h => by
    set ψ : Fin n → K := fun i => φ i.castSucc
    by_cases hψ : (Matrix.of fun j i : Fin n => D^[j] (ψ i)).det = 0
    · obtain ⟨c, hc, hsum, hNonzero⟩ := exists_constant_relation_of_det_zero n ψ hψ
      refine ⟨Fin.snoc c 0, fun i => ?_, ?_, fun h0 => hNonzero (funext fun i => ?_)⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · simpa [Fin.sum_univ_castSucc, ψ] using hsum
      · simpa using congr_fun h0 i.castSucc
    ·
      have key : ∀ d : Fin (n + 1) → K, d (Fin.last n) = 0 →
          (∀ j < n, derivativeLinearCombination D φ j d = 0) → d = 0 := by
        intro d hl hd
        have hz : (fun i => d (Fin.castSucc i)) = 0 := by
          refine Matrix.eq_zero_of_mulVec_eq_zero hψ (funext fun j => ?_)
          rw [wronskian_mulVec_apply D]
          simpa [genericLinearForm_fin_succ, hl] using hd j j.2
        funext i
        refine Fin.lastCases hl (fun i => ?_) i
        simpa using congr_fun hz i
      obtain ⟨v, hNz2, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      have hv' : ∀ j < n + 1, derivativeLinearCombination D φ j v = 0 := fun j hj => by
        have := congr_fun hWitness ⟨j, hj⟩
        rwa [wronskian_mulVec_apply D] at this
      have hlast : v (Fin.last n) ≠ 0 := fun hl =>
        hNz2 (key v hl fun j hj => hv' j (Nat.lt_succ_of_lt hj))
      set c : Fin (n + 1) → K := fun i => (v (Fin.last n))⁻¹ * v i with hcEq
      have hc1 : c (Fin.last n) = 1 := inv_mul_cancel₀ hlast
      have hc' : ∀ j < n + 1, derivativeLinearCombination D φ j c = 0 := fun j hj => by
        rw [hcEq, genericLinearForm_mul_coeff, hv' j hj, mul_zero]
      have hdc : (fun i => D (c i)) = 0 := by
        refine key _ (by simp [hc1]) fun j hj => ?_
        have := deriv_genericLinearForm D φ j c
        rw [hc' j (Nat.lt_succ_of_lt hj), hc' (j + 1) (Nat.succ_lt_succ hj), map_zero] at this
        simpa using this.symm
      refine ⟨c, fun i => congr_fun hdc i, by simpa [derivativeLinearCombination] using hc' 0 n.succ_pos,
        fun h0 => ?_⟩
      simp [h0] at hc1

end WronskianCriterion

open WronskianCriterion in
theorem wronskian_criterion3 : WronskianCriterion := by
  intro K _ _ D n φ
  constructor
  · intro h hDetAux4
    obtain ⟨c, hc, hsum, hNonzero⟩ := exists_constant_relation_of_det_zero D n φ hDetAux4
    exact hNonzero (h c hc hsum)
  · intro hDetAux4 c hc hsum
    refine Matrix.eq_zero_of_mulVec_eq_zero hDetAux4 (funext fun j => ?_)
    rw [wronskian_mulVec_apply D]
    exact genericLinearForm_eq_zero_of_relation D φ c hc hsum j

end ArithmeticCore.Deduction2.RationalValues2
