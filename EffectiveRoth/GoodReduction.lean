import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import EffectiveRoth.Resultant
import RationalAbc.PrimeSelection

open RationalAbcReading (integerLogHeight)

/-!
# Good reduction via resultants

Reading edition of project 11, P.M85093.

Viewing a homogeneous squarefree binary form `F` of degree `d ≥ 1` with
`evalForm F 1 0 ≠ 0` as a univariate polynomial `P` via
`MvPolynomial.finSuccEquiv ℤ 1`, the resultant of `P` and `derivative P` is
supported at a single monomial `m₀` whose integer coefficient `c` agrees with
the resultant of the dehomogenized polynomial `F(X, 1)`.

Taking `D = evalForm F 1 0 * c` gives a nonzero integer of logarithmic height at
most `(2 * d) ^ 3 * (1 + Real.log (formNorm F))` (via Sylvester determinant
bounds) such that for every prime `p` not dividing `D`, `evalForm F 1 0` is
nonzero modulo `p` and `F` remains squarefree over `AlgebraicClosure (ZMod p)`.
-/

noncomputable section

namespace EffectiveRothReading

open Polynomial

section GoodReductionHelpers

-- Project 11 · P.M85093 · lines 9–14
private theorem finSuccEquiv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

-- Project 11 · P.M85093 · lines 16–23
private theorem squarefree_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {x : A} (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

-- Project 11 · P.M85093 · lines 25–61
theorem resultant_derivative_ne_zero_of_squarefree {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F))
    (ha : evalForm F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
    finSuccEquiv_map _ F
  have hsqQ : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefree_ringEquiv (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
        MvPolynomial.C ((evalForm F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, finSuccEquiv_top_coeff hF, evalForm_one_zero_eq_top_coeff hF, MvPolynomial.map_C]
    rfl
  have hdegLe :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
        (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_map, finSuccEquiv_coeff_eq_zero_of_lt hF hk, map_zero]
  have hcoeffNe :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d ≠
        0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have hdegEq :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
        (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm hdegLe (le_natDegree_of_ne_zero hcoeffNe)
  have hderivDeg :
      (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
        (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [natDegree_derivative_eq_sub_one, hdegEq]
  intro h0
  apply resultant_ne_zero_of_no_common_prime (fun h => hcoeffNe (by rw [h, coeff_zero]))
    (not_prime_dvd_derivative_of_squarefree _ hsqQ)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← hderivDeg, ← hdegEq] at this
  exact this

-- Project 11 · P.M85093 · lines 63–68
private theorem intCast_ne_zero_of_not_dvd (p : ℕ) [Fact p.Prime] {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (AlgebraicClosure (ZMod p)) c ≠ 0 := by
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
  exact hc

-- Project 11 · P.M85093 · lines 70–120
theorem squarefree_map_of_resultant_ne_zero {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hcoeff : ∀ k, d < k → P.coeff k = 0)
    (hlead : P.coeff d = MvPolynomial.C (evalForm F 1 0))
    (ha : ψ (evalForm F 1 0) ≠ 0)
    (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have hFinSucc : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [finSuccEquiv_map, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
        (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hLeadCoeff :
      (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (evalForm F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have hDegLe : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, hcoeff k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at hFinSucc hres hLeadCoeff hDegLe
  have hDerivDeg : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hDegLe 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) hDegLe hDerivDeg
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have hsq : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← hFinSucc]
    exact hx'
  obtain ⟨h, hh⟩ := hsq
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
    ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h +
        MvPolynomial.finSuccEquiv K 1 x * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣
      Polynomial.C (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have hCoeffDvd :
      (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (evalForm F 1 0)) := by
    rw [← hLeadCoeff]
    have hCDvd : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q := by
      rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hCDvd d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit hCoeffDvd ((Ne.isUnit ha).map MvPolynomial.C)
  have hUnit : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have hMapSymm := hUnit.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using hMapSymm

-- Project 11 · P.M85093 · lines 122–133
private theorem resultant_eq_det_sylvester {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem resultant_eval_one_eq_single_coeff {R : Type*} [CommRing R] {D : ℤ}
    {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k))
    (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := det_weightedHomogeneous_of_entries (sylvester P (derivative P) m n)
    (fun _ => (1 : ℤ)) _
    (sylvester_entry_weightedHomogeneous m n hP (derivative_coeff_weightedHomogeneous hP))
  rw [← resultant_eq_det_sylvester] at hW
  exact exists_unique_coeff_eval_one _ _ hW

-- Project 11 · P.M85093 · lines 135–160
private theorem abs_coeff_le_formNorm (F : MvPolynomial (Fin 2) ℤ) (μ : Fin 2 →₀ ℕ) :
    |(F.coeff μ : ℝ)| ≤ formNorm F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold formNorm
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_sylvester_entry_le (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B) (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B)
    (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤ B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem abs_resultant_le (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B) (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using abs_sylvester_entry_le f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

-- Project 11 · P.M85093 · lines 162–195
private theorem log_mul_le_of_factorial_bound {d N : ℕ} {A C L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d)
    (hA1 : 1 ≤ A) (hAL : A ≤ L) (hC1 : 1 ≤ C)
    (hC : C ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * C) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have hL1 : 1 ≤ L := hA1.trans hAL
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNLe : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have hLogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hLogD : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogD0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have hNPos : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d := (Real.log_le_sub_one_of_pos hNPos).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hNPos.le)
  have hFactPos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hLPos : (0 : ℝ) < L := by linarith
  have hDPos : (0 : ℝ) < d := by linarith
  have hLogC : Real.log C ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul hFactPos.ne' (by positivity), Real.log_pow,
      Real.log_mul hDPos.ne' hLPos.ne'] at this
    exact this
  have hLogA : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) hAL
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < C).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul hNLe (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) :=
    mul_le_mul_of_nonneg_right hNLe (by positivity)
  have hDSq : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have hDCube : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have hLin : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hLin hLogL]

-- Project 11 · P.M85093 · lines 197–243
theorem integerLogHeight_discriminant_le {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P)
    (hd : 1 ≤ d) (hhom : F.IsHomogeneous d) (ha : evalForm F 1 0 ≠ 0) (m0 : Fin 1 →₀ ℕ)
    (hm0 : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    integerLogHeight (evalForm F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (formNorm F)) := by
  have hHomog : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact finSuccEquiv_coeff_weightedHomogeneous hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 =
      resultant f (derivative f) d (d - 1) := by
    rw [← hm0, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have hNorm0 : 0 ≤ formNorm F := by
    unfold formNorm; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ formNorm F := by
    intro k
    obtain ⟨m, hm, -⟩ := exists_unique_coeff_eval_one (P.coeff k) _ (hHomog k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact abs_coeff_le_formNorm F _
  have hf0 : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, finSuccEquiv_coeff_eq_zero_of_lt hhom hk, map_zero]
  have hDerivB : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * formNorm F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ formNorm F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) hNorm0
        _ = d * formNorm F := mul_comm _ _
    · rw [hf0 (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hNorm0
  have hres := abs_resultant_le f (derivative f) d (d - 1)
    (mul_nonneg (Nat.cast_nonneg _) hNorm0)
    (fun k => (hfB k).trans (le_mul_of_one_le_left hNorm0 hd1)) hDerivB
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((evalForm F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hAL : |((evalForm F 1 0 : ℤ) : ℝ)| ≤ formNorm F := by
    rw [evalForm_one_zero_eq_top_coeff hhom]; exact abs_coeff_le_formNorm F _
  have hC1 : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold integerLogHeight
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 hC1)]
  exact log_mul_le_of_factorial_bound hd (by omega) hA1 hAL hC1 hres

-- Project 11 · P.M85093 · lines 245–256
private theorem squarefree_mod_p_of_not_dvd (p : ℕ) [Fact p.Prime] {d : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
    (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ evalForm F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) F) := by
  refine squarefree_map_of_resultant_ne_zero (K := AlgebraicClosure (ZMod p))
    (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact finSuccEquiv_coeff_eq_zero_of_lt hhom hk)
    (by rw [← hP, finSuccEquiv_top_coeff hhom, evalForm_one_zero_eq_top_coeff hhom])
    (intCast_ne_zero_of_not_dvd p hpa) ?_
  intro h
  apply intCast_ne_zero_of_not_dvd p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end GoodReductionHelpers

-- Project 11 · P.M85093 · lines 260–281
theorem good_reduction_via_resultants (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : IsSquarefreeForm d F) (ha : evalForm F 1 0 ≠ 0) :
    ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ (2 * d) ^ 3 * (1 + Real.log (formNorm F)) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
        ¬ (p : ℤ) ∣ evalForm F 1 0 ∧
        Squarefree (MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) F) := by
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have hHomog : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact finSuccEquiv_coeff_weightedHomogeneous hhom k
  have hr0 := resultant_derivative_ne_zero_of_squarefree hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, hm0, huniq⟩ := resultant_eval_one_eq_single_coeff hHomog d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨evalForm F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    integerLogHeight_discriminant_le hP hd hhom ha m0 hm0 hc, ?_⟩
  intro p _ hpD
  have hpa : ¬ (p : ℤ) ∣ evalForm F 1 0 := fun h => hpD (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => hpD (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefree_mod_p_of_not_dvd p hP hd hhom m0 hpa hpc⟩

end EffectiveRothReading
