/- Reading edition
Proves the bounded integral symbol reduction using compatibility of rational coefficient
scaling with evaluation and differentiation, constant terms of power series, and a
factorial bound.
-/

import P.Arithmetic.T.TangentHeightReductionFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.One ArithmeticCore.UniformSelection.PolyNorms

namespace BoundedIntegralSymbols

theorem aeval_eq_aeval_map_int_rat {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A) (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_eq_smul_of_map_eq_smul {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_eq_aeval_map_int_rat, h, map_smul]

theorem aeval_eq_pow_mul_of_map_eq {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f) (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aeval_eq_smul_of_map_eq_smul h, Algebra.smul_def, map_pow, map_natCast]

theorem map_pderiv_eq_smul_of_map_eq {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_zero_aeval {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem twice_factorial_le_symbol_bound (d : ℕ) : 2 * (d + 1).factorial ≤ factorialBound d := by
  unfold factorialBound
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end BoundedIntegralSymbols

open BoundedIntegralSymbols in
theorem bounded_integral_symbols : BoundedIntegralSymbols := by
  intro hS hG d
  set 𝒮 := reflectedAuxiliaryList (X : Fin d → MvPolynomial (Fin d) ℚ) with hPolynomialListDef
  have hListDegBound : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Small2 2 (factorialBound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, Small2 2 (factorialBound d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (hListDegBound.2 _ (List.get_mem _ _)).2
  choose ξ hXiMem12 hξ using hF
  refine ⟨𝒮.length, ξ, hListDegBound.1.trans (twice_factorial_le_symbol_bound d), fun i => hXiMem12 i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 hFormalAux hFormalExtra
  set a := lmulCharpolyCoeffs k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 hFormalAux ?_ ?_
  · intro cc
    obtain ⟨γ, hGammaBase, hγ⟩ := hFormalExtra cc
    refine ⟨γ, hGammaBase, ?_⟩
    intro g hg hg0
    have hGammaEq : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [hPolynomialListDef, ← hS.1, ← hGammaEq]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have haEqCoeffZero : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (hGammaBase l).1.symm
    have hAevalZero : aeval a (ξ i) = 0 := by
      rw [aeval_eq_pow_mul_of_map_eq (hξ i), haEqCoeffZero, ← coeff_zero_aeval, hg0, mul_zero]
    have h := hγ i hAevalZero
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aeval_eq_smul_of_map_eq_smul (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf hfHyp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aeval_eq_pow_mul_of_map_eq (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc hfHyp⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aeval_eq_pow_mul_of_map_eq (map_pderiv_eq_smul_of_map_eq (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', directionalLogDeriv, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end ArithmeticCore.UniformExplicitBoundsForm
