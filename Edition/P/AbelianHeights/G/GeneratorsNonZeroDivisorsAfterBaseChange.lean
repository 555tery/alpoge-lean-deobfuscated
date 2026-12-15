/- Reading edition
Proves a nonzero generator remains a non-zero-divisor after base change of the coordinate
ring to a field where a large factorial is invertible, using relation ideals over ℚ.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat TensorProduct

private theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_X_of_one_le2 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : Bounded2 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem exists_int_multiple_of_rat_poly {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ Q : MvPolynomial σ ℤ, castPoly2 ℚ Q = (n : MvPolynomial σ ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, q.den_ne_zero, C q.num, ?_⟩
    rw [map_C, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), ← map_mul, Rat.den_mul_eq_num]
    rfl
  | add p q hp hq =>
    obtain ⟨m, hm, Q₁, h₁⟩ := hp
    obtain ⟨n, hn, Q₂, h₂⟩ := hq
    refine ⟨m * n, mul_ne_zero hm hn, (n : MvPolynomial σ ℤ) * Q₁ + (m : MvPolynomial σ ℤ) * Q₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, h₁, h₂]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, hn, Q, h⟩ := hp
    refine ⟨n, hn, Q * X i, ?_⟩
    rw [map_mul, h, map_X]
    ring

private theorem map_rat_relationIdeal_eq_ker {K ι : Type} [Field K] [CharZero K] (w : ι → K) :
    (differenceChartEquations w).map (castPoly2 ℚ) = RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) := by
  have hCastPoly : ∀ Q : MvPolynomial ι ℤ, aeval w (castPoly2 ℚ Q) = aeval w Q := fun Q => by
    rw [show castPoly2 ℚ Q = map (algebraMap ℤ ℚ) Q by rw [algebraMap_int_eq], aeval_map_algebraMap]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, RingHom.mem_ker, hCastPoly]
    exact hQ
  · intro P hP
    obtain ⟨n, hn, Q, hQ⟩ := exists_int_multiple_of_rat_poly P
    have hQMem : Q ∈ differenceChartEquations w := by
      rw [RingHom.mem_ker] at hP ⊢
      rw [← hCastPoly, hQ, map_mul, hP, mul_zero]
    have hmem : castPoly2 ℚ Q ∈ (differenceChartEquations w).map (castPoly2 ℚ) := Ideal.mem_map_of_mem _ hQMem
    rw [hQ] at hmem
    have hP' : P = C ((n : ℚ)⁻¹) * ((n : MvPolynomial ι ℚ) * P) := by
      rw [← mul_assoc, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), map_one, one_mul]
    rw [hP']
    exact Ideal.mul_mem_left _ _ hmem

private theorem map_relationIdeal_eq_span {K ι : Type} [Field K] [CharZero K] (w : ι → K) {g : ℕ}
    {f : Fin g → MvPolynomial ι ℤ} (hf : ∀ j, f j ∈ differenceChartEquations w)
    (hgen : ∀ F ∈ differenceChartEquations w, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f))
    (Λ : Type) [CommRing Λ] (hΛ : IsUnit ((g ! : ℕ) : Λ)) :
    (differenceChartEquations w).map (castPoly2 Λ) = castIdeal Λ f := by
  have hCastIdealEq : castIdeal Λ f = (Ideal.span (Set.range f)).map (castPoly2 Λ) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hCastIdealEq]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hgen F hF
    rw [Ideal.mem_comap]
    have h1 := Ideal.mem_map_of_mem (castPoly2 Λ) ha
    rw [nsmul_eq_mul, map_mul, map_natCast] at h1
    have hu : IsUnit (((g ! ^ a : ℕ)) : MvPolynomial ι Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial ι Λ), Nat.cast_pow]
      exact (hΛ.pow a).map C
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h1
  · exact Ideal.map_mono (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hf j))

theorem generator_tmul_nonZeroDivisor {G : ℕ → ℕ} (hG : Good G) (hSpanning3 : BoundedDifferenceChartEquations G)
    (hRegular47 : Regular2 G) (E : IndependentParameterField) {ι : Type} [Fintype ι] (w : ι → E.K) {s : ℕ} (hw : E.StructuralData s w) {A : Type}
    [CommRing A] (π : MvPolynomial ι ℤ →+* A) (hπ : Function.Surjective π) (hKer : RingHom.ker π = differenceChartEquations w)
    (l : ι) (hl : w l ≠ 0) (k : Type) [Field k] (hk : ((G (2 * G s))! : k) ≠ 0) :
    (1 : k) ⊗ₜ[ℤ] π (X l) ∈ nonZeroDivisors (k ⊗[ℤ] A) := by
  classical
  obtain ⟨f, hf, hgen⟩ := hSpanning3 E s ι w hw
  have hι : card ι ≤ s := hw.2.1
  have hsG : s ≤ G s :=
    calc s ≤ s + 2 := by omega
      _ ≤ (s + 2) ^ (s + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G s := hG.2 s
  have hOneLeG : 1 ≤ G s := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 s)
  have hdvd : (G s)! ∣ (G (2 * G s))! := Nat.factorial_dvd_factorial (hG.1 (by omega))
  have hFactorialUnit : IsUnit (((G (2 * G s))! : ℕ) : k) := isUnit_iff_ne_zero.2 hk
  have hunit : IsUnit (((G s)! : ℕ) : k) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hk ?_
    have := Nat.cast_dvd_cast (α := k) hdvd
    rw [h0] at this
    exact zero_dvd_iff.1 this
  have hQ : ∀ x, castPoly2 ℚ (X l) * x ∈ castIdeal ℚ f → x ∈ castIdeal ℚ f := by
    rw [← map_relationIdeal_eq_span w (fun j => (hf j).1) hgen ℚ
      (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))), map_rat_relationIdeal_eq_ker]
    intro x hx
    have hprime : (RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K)).IsPrime := RingHom.ker_isPrime _
    refine (hprime.mem_or_mem hx).resolve_left ?_
    rw [RingHom.mem_ker, map_X]
    simpa using hl
  have hPolynomialAux := hRegular47 (2 * G s) ι (Fin (G s)) f (X l) (by simp only [Fintype.card_fin]; omega)
    (fun j => bounded_mono (by omega) (hf j).2) (bounded_X_of_one_le2 (by omega) l) hQ k hFactorialUnit
  have hKer2 := map_relationIdeal_eq_span w (fun j => (hf j).1) hgen k hunit
  let intAlgMap : MvPolynomial ι ℤ →ₐ[ℤ] A := π.toIntAlgHom
  let Ψ : k ⊗[ℤ] MvPolynomial ι ℤ →ₐ[ℤ] k ⊗[ℤ] A := Algebra.TensorProduct.map (AlgHom.id ℤ k) intAlgMap
  let e := algebraTensorAlgEquiv (σ := ι) ℤ k
  let Φ : MvPolynomial ι k →+* k ⊗[ℤ] A := (Ψ : k ⊗[ℤ] MvPolynomial ι ℤ →+* k ⊗[ℤ] A).comp
    (e.symm : MvPolynomial ι k →+* k ⊗[ℤ] MvPolynomial ι ℤ)
  have hCastPoly : ∀ p : MvPolynomial ι ℤ, castPoly2 k p = map (algebraMap ℤ k) p := fun p => by
    rw [algebraMap_int_eq]
  have hΦ : ∀ p, Φ (castPoly2 k p) = 1 ⊗ₜ[ℤ] π p := fun p => by
    simp [Φ, Ψ, e, hCastPoly, intAlgMap]
    rfl
  have hΨ : Function.Surjective Ψ := LinearMap.lTensor_surjective k (g := intAlgMap.toLinearMap) hπ
  have hsurj : Function.Surjective Φ := hΨ.comp e.symm.surjective
  have hKerPhi : RingHom.ker Φ = castIdeal k f := by
    rw [← hKer2, ← hKer]
    apply le_antisymm
    · intro y hy
      have h1 : e.symm y ∈ RingHom.ker Ψ := hy
      rw [Algebra.TensorProduct.lTensor_ker (A := k) (g := intAlgMap) hπ] at h1
      have h2 := Ideal.mem_map_of_mem (e : k ⊗[ℤ] MvPolynomial ι ℤ →+* MvPolynomial ι k) h1
      rw [AlgHom.coe_ideal_map, Ideal.map_map] at h2
      have h3 : (e : k ⊗[ℤ] MvPolynomial ι ℤ →+* MvPolynomial ι k).comp
          (Algebra.TensorProduct.includeRight : MvPolynomial ι ℤ →ₐ[ℤ] k ⊗[ℤ] MvPolynomial ι ℤ) = castPoly2 k := by
        ext p <;> simp [e, hCastPoly]
      have hKerIntAlg : RingHom.ker intAlgMap = RingHom.ker π := Ideal.ext fun _ => Iff.rfl
      rw [h3, hKerIntAlg] at h2
      simpa using h2
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, hΦ, RingHom.mem_ker.1 hp, TensorProduct.tmul_zero]
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨y, rfl⟩ := hsurj z
  have hy : y * castPoly2 k (X l) ∈ RingHom.ker Φ := by
    rw [RingHom.mem_ker, map_mul, hΦ]
    exact hz
  rw [hKerPhi, mul_comm] at hy
  have := hPolynomialAux y hy
  rw [← hKerPhi, RingHom.mem_ker] at this
  exact this

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
