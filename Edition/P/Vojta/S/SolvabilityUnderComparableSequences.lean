/- Reading edition
Proves solvability transfers between sequences with the same integer polynomial relations,
yields algebraic solutions, and shows prepending transcendental elements preserves this
relation equivalence via univariate coefficient expansions.
-/

import P.Vojta.A.AlgebraicTransferOfInterleavedSolutions
noncomputable section
namespace ArithmeticCore.Vojta
namespace ComplexShadow
open MvPolynomial V.SchemeSetting2 SearchHeights2

theorem solvable_of_mutuallyComparable (E : List SearchProcedure2) (x x' : ℕ → ℂ) (h : MutuallyComparable x x')
    (hs : HasAuxiliarySolution E x) : HasAuxiliarySolution E x' := by
  obtain ⟨y, hy⟩ := hs
  let f : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x).toRingHom
  let f' : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x').toRingHom
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ₁ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ := RingHom.kerLift f
  have hφ₁ : Function.Injective φ₁ := RingHom.kerLift_injective f
  let φ₂ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ :=
    Ideal.Quotient.lift (RingHom.ker f) f' fun a ha => (h a).mp ha
  have hφ₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mpr hd)
  let ι₁ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₁
  let ι₂ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₂
  let a : ℕ → FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) := fun j =>
    algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X j))
  have e₁ : ∀ j, ι₁ (a j) = x j := fun j => by
    simp only [ι₁, a, IsFractionRing.lift_algebraMap, φ₁, RingHom.kerLift_mk, f]; simp
  have e₂ : ∀ j, ι₂ (a j) = x' j := fun j => by
    simp only [ι₂, a, IsFractionRing.lift_algebraMap, φ₂, Ideal.Quotient.lift_mk, f']; simp
  obtain ⟨y', hy', -⟩ := transfer ι₁ ι₂ a E y (by simpa only [e₁, mix_rows_eq_interleave2] using hy)
  exact ⟨y', by simpa only [e₂, mix_rows_eq_interleave2] using hy'⟩

theorem exists_algebraic_solution (E : List SearchProcedure2) (x : ℕ → ℂ) (hs : HasAuxiliarySolution E x) : ∃ y,
    (∀ c ∈ E, c.val (interleave6 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i) := by
  obtain ⟨y, hy⟩ := hs
  let a : ℕ → IntermediateField.adjoin ℚ (Set.range x) := fun j =>
    ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have e : ∀ j, algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ (a j) = x j := fun _ => rfl
  obtain ⟨y', hy', halg⟩ := transfer (algebraMap _ ℂ) (algebraMap _ ℂ) a E y
    (by simpa only [e, mix_rows_eq_interleave2] using hy)
  refine ⟨y', by simpa only [e, mix_rows_eq_interleave2] using hy', fun i => ?_⟩
  obtain ⟨p, hp, hp0⟩ := halg i
  exact ⟨p, hp, by rwa [Polynomial.aeval_def]⟩

def predOption : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

def asPolynomialInFirstVariable (p : MvPolynomial ℕ ℤ) : Polynomial (MvPolynomial ℕ ℤ) := optionEquivLeft ℤ ℕ (rename predOption p)

theorem eval_as_polynomial_in_first_variable {S : Type} [CommRing S] (t : S) (x : ℕ → S) (p : MvPolynomial ℕ ℤ) :
    (asPolynomialInFirstVariable p).eval₂ (aeval (R := ℤ) x).toRingHom t = aeval (prepend t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [asPolynomialInFirstVariable, rename_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [asPolynomialInFirstVariable] at *; rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    simp only [asPolynomialInFirstVariable] at *
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, rename_X]
    cases n with
    | zero => simp [predOption, optionEquivLeft_X_none, prepend]
    | succ n => simp [predOption, optionEquivLeft_X_some, prepend]

def adjoinGenerator2 (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem coe_aeval_adjoinPoint (x : ℕ → ℂ) (r : MvPolynomial ℕ ℤ) : ((aeval (adjoinGenerator2 x) r :
    IntermediateField.adjoin ℚ (Set.range x)) : ℂ) = aeval x r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, IntermediateField.coe_mul, hp, aeval_X, adjoinGenerator2]

theorem aeval_map_asUnivariate (x : ℕ → ℂ) (t : ℂ) (p : MvPolynomial ℕ ℤ) :
    Polynomial.aeval t ((asPolynomialInFirstVariable p).map (aeval (R := ℤ) (adjoinGenerator2 x)).toRingHom) = aeval (prepend t x) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← eval_as_polynomial_in_first_variable]
  congr 1
  ext r <;> simp [adjoinGenerator2]

theorem aeval_prepend_eq_zero_iff_coeff_eq_zero (x : ℕ → ℂ) (t : ℂ) (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (p : MvPolynomial ℕ ℤ) : aeval (prepend t x) p = 0 ↔ ∀ k, aeval x ((asPolynomialInFirstVariable p).coeff k) = 0 := by
  rw [← aeval_map_asUnivariate]
  constructor
  · intro h k
    have h0 := transcendental_iff.mp ht _ h
    have h1 := congrArg (fun q => ((q.coeff k : IntermediateField.adjoin ℚ (Set.range x)) : ℂ)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_aeval_adjoinPoint,
      ZeroMemClass.coe_zero] at h1
    exact h1
  · intro h
    have h0 : (asPolynomialInFirstVariable p).map (aeval (R := ℤ) (adjoinGenerator2 x)).toRingHom = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_aeval_adjoinPoint, ZeroMemClass.coe_zero]
      exact h k
    rw [h0, map_zero]

theorem mutuallyComparable_prepend_transcendental (x x' : ℕ → ℂ) (t t' : ℂ) (h : MutuallyComparable x x')
    (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (ht' : Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t') : MutuallyComparable (prepend t x) (prepend t' x') := by
  intro p
  rw [aeval_prepend_eq_zero_iff_coeff_eq_zero x t ht, aeval_prepend_eq_zero_iff_coeff_eq_zero x' t' ht']
  exact forall_congr' fun k => h _

end ComplexShadow
end ArithmeticCore.Vojta
