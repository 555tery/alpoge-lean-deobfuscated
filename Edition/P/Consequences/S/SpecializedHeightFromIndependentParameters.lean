/- Reading edition
Uses polynomial relations over algebraically independent parameters to bound specialized
coordinate height by an affine function of the specialized parameter height.
-/

module
public import P.Vojta.D.DerivationDimensionBoundsIndependence
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds
public import P.Vojta.S.SpecializationAndDeterminantBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LogJacobianHeightBound2
open NumberField Height MvPolynomial StatementData ArithmeticCore.V AdmissibleAbsValues

theorem val_ne_zero_and_val_inv {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A) (hi : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := z.mem_and_val_mul hy hi
  rw [mul_inv_cancel₀ h0, z.val_one2] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

theorem val_ratCast_of_mem {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : RationalPoint2 K F) (a : ℚ)
    (ha : (a : K) ∈ z.A) : z.val (a : K) = a := by
  have h1 : (a.den : K) * (a : K) = (a.num : K) := by exact_mod_cast Rat.den_mul_eq_num a
  have h2 := z.mem_and_val_mul (natCast_mem z.A a.den) ha
  rw [h1, z.val_intCast2, z.val_natCast2] at h2
  have hd : (a.den : F) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
  rw [show (a : F) = a.num / a.den from Rat.cast_def a, h2, mul_div_cancel_left₀ _ hd]

theorem mem_and_val_aeval_rat {K F σ : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : RationalPoint2 K F)
    (hq : ∀ a : ℚ, (a : K) ∈ z.A) (x : σ → K) (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℚ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_ratCast (algebraMap ℚ K) a, eq_ratCast (algebraMap ℚ F) a]
    exact ⟨hq a, val_ratCast_of_mem z a (hq a)⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.mem_and_val_add hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.mem_and_val_mul hp.1 (hx i), hp.2]⟩

theorem is_algebraic_of_independent_family (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (y : P.K) : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y := by
  by_contra h
  have h' : AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim y ρ) :=
    AlgebraicIndependent.option_iff.2 ⟨hρ, h⟩
  exact Northcott3.not_alg_indep_of_derivation_basis P.shiftDerivation _
    (h'.comp (finSuccEquiv P.n) (finSuccEquiv P.n).injective)

theorem exists_polynomial_coeff_relation {K : Type} [Field K] [CharZero K] {n : ℕ} (ρ : Fin n → K) {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ), aeval ρ (Q (Fin.last L)) ≠ 0 ∧
      ∑ l, aeval ρ (Q l) * y ^ (l : ℕ) = 0 := by
  obtain ⟨p, hp0, hp⟩ := hy
  have hQ : ∀ l, ∃ Q : MvPolynomial (Fin n) ℚ, aeval ρ Q = (p.coeff l : K) := fun l => by
    have h : (p.coeff l : K) ∈ (aeval (R := ℚ) ρ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff l).2
    exact (AlgHom.mem_range _).1 h
  choose Q hQ using hQ
  refine ⟨p.natDegree, fun l => Q l, ?_, ?_⟩
  · rw [hQ, Fin.val_last, Polynomial.coeff_natDegree]
    exact fun h => Polynomial.leadingCoeff_ne_zero.2 hp0 (Subtype.ext h)
  · simp only [hQ]
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [Fin.sum_univ_eq_sum_range (fun l => (p.coeff l : K) * y ^ l)]
    simpa [Algebra.smul_def] using hp

theorem exists_specialised_height_bound (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (F : Type) [Field F] [NumberField F] :
    ∃ (G : Finset P.K) (E C : ℝ), 0 ≤ E ∧ ∀ z : RationalPoint2 P.K F, (∀ g ∈ G, g ∈ z.A) →
      (∀ a : ℚ, (a : P.K) ∈ z.A) → (∀ i, ρ i ∈ z.A) →
        logHeight (fun b => z.val (P.x b)) ≤
          E * logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) + C := by
  classical
  have hrel := fun b => exists_polynomial_coeff_relation ρ (is_algebraic_of_independent_family P hρ (P.x b))
  choose L Q hlead hsum using hrel
  have hHeight := fun b => Northcott3.exists_logHeight_aeval_linear_bound (K := F) (Q b)
  choose e C hC using hHeight
  refine ⟨Finset.univ.image (fun b => P.x b) ∪
      Finset.univ.image (fun b => (aeval ρ (Q b (Fin.last (L b))))⁻¹), ∑ b, (e b : ℝ),
    ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b),
    Finset.sum_nonneg fun b _ => Nat.cast_nonneg _, fun z hG hq hRhoBound17 => ?_⟩
  set w : Fin P.n → F := fun i => z.val (ρ i)
  have hx : ∀ b, P.x b ∈ z.A := fun b => hG _ (by simp)
  have hQAux2 := fun b l => mem_and_val_aeval_rat z hq ρ hRhoBound17 (Q b l)
  have hRoot5 : ∀ b, logHeight₁ (z.val (P.x b)) ≤
      Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
        (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b) := fun b => by
    have hinv := hG (aeval ρ (Q b (Fin.last (L b))))⁻¹ (by simp)
    have hlv : aeval w (Q b (Fin.last (L b))) ≠ 0 := by
      rw [← (hQAux2 b _).2]
      exact (val_ne_zero_and_val_inv z (hQAux2 b _).1 hinv (hlead b)).1
    have hrel : ∑ l, aeval w (Q b l) * z.val (P.x b) ^ (l : ℕ) = 0 := by
      have h := congrArg z.val (hsum b)
      have hs := ArithmeticResults.GeneratedCotangent2.Vojta.EvaluationTupleBounds.sum_mem_and_val_sum3 z Finset.univ (fun l => aeval ρ (Q b l) * P.x b ^ (l : ℕ))
        fun l => mul_mem (hQAux2 b l).1 (pow_mem (hx b) _)
      rw [z.val_zero2, hs.2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [z.mem_and_val_mul (hQAux2 b l).1 (pow_mem (hx b) _), z.val_pow_of_mem4 (hx b), (hQAux2 b l).2]
    have h1 := Northcott3.log_height_root_le_of_sum_eq_zero (fun l => aeval w (Q b l)) hlv _ hrel
    have h2 := hC b w
    linarith
  calc logHeight (fun b => z.val (P.x b)) ≤ ∑ b, logHeight₁ (z.val (P.x b)) :=
        Northcott3.log_height_le_sum_log_height_one3 _
    _ ≤ ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
          (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b)) :=
        Finset.sum_le_sum fun b _ => hRoot5 b
    _ = (∑ b, (e b : ℝ)) * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) +
          ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring

end ArithmeticResults.LogCotangent2.LogJacobianHeightBound2
