/- Reading edition
Relates subrings with an inverted integer to localized polynomial evaluation and shows
relations over a localization of ℤ lie in the extended ideal, combining these to prove the
descent statement.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype Matrix
open scoped Nat

namespace LocalizedRelationsOfMatrixBounds

theorem bounded_mono {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_zero (g : ℕ) {σ : Type} : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem sum_fin_extend_by_zero {M : Type} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n) (F : Fin m → M) :
    ∑ i : Fin n, (if h : (i : ℕ) < m then F ⟨i, h⟩ else 0) = ∑ i : Fin m, F i := by
  have h1 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) n
  have h2 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) m
  simp only [Fin.is_lt, dite_true, Fin.eta] at h2
  rw [h1, h2]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Finset.sum_range_add]
  simp

variable {K ι : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem aeval_mem_subring (S : Subring K) {w : ι → K} (hw : ∀ l, w l ∈ S) (P : MvPolynomial ι ℤ) : aeval w P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (hw l)

theorem adjoin_inv_le_gen (N : ℕ) (w : ι → K) : adjoinWithInverse N w ≤ (gen w).toSubring := by
  refine Subring.closure_le.mpr ?_
  rintro x (rfl | ⟨l, rfl⟩)
  · exact (gen w).inv_mem ((gen w).natCast_mem N)
  · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)

omit [CharZero K] in
theorem eval_cast_eq_aeval {Λ : Type} [CommRing Λ] (ψ : Λ →+* K) (w : ι → K) (F : MvPolynomial ι ℤ) :
    eval₂Hom ψ w (castPoly2 Λ F) = aeval w F := by
  rw [eval₂Hom_map_hom, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

theorem exists_pow_mul_eq_cast {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ]
    (P : MvPolynomial ι Λ) : ∃ (k : ℕ) (F : MvPolynomial ι ℤ), C ((n : Λ) ^ k) * P = castPoly2 Λ F := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj n c
    refine ⟨k, C a, ?_⟩
    simp only [eq_intCast] at h
    rw [← C_mul, mul_comm, h]
    simp [castPoly2]
  | add p q hp hq =>
    obtain ⟨k₁, F₁, h₁⟩ := hp
    obtain ⟨k₂, F₂, h₂⟩ := hq
    refine ⟨k₁ + k₂, C (n ^ k₂) * F₁ + C (n ^ k₁) * F₂, ?_⟩
    have e₁ : castPoly2 Λ (C (n ^ k₂) * F₁) = C ((n : Λ) ^ k₂) * (C ((n : Λ) ^ k₁) * p) := by
      rw [h₁]; simp [castPoly2]
    have e₂ : castPoly2 Λ (C (n ^ k₁) * F₂) = C ((n : Λ) ^ k₁) * (C ((n : Λ) ^ k₂) * q) := by
      rw [h₂]; simp [castPoly2]
    rw [map_add, e₁, e₂, pow_add, C_mul]
    ring
  | mul_X p l hp =>
    obtain ⟨k, F, h⟩ := hp
    exact ⟨k, F * X l, by rw [map_mul, ← h, map_X, mul_assoc]⟩

omit [CharZero K] in
theorem mem_cast_ideal_of_eval_zero {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ] (ψ : Λ →+* K)
    {w : ι → K} {κ : Type} {f : κ → MvPolynomial ι ℤ} {M : ℕ}
    (hgen : ∀ F ∈ differenceChartEquations w, ∃ a : ℕ, M ^ a • F ∈ Ideal.span (Set.range f))
    (hM : IsUnit (M : Λ)) (hn : IsUnit (n : Λ)) (P : MvPolynomial ι Λ) (hP : eval₂Hom ψ w P = 0) :
    P ∈ castIdeal Λ f := by
  obtain ⟨k, F, hF⟩ := exists_pow_mul_eq_cast n P
  have hKer : F ∈ differenceChartEquations w := by
    rw [RingHom.mem_ker]
    show aeval w F = 0
    rw [← eval_cast_eq_aeval ψ w, ← hF, map_mul, hP, mul_zero]
  obtain ⟨a, ha⟩ := hgen F hKer
  have hmem := Ideal.mem_map_of_mem (castPoly2 Λ) ha
  rw [Ideal.map_span, ← Set.range_comp, map_nsmul, ← hF, nsmul_eq_mul, ← mul_assoc] at hmem
  refine (Ideal.unit_mul_mem_iff_mem _ ?_).mp hmem
  have hu : IsUnit (C ((M : Λ) ^ a * (n : Λ) ^ k) : MvPolynomial ι Λ) := ((hM.pow a).mul (hn.pow k)).map C
  simpa [C_mul, C_pow] using hu

variable (N : ℕ) (w : ι → K)

abbrev awayLift4 (hN : N ≠ 0) : Localization.Away (N : ℤ) →+* K :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN)

theorem eval_mem_adjoin_inv (hN : N ≠ 0) (P : MvPolynomial ι (Localization.Away (N : ℤ))) :
    eval₂Hom (awayLift4 N hN) w P ∈ adjoinWithInverse N w := by
  have hinv : (N : K)⁻¹ ∈ adjoinWithInverse N w := Subring.subset_closure (Set.mem_insert _ _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj (N : ℤ) c
    have h' := congrArg (awayLift4 (K := K) N hN) h
    simp only [map_mul, map_pow, awayLift4, IsLocalization.Away.lift_eq] at h'
    have hN' : (N : K) ≠ 0 := by exact_mod_cast hN
    have hc : IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN) c =
        (a : K) * (N : K)⁻¹ ^ k := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hN')]
      simpa using h'
    simp only [eval₂Hom_C, awayLift4, hc]
    exact (adjoinWithInverse N w).mul_mem (intCast_mem _ a) ((adjoinWithInverse N w).pow_mem hinv k)
  | add p q hp hq => simpa using (adjoinWithInverse N w).add_mem hp hq
  | mul_X p l hp =>
    simpa using (adjoinWithInverse N w).mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self l)))

theorem exists_eval_of_mem_adjoin_with_inverse (hN : N ≠ 0) {x : K} (hx : x ∈ adjoinWithInverse N w) :
    ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom (awayLift4 N hN) w P = x := by
  suffices h : adjoinWithInverse N w ≤ (eval₂Hom (awayLift4 N hN) w).range from h hx
  refine Subring.closure_le.mpr ?_
  rintro y (rfl | ⟨l, rfl⟩)
  · refine ⟨C (IsLocalization.Away.invSelf (N : ℤ)), ?_⟩
    have h1 := congrArg (awayLift4 (K := K) N hN) (IsLocalization.Away.mul_invSelf (S := Localization.Away (N : ℤ)) (N : ℤ))
    simp only [map_mul, map_one, awayLift4, IsLocalization.Away.lift_eq] at h1
    rw [eval₂Hom_C]
    exact eq_inv_of_mul_eq_one_right (by simpa using h1)
  · exact ⟨X l, eval₂Hom_X' _ _ _⟩

end LocalizedRelationsOfMatrixBounds

open LocalizedRelationsOfMatrixBounds in
theorem flatness_by_descent_holds : LocalizedRelationsOfMatrixBounds := by
  intro G G' hL hHoms hHeightEstimates hEBound4 E g ι κ μ _ _ _ w v hw hWitness hκ
  obtain ⟨f, hf, hgen⟩ := hHeightEstimates E g ι w hw
  obtain ⟨m, A, hA, hIff2⟩ := hEBound4 E g ι κ μ w v hw hWitness hκ
  obtain ⟨m', B, hB, hAB, hExistsZ⟩ :=
    hHoms.2.2.2.2.2.1 (G g) ι (Fin m) κ (Fin (G g)) A f hA (by simp) (fun j => (hf j).2)
  have hGOne : G g ≤ G' g := Lift.le hL (i := 1) le_rfl (by norm_num)
  have hGSq : G (G g) ≤ G' g := Lift.le hL (i := 2) le_rfl (by norm_num)
  have hm' : m' ≤ G' g := by
    have := hB.1
    simp only [card_fin] at this
    omega
  have hrel : Ideal.span (Set.range f) ≤ differenceChartEquations w :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  have hGenMem4 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ gen w := fun P =>
    aeval_mem_subring (gen w).toSubring (fun l => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)) P
  let b : Fin (G' g) → κ → MvPolynomial ι ℤ := fun i j => if h : (i : ℕ) < m' then B j ⟨i, h⟩ else 0
  refine ⟨b, fun i j => ?_, fun i s => ?_, ?_⟩
  · by_cases h : (i : ℕ) < m'
    · simpa [b, h] using bounded_mono hGSq (hB.2 j ⟨i, h⟩)
    · simpa [b, h] using bounded_zero (G' g)
  · by_cases h : (i : ℕ) < m'
    · simp only [b, h, dite_true]
      refine (hIff2 (fun j => aeval w (B j ⟨i, h⟩)) (fun j => hGenMem4 _)).mpr (fun r => ?_) s
      have hr := hrel (hAB r ⟨i, h⟩)
      rw [RingHom.mem_ker, Matrix.mul_apply] at hr
      simpa using hr
    · simp [b, h]
  · intro N hN hdvd a ha
    set ψ := awayLift4 (K := E.K) N hN
    have hNSpec2 : IsUnit (N : (Localization.Away (N : ℤ))) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : ℤ)) (N : ℤ)
    have hunit : ∀ t : ℕ, t ∣ N → IsUnit (t : (Localization.Away (N : ℤ))) := fun t ht => by
      obtain ⟨u, rfl⟩ := ht
      exact isUnit_of_mul_isUnit_left (by simpa using hNSpec2)
    have hNUnit : IsUnit ((N : ℤ) : (Localization.Away (N : ℤ))) := by simpa using hNSpec2
    have hlift : ∀ j, ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom ψ w P = a j := fun j =>
      exists_eval_of_mem_adjoin_with_inverse N w hN (a j).2
    choose x hx using hlift
    have hZeroTerm := (hIff2 (fun j => (a j : E.K)) (fun j => adjoin_inv_le_gen N w (a j).2)).mp ha
    have hxMemSupp : ∀ r, (A.map (castPoly2 (Localization.Away (N : ℤ))) *ᵥ x) r ∈ castIdeal (Localization.Away (N : ℤ)) f := fun r => by
      refine mem_cast_ideal_of_eval_zero (Λ := Localization.Away (N : ℤ)) (N : ℤ) ψ hgen
        (hunit _ ((Nat.factorial_dvd_factorial hGOne).trans hdvd)) hNUnit _ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      simp only [eval_cast_eq_aeval, hx]
      exact hZeroTerm r
    obtain ⟨z, hz⟩ := hExistsZ (Localization.Away (N : ℤ)) (hunit _ ((Nat.factorial_dvd_factorial hGSq).trans hdvd)) x hxMemSupp
    refine ⟨fun i => if h : (i : ℕ) < m' then ⟨eval₂Hom ψ w (z ⟨i, h⟩), eval_mem_adjoin_inv N w hN _⟩ else 0,
      fun j => ?_⟩
    have hj := congrArg (eval₂Hom ψ w) (congrFun hz j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] at hj
    simp only [eval_cast_eq_aeval, hx] at hj
    rw [← hj, ← sum_fin_extend_by_zero hm']
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < m'
    · simp [b, h, mul_comm]
    · simp [b, h]

end ArithmeticCore.Specialization12
