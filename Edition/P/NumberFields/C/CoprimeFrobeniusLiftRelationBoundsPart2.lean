/- Reading edition
Uses scalar actions and pairwise Bézout relations away from ℓ to bound the sum of relative
dimensions against a common lower submodule.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart2

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory NumberField

private abbrev singletonMatrix {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem scalar_matrix_mul {R : Type} [CommRing R] (a b : R) : singletonMatrix (a * b) = singletonMatrix a * singletonMatrix b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem singleton_matrix_add {R : Type} [CommRing R] (a b : R) : singletonMatrix (a + b) = singletonMatrix a + singletonMatrix b := by
  ext i j
  simp

private theorem op_mono (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial)
    {S S' : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem scalar_op_frobenius_lift_le2 (A : LocalExpansionData) (ℓ : Nat.Primes) (c : A.CoordPolynomial) (U : A.M.Sub Unit) :
    A.B.op ℓ (singletonMatrix c) (A.B.placeImage ℓ U) ≤ A.B.placeImage ℓ U := by
  refine (A.B.op_sub ℓ _ U).trans ((A.B.placeImage ℓ).mono ?_)
  have e : toFieldMatrix (singletonMatrix c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ U).trans (SubmoduleModel.Sub.map_one2 U).le

private theorem frobenius_lift_top_eq_origin (A : LocalExpansionData) (ℓ : Nat.Primes) : A.B.placeImage ℓ (⊤ : A.M.Sub Unit) = (A.bracket2 ℓ).T.o := by
  rw [A.B.embeddingEq]
  exact (A.bracket2 ℓ).lift_top2

private theorem frobenius_lift_le_origin2 (A : LocalExpansionData) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.placeImage ℓ U ≤ (A.bracket2 ℓ).T.o := by
  rw [← frobenius_lift_top_eq_origin A ℓ]
  exact (A.B.placeImage ℓ).mono le_top

private theorem scalar_op_origin_le (A : LocalExpansionData) (ℓ : Nat.Primes) (c : A.CoordPolynomial) :
    A.B.op ℓ (singletonMatrix c) (A.bracket2 ℓ).T.o ≤ (A.bracket2 ℓ).T.o := by
  rw [← frobenius_lift_top_eq_origin A ℓ]
  exact scalar_op_frobenius_lift_le2 A ℓ c ⊤

private theorem nat_scalar_op_lift_eq_of_not_dvd (A : LocalExpansionData) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (singletonMatrix (m : A.CoordPolynomial)) (A.B.placeImage ℓ U) = A.B.placeImage ℓ U := by
  have e : singletonMatrix (m : A.CoordPolynomial) = intMatrixCast A.CoordPolynomial ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.placeImage ℓ U ∈ (A.bracket2 ℓ).T.C Unit := (A.B.pure2 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hWitness : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.op_intMatrix, A.B.shiftOverlap ℓ _ hC _ hm0, hWitness, Nat.cast_zero]
  exact Closed2.shift_zero hC

private theorem scalar_op_le_op_origin (A : LocalExpansionData) (ℓ : Nat.Primes) (c : A.CoordPolynomial) {S : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit}
    (h : S ≤ (A.bracket2 ℓ).T.o) : A.B.op ℓ (singletonMatrix c) S ≤ A.B.op ℓ (singletonMatrix c) (A.bracket2 ℓ).T.o :=
  op_mono A ℓ _ h

private theorem lift_le_sup_inf_of_coprime (A : LocalExpansionData) (ℓ : Nat.Primes) (α β : A.CoordPolynomial) (hαβ : IsCoprimeAt ℓ α β)
    (Y Z : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit) (hY : A.B.op ℓ (singletonMatrix α) (A.bracket2 ℓ).T.o ≤ Y)
    (hDataZ : A.B.op ℓ (singletonMatrix β) (A.bracket2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.placeImage ℓ U ≤ (A.B.placeImage ℓ U ⊓ Y) ⊔ (A.B.placeImage ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.CoordPolynomial) (W : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit), A.B.op ℓ (singletonMatrix c) (A.bracket2 ℓ).T.o ≤ W →
      A.B.op ℓ (singletonMatrix (d * c)) (A.B.placeImage ℓ U) ≤ A.B.placeImage ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (scalar_op_frobenius_lift_le2 A ℓ _ U) ?_
    rw [mul_comm, scalar_matrix_mul, A.B.op_mul]
    exact (scalar_op_le_op_origin A ℓ c ((scalar_op_frobenius_lift_le2 A ℓ d U).trans (frobenius_lift_le_origin2 A ℓ U))).trans hW
  calc A.B.placeImage ℓ U = A.B.op ℓ (singletonMatrix (m : A.CoordPolynomial)) (A.B.placeImage ℓ U) := (nat_scalar_op_lift_eq_of_not_dvd A ℓ m hm U).symm
    _ = A.B.op ℓ (singletonMatrix (x * α) + singletonMatrix (y * β)) (A.B.placeImage ℓ U) := by rw [← singleton_matrix_add, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hDataZ))

private theorem rel_add_eq_rel_inf_of_coprime (A : LocalExpansionData) (ℓ : Nat.Primes) (α β : A.CoordPolynomial) (hαβ : IsCoprimeAt ℓ α β)
    (Y Z : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit) (hY : A.B.op ℓ (singletonMatrix α) (A.bracket2 ℓ).T.o ≤ Y)
    (hDataZ : A.B.op ℓ (singletonMatrix β) (A.bracket2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) Y + (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) Z =
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (Y ⊓ Z) := by
  have hFrobeniusInf := (A.bracket2 ℓ).T.rel_add_rel_eq_rel_sup_add_rel_inf (A := A.B.placeImage ℓ U) (B := A.B.placeImage ℓ U) (a := A.B.placeImage ℓ U ⊓ Y)
    (b := A.B.placeImage ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.bracket2 ℓ).T.rel_refl, (A.bracket2 ℓ).T.rel_refl, sup_idem, inf_idem,
    (A.bracket2 ℓ).T.rel_eq_zero_of_le (lift_le_sup_inf_of_coprime A ℓ α β hαβ Y Z hY hDataZ U), zero_add] at hFrobeniusInf
  rw [hFrobeniusInf, ← (A.bracket2 ℓ).T.rel_refl (A.B.placeImage ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem coprime_away_mul_right {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : IsCoprimeAt ℓ a b)
    (hc : IsCoprimeAt ℓ a c) : IsCoprimeAt ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem coprime_away_one_right {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : IsCoprimeAt ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem sum_rel_lift_le_of_pairwise_coprime : CoprimeRelSumBound := by
  intro A ℓ k a Y X U hUCondition hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (Y v) =
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (s.inf Y) ∧ A.B.op ℓ (singletonMatrix (∏ v ∈ s, a v)) (A.bracket2 ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.bracket2 ℓ).T.rel_eq_zero_of_le le_top], le_top⟩
    | insert v s hWitness ih =>
      have hcop : IsCoprimeAt ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => coprime_away_mul_right ℓ) (coprime_away_one_right ℓ _)
          fun w hw => hUCondition (fun e => hWitness (e ▸ hw))
      rw [Finset.sum_insert hWitness, Finset.inf_insert, Finset.prod_insert hWitness, ih.1]
      refine ⟨rel_add_eq_rel_inf_of_coprime A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [scalar_matrix_mul, A.B.op_mul]
        exact (op_mono A ℓ _ (scalar_op_origin_le A ℓ _)).trans (hY v).1
      · rw [mul_comm, scalar_matrix_mul, A.B.op_mul]
        exact (op_mono A ℓ _ (scalar_op_origin_le A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.bracket2 ℓ).T.rel_anti_right _ (Finset.le_inf fun v _ => (hY v).2)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
