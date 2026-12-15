/- Reading edition
Proves a lower bound for the relative valuation of a tower built from powers of a nonzero
element. Sums p-adic norm valuations over the steps of a monotone chain of submodules.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory NumberField

variable {A : LocalExpansionData} {ℓ : Nat.Primes}

private def powSubmodule (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (i : ℕ) : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.bracket2 ℓ).T.o

private theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial) {S S' : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem frobenius_lift_le_origin (S : A.M.Sub Unit) : A.B.placeImage ℓ S ≤ (A.bracket2 ℓ).T.o := by
  rw [A.B.embeddingEq, ← (A.bracket2 ℓ).lift_top2]
  exact (A.bracket2 ℓ).placeImage.mono le_top

private theorem unit_matrix_mul (b c : A.CoordPolynomial) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem univariate_unit_matrix (c : A.CoordPolynomial) :
    toFieldMatrix (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [toFieldMatrix]

private theorem op_unit_le_lift (c : A.CoordPolynomial) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.placeImage ℓ S) ≤ A.B.placeImage ℓ S := by
  refine (A.B.op_sub ℓ _ S).trans ((A.B.placeImage ℓ).mono ?_)
  rw [univariate_unit_matrix]
  exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ S).trans_eq (SubmoduleModel.Sub.map_one2 S)

private theorem op_unit_le_origin (c : A.CoordPolynomial) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.bracket2 ℓ).T.o ≤ (A.bracket2 ℓ).T.o := by
  have h := op_unit_le_lift (ℓ := ℓ) c ⊤
  rwa [A.B.embeddingEq, (A.bracket2 ℓ).lift_top2] at h

private theorem pow_submodule_antitone (a : A.CoordPolynomial) {i j : ℕ} (h : i ≤ j) : powSubmodule A ℓ a j ≤ powSubmodule A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [powSubmodule, powSubmodule, pow_add, ← unit_matrix_mul, A.B.op_mul]
  exact op_mono _ (op_unit_le_origin _)

private theorem le_frobenius_lift_sup_of_lt (a : A.CoordPolynomial) {Z : ℕ → A.M.Sub Unit} (hDataZ : Monotone Z) {i r : ℕ} (hi : i < r) :
    weightedLiftSup A ℓ a Z r ≤ A.B.placeImage ℓ (Z i) ⊔ powSubmodule A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (pow_submodule_antitone a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((op_unit_le_lift _ _).trans ((A.B.placeImage ℓ).mono (hDataZ hj)))
  · exact le_sup_of_le_right ((op_mono _ (frobenius_lift_le_origin _)).trans (pow_submodule_antitone a hj))

private theorem padic_val_norm_pow (a : A.CoordPolynomial) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem rel_inf_pow_submodule (a : A.CoordPolynomial) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ S ⊓ powSubmodule A ℓ a i) (powSubmodule A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FiniteRankModel.size2 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FiniteRankModel.size2 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim2)) (FiniteRankModel.dim_nonneg S)
  have scalar : ∀ n : ℕ, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ S) (powSubmodule A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [powSubmodule, A.B.rel_scalar ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_norm_pow a n]
    simp only [c, LocalExpansionData.dim]
    ring_nf
  have hle : powSubmodule A ℓ a (i + 1) ≤ powSubmodule A ℓ a i := pow_submodule_antitone a (Nat.le_succ i)
  have key := (A.bracket2 ℓ).T.rel_add (A := A.B.placeImage ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.placeImage ℓ S ⊓ powSubmodule A ℓ a i ⊓ powSubmodule A ℓ a (i + 1) =
      A.B.placeImage ℓ S ⊓ powSubmodule A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.bracket2 ℓ).T.rel_refl, (A.bracket2 ℓ).T.rel_refl, ← e, (A.bracket2 ℓ).T.rel_refl, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem rel_lower_bound_step (a : A.CoordPolynomial) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteRankModel.size2 U - FiniteRankModel.size2 (Z i)) 0) ≤
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U ⊓ powSubmodule A ℓ a i)
        (A.B.placeImage ℓ (Z i) ⊔ powSubmodule A ℓ a (i + 1)) := by
  set P := A.B.placeImage ℓ U ⊓ powSubmodule A ℓ a i
  set Y := A.B.placeImage ℓ (Z i)
  set C := powSubmodule A ℓ a (i + 1)
  have hWitness : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim2)
  have hC : C ≤ powSubmodule A ℓ a i := pow_submodule_antitone a (Nat.le_succ i)
  have hSupInfComparison := (A.bracket2 ℓ).T.rel_triangle P (Y ⊓ powSubmodule A ℓ a i ⊔ C) C
  rw [(A.bracket2 ℓ).T.rel_sup_left, rel_inf_pow_submodule a ha U i, rel_inf_pow_submodule a ha (Z i) i] at hSupInfComparison
  have hInfSupEq : Y ⊓ powSubmodule A ℓ a i ⊔ C = (Y ⊔ C) ⊓ powSubmodule A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.bracket2 ℓ).T.rel P (Y ⊓ powSubmodule A ℓ a i ⊔ C) = (A.bracket2 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.bracket2 ℓ).T.rel_eq_of_inf_eq ?_
    rw [hInfSupEq, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ powSubmodule A ℓ a i)]
  rw [hP] at hSupInfComparison
  refine le_trans ?_ (tsub_le_iff_right.2 hSupInfComparison)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg hWitness (FiniteRankModel.dim_nonneg _))]
  rcases le_total (FiniteRankModel.size2 U - FiniteRankModel.size2 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem tower_rel_lower_bound : WeightedLiftRelLowerBound := by
  intro A ℓ a Z r U ha hDataZ
  set X := weightedLiftSup A ℓ a Z r
  set V := A.B.placeImage ℓ U
  set W : ℕ → (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit := fun i => V ⊓ (X ⊔ powSubmodule A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (pow_submodule_antitone a h) _)
  have chain : ∀ n, (A.bracket2 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.bracket2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.bracket2 ℓ).T.rel_eq_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.bracket2 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteRankModel.size2 U - FiniteRankModel.size2 (Z i)) 0) ≤
      (A.bracket2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ powSubmodule A ℓ a (i + 1) ≤ X ⊔ powSubmodule A ℓ a i :=
      sup_le_sup_left (pow_submodule_antitone a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ powSubmodule A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.bracket2 ℓ).T.rel_refl]
    refine (rel_lower_bound_step a ha Z i U).trans ((A.bracket2 ℓ).T.rel_mono_antitone (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (le_frobenius_lift_sup_of_lt a hDataZ hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : powSubmodule A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.bracket2 ℓ).T.rel (W 0) (W r) = (A.bracket2 ℓ).T.rel (W 0) X := by
    refine (A.bracket2 ℓ).T.rel_eq_of_inf_eq ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have hWitness : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim2)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hWitness (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.bracket2 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.bracket2 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.bracket2 ℓ).T.rel_mono_left inf_le_left X

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
