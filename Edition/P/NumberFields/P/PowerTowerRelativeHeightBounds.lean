/- Reading edition
Studies submodules cut out by powers of a scalar, proves the tower relative index lower
bound via padic norm valuations, and bounds local heights through kernel and image of
evaluation rows.
-/

import P.NumberFields.J.JetExtensionArithmeticFramework

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

namespace CoprimeCongruenceBound

theorem ell_coprime_pow {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : IsCoprimeAt ℓ a b)
    (n : ℕ) :
    IsCoprimeAt ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem int_sub_mem_span_of_coprime {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem finite_bddAbove {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem lift_index_ne_top {A : LocalExpansionData} (hDegree16 : satisfiesDegreeBound A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.CoordPolynomial) (S : A.M.Sub ι) (hS : A.B.Generated S) (ℓ : Nat.Primes) :
        A.B.opDefect ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := finite_bddAbove fun p i => logHouse (t p i)
  exact (hDegree16 t S c ∅ hS hc hle).1 ℓ

theorem op_pow_le_tower (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.bracket2 ℓ).T.o ≤ weightedLiftSup A ℓ a Z r :=
  le_sup_right

theorem valuation_sum_le_rel (hExpansionInput : WeightedLiftRelLowerBound) (hExpansionAux7 : CoprimeRelSumBound) (hSelect : EvalLiftLeWeightedSup) {A : LocalExpansionData}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) (ℓ : Nat.Primes) (s : A.CoordPolynomial) (Q e : ℕ)
    (a : Fin k → A.CoordPolynomial) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ DividesAt ℓ (a v) (s - N v * Q))
    (hPairwise4 : Pairwise fun v w => IsCoprimeAt ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 U - FiniteRankModel.size2 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (A.B.op ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e)
          (A.B.placeImage ℓ (C.E.product_le_sections e))) := by
  refine (Finset.sum_le_sum fun v _ => hExpansionInput A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact hExpansionAux7 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => weightedLiftSup A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => ell_coprime_pow ℓ.2 (hPairwise4 hvw) (2 * R))
    fun v => ⟨op_pow_le_tower _ _ _ _ _, hSelect A C ℓ s (a v) Q e v (ha v).2⟩

end CoprimeCongruenceBound

open CoprimeCongruenceBound in
theorem coprime_congruence_bound : CoprimeCongruenceBound := by
  intro hExpansionInput hExpansionAux7 hSelect hExistsCoprimeProduct hJetEstimate hCardinalityBounds A k R H N z C s Q hParameterBounds hNonzero hQ hAuxCondition
  obtain ⟨-, hDegree16⟩ := hParameterBounds
  set u : Fin k → A.CoordPolynomial := fun v => s - (N v : A.CoordPolynomial) * (Q : A.CoordPolynomial)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hNonzero v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.CoordPolynomial) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, int_sub_mem_span_of_coprime hAuxCondition _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, hPrimeFamily, ha, hPairwise4, hx⟩ := hExistsCoprimeProduct A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    hPrimeFamily, hx, ?_⟩
  obtain ⟨-, hint, -, hCardBound18, -⟩ := hCardinalityBounds A C s Q hNonzero hQ
  set y := vectorJet C s Q with hy
  have hz : ∀ v, LocalModels.IsIntegerStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.component2 v, C.range v] at this
  have hLogBound28 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, hCardBound18, -⟩ := hCardinalityBounds A C s Q hNonzero hQ
  have hz : ∀ v, LocalModels.IsIntegerStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.component2 v, C.range v] at this
  have hLogBound28 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteRankModel.size2
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.opDefect ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.product_le_sections (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := lift_index_ne_top hDegree16 (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.product_le_sections (j + 1))
      (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := valuation_sum_le_rel hExpansionInput hExpansionAux7 hSelect C ℓ s Q (j + 1) (a ℓ)
        ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hPairwise4 ℓ)
    rw [← (hCardBound18 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim2))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (hCardBound18 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (vectorJet C s Q).mean2) * (R - (z v).mean2) - norm2
      (vectorJet C s Q).center2 * norm2 (z v).center2 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteRankModel.size2
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := hJetEstimate A (vectorJet C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (hLogBound28 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteRankModel.size2
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.opDefect ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.product_le_sections (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (hLogBound28 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [LocalExpansionData.dim]
  ring

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory NumberField

variable {A : LocalExpansionData} {ℓ : Nat.Primes}

private def powSubmodule (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (i : ℕ) : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.bracket2 ℓ).T.o

private theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial)
    {S S' : (A.bracket2 ℓ).T.toSubmoduleModel.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem frobenius_lift_le_origin (S : A.M.Sub Unit) : A.B.placeImage ℓ S ≤ (A.bracket2 ℓ).T.o := by
  rw [A.B.embeddingEq, ← (A.bracket2 ℓ).lift_top2]
  exact (A.bracket2 ℓ).placeImage.mono le_top

private theorem unit_matrix_mul (b c : A.CoordPolynomial) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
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

private theorem op_unit_le_origin (c : A.CoordPolynomial) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.bracket2 ℓ).T.o ≤
    (A.bracket2 ℓ).T.o := by
  have h := op_unit_le_lift (ℓ := ℓ) c ⊤
  rwa [A.B.embeddingEq, (A.bracket2 ℓ).lift_top2] at h

private theorem pow_submodule_antitone (a : A.CoordPolynomial) {i j : ℕ} (h : i ≤ j) : powSubmodule A ℓ a j ≤
    powSubmodule A ℓ a i := by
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
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim2))
      (FiniteRankModel.dim_nonneg S)
  have scalar : ∀ n : ℕ, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ S) (powSubmodule A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [powSubmodule, A.B.rel_scalar ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_norm_pow a n]
    simp only [c, LocalExpansionData.dim]
    ring_nf
  have hle : powSubmodule A ℓ a (i + 1) ≤ powSubmodule A ℓ a i :=
      pow_submodule_antitone a (Nat.le_succ i)
  have key := (A.bracket2 ℓ).T.rel_add (A := A.B.placeImage ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.placeImage ℓ S ⊓ powSubmodule A ℓ a i ⊓ powSubmodule A ℓ a (i + 1) =
      A.B.placeImage ℓ S ⊓ powSubmodule A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.bracket2 ℓ).T.rel_refl, (A.bracket2 ℓ).T.rel_refl, ← e, (A.bracket2 ℓ).T.rel_refl, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem rel_lower_bound_step (a : A.CoordPolynomial) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteRankModel.size2 U - FiniteRankModel.size2 (Z i)) 0) ≤
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U ⊓ powSubmodule A ℓ a i)
        (A.B.placeImage ℓ (Z i) ⊔ powSubmodule A ℓ a (i + 1)) := by
  set P := A.B.placeImage ℓ U ⊓ powSubmodule A ℓ a i
  set Y := A.B.placeImage ℓ (Z i)
  set C := powSubmodule A ℓ a (i + 1)
  have hWitness : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim2)
  have hC : C ≤ powSubmodule A ℓ a i := pow_submodule_antitone a (Nat.le_succ i)
  have hSupInfComparison := (A.bracket2 ℓ).T.rel_triangle P (Y ⊓ powSubmodule A ℓ a i ⊔ C) C
  rw [(A.bracket2 ℓ).T.rel_sup_left, rel_inf_pow_submodule a ha U i, rel_inf_pow_submodule a ha (Z i) i] at hSupInfComparison
  have hInfSupEq : Y ⊓ powSubmodule A ℓ a i ⊔ C = (Y ⊔ C) ⊓ powSubmodule A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.bracket2 ℓ).T.rel P (Y ⊓ powSubmodule A ℓ a i ⊔ C) = (A.bracket2 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.bracket2 ℓ).T.rel_eq_of_inf_eq ?_
    rw [hInfSupEq, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ powSubmodule A ℓ a i)]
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
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (pow_submodule_antitone a h) _)
  have chain : ∀ n, (A.bracket2 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.bracket2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.bracket2 ℓ).T.rel_eq_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.bracket2 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (FiniteRankModel.size2 U - FiniteRankModel.size2 (Z i)) 0) ≤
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalHeightBound2
variable {A : LocalExpansionData}

theorem log_house_eval_row_le {s : A.CoordPolynomial} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    logHouse (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQGeOne : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hHouseQ : house ((Q : A.CoordPolynomial) : A.F) = Q := by
    rw [show ((Q : A.CoordPolynomial) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1) () i : A.CoordPolynomial) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [LocalModels.evalRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.CoordPolynomial) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.CoordPolynomial) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [hHouseQ, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [logHouse, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQGeOne) key)

theorem univariate_mul {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.CoordPolynomial) (b : Matrix κ ι A.CoordPolynomial) :
    toFieldMatrix (a * b) = toFieldMatrix a * toFieldMatrix b :=
  Matrix.map_mul

theorem map_int_matrix_cast {ι κ : Type} (t : Matrix κ ι ℤ) : toFieldMatrix (intMatrixCast A.CoordPolynomial t) = intMatrixCast A.F t := by
  ext k i
  simp [intMatrixCast, toFieldMatrix]

theorem eval_row_zero_one_cast (e : ℕ) : LocalModels.evalRow ((0 : A.CoordPolynomial), (1 : A.CoordPolynomial)) e =
    intMatrixCast A.CoordPolynomial (LocalModels.evalRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [LocalModels.evalRow, intMatrixCast]

theorem local_height_le_kernel_add_image (hChangeBasis : EvalShiftChangeOfBasis) (hAdditionEstimate : PrescribedPairingFiltration A) {q : Nat.Primes} {n : A.X q}
    (hStable5 : A.B.IsStableUnderIntegers q n) {s : A.CoordPolynomial} {Q j : ℕ} (hc : IsCoprime s (Q : A.CoordPolynomial))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.opDefect q (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) S ≠ ∞) :
    A.B.localHeight q S n ≤ A.B.localHeight q (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.localHeight q (S.map (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.opDefect q (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := hChangeBasis A.CoordPolynomial s Q hc
  obtain ⟨hinv, hmSpec, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := LocalModels.evalRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (toFieldMatrix (m (j + 1)))
  have ht' : t = intMatrixCast A.CoordPolynomial e₀ * m (j + 1) := by rw [hmSpec, eval_row_zero_one_cast]
  have hField : toFieldMatrix t = intMatrixCast A.F e₀ * toFieldMatrix (m (j + 1)) := by
    rw [ht', univariate_mul, map_int_matrix_cast]
  have himage : (S.map (toFieldMatrix t) : A.M.Sub Unit) = S₁.map (intMatrixCast A.F e₀) := by
    rw [hField, SubmoduleModel.Sub.map_map2]
  have hMapEq : (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : A.M.Sub Unit)).map (toFieldMatrix (m (j + 1))) =
      S₁ ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [hField, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap]
  have hS := hAdditionEstimate.1.hDetUnit q (m (j + 1)) (m' (j + 1)) S n hinv hStable5
  have hK := hAdditionEstimate.1.hDetUnit q (m (j + 1)) (m' (j + 1))
      (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : A.M.Sub Unit)) n
    hinv hStable5
  rw [hMapEq] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.placeImage q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.embeddingEq, (A.bracket2 q).lift_bot]
  have hOpEq : A.B.placeImage q (S₁ ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.placeImage q S₁ ⊓ SubmoduleModel.Sub.comap2 e₀ ⊥ := by
    rw [A.B.frobeniusLift_comap, hbot]
  have hle : (A.B.placeImage q S₁).map e₀ ≤ A.B.placeImage q (S₁.map (intMatrixCast A.F e₀)) := by
    have h := A.B.op_sub q (intMatrixCast A.CoordPolynomial e₀) S₁
    rwa [A.B.op_intMatrix, map_int_matrix_cast] at h
  have hOpLe : A.B.op q t (A.B.placeImage q S) ≤ (A.B.placeImage q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.op_intMatrix]
    exact SubmoduleModel.Sub.map_mono2 _ (A.B.op_sub q _ S)
  have hrel : (A.bracket2 q).T.rel (A.B.placeImage q (S₁.map (intMatrixCast A.F e₀))) ((A.B.placeImage q S₁).map e₀) ≤
      A.B.opDefect q t S := by
    rw [ArithmeticModel2.opDefect, himage]
    exact MeasuredSystem2.rel_anti_right _ _ hOpLe
  have hClosed := Closed2.heightAt_le_kernel_add e₀ (A.B.pure2 q S₁).1 (hOpEq ▸ (A.B.pure2 q _).1)
    (A.B.pure2 q (S₁.map (intMatrixCast A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [ArithmeticModel2.localHeight]
  rw [hOpEq]
  linarith [ENNReal.toReal_mono hfin hrel]

end LocalHeightBound2

open LocalHeightBound2 in
theorem local_height_bound : LocalHeightBound2 := by
  intro hChangeBasis A q n s Q j S 𝔓 hAdditionEstimate hStable5 hQ hc hs hSmall hq t
  obtain ⟨hNonzero, hvol⟩ := hAdditionEstimate.2 t S (j * Real.log Q) (insert q 𝔓) hSmall
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => log_house_eval_row_le hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := local_height_le_kernel_add_image hChangeBasis hAdditionEstimate hStable5 hc S (hNonzero q)
  have hlg : FiniteRankModel.size2 (S.map (toFieldMatrix t) : A.M.Sub Unit) ≤ 1 := by
    have h := FiniteRankModel.dim_strictMono.monotone (le_top : (S.map (toFieldMatrix t) : A.M.Sub Unit) ≤ ⊤)
    rwa [FiniteRankModel.dim_top, Fintype.card_unit, Nat.cast_one, one_mul, A.mass2] at h
  have hNonneg : 0 ≤ degreeErrorConstant2 A.F := by unfold degreeErrorConstant2; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left hNonneg hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [degreeWithLocalHeight, degreeMapError]
  push_cast at hvol ⊢
  nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
