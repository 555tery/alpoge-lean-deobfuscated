/- Reading edition
Bounds the energy from sphere quadruples where the difference x1 − x4 dominates, by
placing pair sums in orthogonal split sets and applying the fiber bound with the slice
counting estimate.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

private def boundedOrthogonalSummands2 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    normSq4 (primitivePart y) ≤ normSq4 e ∧ normSq4 (primitivePart (z - y)) ≤ normSq4 e}

private theorem normSq_nonneg3 (x : Fin 4 → ℤ) : 0 ≤ normSq4 x := by
  unfold normSq4 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem coord_bounds_by_normSq (x : Fin 4 → ℤ) (i : Fin 4) : -normSq4 x ≤ x i ∧ x i ≤ normSq4 x := by
  have h : x i * x i ≤ normSq4 x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  constructor <;> nlinarith

private theorem parallelogram_normSq (x y : Fin 4 → ℤ) :
    normSq4 (x - y) + normSq4 (x + y) = 2 * normSq4 x + 2 * normSq4 y := by
  simp only [normSq4, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem normSq_sub_add_le_four_mul {n : ℕ} {x y : Fin 4 → ℤ} (hx : x ∈ spherePoints 4 n)
    (hy : y ∈ spherePoints 4 n) : normSq4 (x - y) ≤ 4 * n ∧ normSq4 (x + y) ≤ 4 * n := by
  have h := parallelogram_normSq x y
  rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h
  have h1 := normSq_nonneg3 (x - y)
  have h2 := normSq_nonneg3 (x + y)
  constructor <;> linarith

private theorem bounded_orthogonal_summands_finite (e z : Fin 4 → ℤ) : (boundedOrthogonalSummands2 e z).Finite := by
  refine (Fintype.piFinset fun _ => Finset.Icc (-normSq4 z) (normSq4 z)).finite_toSet.subset ?_
  rintro y ⟨-, -, -, -, hy, -⟩
  have hw : normSq4 (fun i => 2 * y i - z i) = normSq4 z - 4 * (y ⬝ᵥ (z - y)) := by
    simp only [normSq4, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy, mul_zero, sub_zero] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 := coord_bounds_by_normSq (fun i => 2 * y i - z i) i
  have h2 := coord_bounds_by_normSq z i
  rw [hw] at h1
  rw [Finset.mem_Icc]
  constructor <;> omega

private theorem split_constant_nonneg {C : ℝ → ℝ} (hP : orthogonalPairCountBound C) (hL : PrimitivePartFacts) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ C ε := by
  have hWitness : (Pi.single 0 1 : Fin 4 → ℤ) ≠ 0 := by simp
  have hv1 : normSq4 (Pi.single 0 1 : Fin 4 → ℤ) = 1 := by
    simp [normSq4, dotProduct, Fin.sum_univ_four]
  obtain ⟨-, -, hc, -, -, -, hle⟩ := hL 4 (Pi.single 0 1) 0
  have h := hP ε hε 1 (primitivePart (Pi.single 0 1)) 0 le_rfl (hc hWitness).2 (by rw [← hv1]; exact hle)
    (by simp [normSq4])
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

private theorem ncard_le_of_nonempty_le {α : Type*} {S : Set α} {K : ℝ} (hK : 0 ≤ K)
    (h : S.Nonempty → (S.ncard : ℝ) ≤ K) : (S.ncard : ℝ) ≤ K := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, hK]
  · exact h hS

private theorem ncard_le_of_maps_to_split {C : ℝ → ℝ} (hP : orthogonalPairCountBound C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} {S : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f S) (e z : Fin 4 → ℤ)
    (he : content2 e = 1) (exists_integer_log_deriv_relation : normSq4 e ≤ 4 * n) (hz : normSq4 z ≤ 4 * n)
    (hmaps : ∀ p ∈ S, f p ∈ boundedOrthogonalSummands2 e z) :
    (S.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h1 : S.ncard ≤ (boundedOrthogonalSummands2 e z).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hf (bounded_orthogonal_summands_finite e z)
  have h2 : ((boundedOrthogonalSummands2 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact exists_integer_log_deriv_relation) (by push_cast; exact hz)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at h2
  exact le_trans (by exact_mod_cast h1) h2

private theorem energy_permute_indices (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : quadrupleSum d n (fun p q r s => R p r s q) a = quadrupleSum d n R a := by
  unfold quadrupleSum
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private theorem sum_mem_split_of_first_lead (hO : equalSum_orthogonality) (hL : PrimitivePartFacts) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ spherePoints 4 n) (h₂ : x₂ ∈ spherePoints 4 n) (h₃ : x₃ ∈ spherePoints 4 n)
    (h₄ : x₄ ∈ spherePoints 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ boundedOrthogonalSummands2 (primitivePart (x₁ - x₄)) (x₁ + x₄) := by
  obtain ⟨hu, hWitness, hw, hvu, hwu⟩ := hl
  obtain ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hz : x₁ + x₄ - (x₁ + x₂) = x₁ - x₃ := by
    rw [eq_sub_of_add_eq h.symm]; abel
  have d2 := (hL 4 (x₁ - x₄) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₁ - x₄) (x₁ - x₃)).2.2.2.2.2.1
  rw [dotProduct_comm] at three_le_two_pow_I_one one_le_Co
  rw [boundedOrthogonalSummands2, Set.mem_ofPred_eq, hz]
  exact ⟨hWitness, hw, (d2.1 three_le_two_pow_I_one).resolve_right hu, (d3.1 one_le_Co).resolve_right hu, one_le_I_one, hvu, hwu⟩

private theorem sum_mem_split_of_second_lead (hO : equalSum_orthogonality) (hL : PrimitivePartFacts) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ spherePoints 4 n) (h₂ : x₂ ∈ spherePoints 4 n) (h₃ : x₃ ∈ spherePoints 4 n)
    (h₄ : x₄ ∈ spherePoints 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ boundedOrthogonalSummands2 (primitivePart (x₃ - x₂)) (x₂ + x₃) := by
  obtain ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hd : x₁ - x₄ = x₃ - x₂ := sub_eq_sub_iff_add_eq_add.2 h
  rw [hd] at hl three_le_two_pow_I_one one_le_Co
  obtain ⟨hu, hWitness, hw, hvu, hwu⟩ := hl
  have hz : x₂ + x₃ - (x₁ + x₂) = -(x₁ - x₃) := by abel
  have d2 := (hL 4 (x₃ - x₂) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₃ - x₂) (x₁ - x₃)).2.2.2.2.2.1
  have hneg := (hL 4 (x₁ - x₃) 0).2.2.2.2.1
  rw [dotProduct_comm] at three_le_two_pow_I_one one_le_Co
  rw [boundedOrthogonalSummands2, Set.mem_ofPred_eq, hz, dotProduct_neg, dotProduct_neg, neg_eq_zero, neg_eq_zero, hneg]
  exact ⟨hWitness, neg_ne_zero.2 hw, (d2.1 three_le_two_pow_I_one).resolve_right hu, (d3.1 one_le_Co).resolve_right hu,
      one_le_I_one, hvu, hwu⟩

theorem fourth_diff_lead_energy_holds (hS : QuadrupleSumBoundOfFiberBounds) (hO : equalSum_orthogonality) (hL :
    PrimitivePartFacts) : thirdDominantCaseBound := by
  intro C hP ε hε n a hn
  have hK : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (split_constant_nonneg hP hL hε) (by positivity)) (by positivity)
  rw [← energy_permute_indices]
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    refine ncard_le_of_nonempty_le hK fun ⟨_, _, _, _, hLowerBound⟩ => ?_
    refine ncard_le_of_maps_to_split hP hε hn (fun project2 => p + project2.1) ?_ (primitivePart (p - q)) (p + q)
      ((hL 4 (p - q) 0).2.2.1 hLowerBound.1).2
      (((hL 4 (p - q) 0).2.2.2.2.2.2).trans (normSq_sub_add_le_four_mul hp hq).1) (normSq_sub_add_le_four_mul hp hq).2 ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨b1, b2⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = b1 := add_left_cancel hab
      subst h1
      exact Prod.ext rfl (add_right_cancel (ha.symm.trans hb))
    · rintro ⟨x₂, x₃⟩ ⟨h₂, h₃, h, hl⟩
      exact sum_mem_split_of_first_lead hO hL hp h₂ h₃ hq h hl
  · intro r hr s hs
    refine ncard_le_of_nonempty_le hK fun ⟨_, _, _, h0, hLowerBound⟩ => ?_
    have hsr : s - r ≠ 0 := by
      rw [← sub_eq_sub_iff_add_eq_add.2 h0]; exact hLowerBound.1
    refine ncard_le_of_maps_to_split hP hε hn (fun hpq2 => hpq2.1 + r) ?_ (primitivePart (s - r)) (r + s)
      ((hL 4 (s - r) 0).2.2.1 hsr).2
      (((hL 4 (s - r) 0).2.2.2.2.2.2).trans (normSq_sub_add_le_four_mul hs hr).1)
      (by rw [add_comm]; exact (normSq_sub_add_le_four_mul hs hr).2) ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨b1, b2⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = b1 := add_right_cancel hab
      subst h1
      exact Prod.ext rfl (add_left_cancel (ha.symm.trans hb))
    · rintro ⟨x₁, x₄⟩ ⟨h₁, h₄, h, hl⟩
      exact sum_mem_split_of_second_lead hO hL h₁ hr hs h₄ h hl

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
