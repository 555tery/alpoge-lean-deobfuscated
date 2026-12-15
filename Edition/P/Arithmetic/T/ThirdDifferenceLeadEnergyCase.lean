/- Reading edition
Bounds the energy from sphere quadruples where the difference x1 − x3 dominates, using
parallelogram identities, primitive orthogonality, and index permutation to reduce to the
split-set count.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

private lemma normSq_nonneg2 {d : ℕ} (x : Fin d → ℤ) : 0 ≤ normSq4 x := by
  unfold normSq4 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma parallelogram_normSq2 {d : ℕ} (p q : Fin d → ℤ) :
    normSq4 (p + q) + normSq4 (p - q) = 2 * normSq4 p + 2 * normSq4 q := by
  simp only [normSq4, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
  ring

private lemma norm_sq_add_and_sub_le_four_mul {n : ℕ} {p q : Fin 4 → ℤ} (hp : p ∈ spherePoints 4 n)
    (hq : q ∈ spherePoints 4 n) :
    normSq4 (p + q) ≤ ((4 * n : ℕ) : ℤ) ∧ normSq4 (p - q) ≤ ((4 * n : ℕ) : ℤ) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have h := parallelogram_normSq2 p q
  have h1 := normSq_nonneg2 (p + q)
  have h2 := normSq_nonneg2 (p - q)
  push_cast
  constructor <;> linarith

private lemma finite_of_orthogonal_split (z : Fin 4 → ℤ) (S : Set (Fin 4 → ℤ)) (hS : ∀ y ∈ S, y ⬝ᵥ (z - y) = 0) :
    S.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-normSq4 z) (normSq4 z)).finite_toSet.subset ?_
  intro y hy
  have h0 := hS y hy
  have hzy := normSq_nonneg2 (z - y)
  have hle : normSq4 y ≤ normSq4 z := by
    simp only [normSq4, sub_dotProduct, dotProduct_sub, dotProduct_comm z y] at hzy h0 ⊢
    linarith
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_Icc, Set.mem_Icc]
  intro i
  have hi : y i * y i ≤ normSq4 y := by
    unfold normSq4 dotProduct
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma ncard_le_of_split_conditions {α : Type*} {C : ℝ → ℝ} (hP : orthogonalPairCountBound C) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} {e z : Fin 4 → ℤ} (hB : 1 ≤ B) (he : content2 e = 1) (heB : normSq4 e ≤ B) (hNotMem : normSq4 z ≤ B)
    {A : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hMapEq12 : ∀ u ∈ A, f u ≠ 0 ∧ z - f u ≠ 0 ∧ e ⬝ᵥ f u = 0 ∧ e ⬝ᵥ (z - f u) = 0 ∧ f u ⬝ᵥ (z - f u) = 0 ∧
      normSq4 (primitivePart (f u)) ≤ normSq4 e ∧ normSq4 (primitivePart (z - f u)) ≤ normSq4 e) :
    (A.ncard : ℝ) ≤ C ε * (B : ℝ) ^ ε := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f hMapEq12 hf ?_)) (hP ε hε B e z hB he heB hNotMem)
  exact finite_of_orthogonal_split z _ fun y hy => hy.2.2.2.2.1

private lemma split_bound_nonneg {C : ℝ → ℝ} (hP : orthogonalPairCountBound C) (hL : PrimitivePartFacts) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℤ} (hp : p ∈ spherePoints 4 n) :
    0 ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
  have hp' : normSq4 p = n := (Finset.mem_filter.mp hp).2
  have hNonzero : p ≠ 0 := by
    rintro rfl
    simp [normSq4] at hp'
    omega
  have h1 := (hL 4 p p).2.2.1 hNonzero
  have h2 := (hL 4 p p).2.2.2.2.2.2
  refine le_trans (Nat.cast_nonneg _) (hP ε hε (4 * n) (primitivePart p) 0 (by omega) h1.2 ?_ ?_)
  · push_cast; linarith
  · simp [normSq4]

private lemma ncard_eq_zero_of_forall_false {α : Type*} {A : Set α} (h : ∀ u ∈ A, False) : A.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]
  exact Set.ncard_empty α

private lemma primitive_dot_eq_zero (hL : PrimitivePartFacts) {x y : Fin 4 → ℤ} (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) :
    primitivePart x ⬝ᵥ y = 0 :=
  ((hL 4 x y).2.2.2.2.2.1.mp h).resolve_right hx

private lemma sum_sub_sum_eq_sub {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p + q - (p + r) = p - s := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

private lemma sub_eq_sub_of_add_eq {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p - q = s - r := by
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at this ⊢
  simp only [Pi.add_apply] at this
  linarith

private lemma add_sub_add_eq_neg_sub (p r s : Fin 4 → ℤ) : r + s - (p + r) = -(p - s) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem third_diff_lead_energy_holds (hS : QuadrupleSumBoundOfFiberBounds) (hO : equalSum_orthogonality) (hL :
    PrimitivePartFacts) (hQ : quadrupleSumMonotoneFacts) : secondDominantCaseBound := by
  intro C hP ε hε n a hn
  have hK : C ε * 4 ^ ε * (n : ℝ) ^ ε = C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hB : 1 ≤ 4 * n := by omega
  rw [hK]
  refine le_trans (le_of_eq (hQ 4 n (fun p q r s => p + r = q + s ∧ dominatesPrimitive (p - q) (p + r) (p - s))
    (fun _ _ _ _ => True) a).2.2) ?_
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    by_cases hpq : p - q = 0
    · rw [ncard_eq_zero_of_forall_false fun u hu => hu.2.2.2.1 hpq, Nat.cast_zero]
      exact split_bound_nonneg hP hL hε hn hp
    have he := (hL 4 (p - q) 0).2.2.1 hpq
    have heB := le_trans (hL 4 (p - q) 0).2.2.2.2.2.2 (norm_sq_add_and_sub_le_four_mul hp hq).2
    refine ncard_le_of_split_conditions hP hε hB he.2 heB (norm_sq_add_and_sub_le_four_mul hp hq).1 (fun project2 => p + project2.1) ?_ ?_
    · rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 heq
      have hr : r = r' := add_left_cancel heq
      subst hr
      have hs : s = s' := add_left_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hs]
    · rintro ⟨r, s⟩ ⟨hr, hs, hsum, -, hy, hw, hLamBound2, hLogTwo3⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      rw [sum_sub_sum_eq_sub hsum]
      refine ⟨hy, hw, primitive_dot_eq_zero hL hpq (by rw [dotProduct_comm]; exact o.1),
        primitive_dot_eq_zero hL hpq o.2.2, o.2.1, hLamBound2, hLogTwo3⟩
  · intro r hr s hs
    by_cases hsr : s - r = 0
    · rw [ncard_eq_zero_of_forall_false fun u hu => hu.2.2.2.1 (by rw [sub_eq_sub_of_add_eq hu.2.2.1]; exact hsr),
        Nat.cast_zero]
      exact split_bound_nonneg hP hL hε hn hr
    have he := (hL 4 (s - r) 0).2.2.1 hsr
    have heB := le_trans (hL 4 (s - r) 0).2.2.2.2.2.2 (norm_sq_add_and_sub_le_four_mul hs hr).2
    refine ncard_le_of_split_conditions hP hε hB he.2 heB (norm_sq_add_and_sub_le_four_mul hr hs).1 (fun hpq2 => hpq2.1 + r) ?_ ?_
    · rintro ⟨p, q⟩ h1 ⟨p', q'⟩ h2 heq
      have hp : p = p' := add_right_cancel heq
      subst hp
      have hq : q = q' := add_right_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hq]
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum, -, hy, hw, hLamBound2, hLogTwo3⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      have hd := sub_eq_sub_of_add_eq hsum
      rw [hd] at o hLamBound2 hLogTwo3
      rw [add_sub_add_eq_neg_sub, dotProduct_neg, dotProduct_neg, (hL 4 (p - s) 0).2.2.2.2.1]
      refine ⟨hy, neg_ne_zero.mpr hw, primitive_dot_eq_zero hL hsr (by rw [dotProduct_comm]; exact o.1),
        by rw [primitive_dot_eq_zero hL hsr o.2.2, neg_zero], by rw [o.2.1, neg_zero], hLamBound2, hLogTwo3⟩

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
