/- Reading edition
Bounds the energy contribution from sphere quadruples where the sum vector dominates the
differences, by mapping solutions injectively into orthogonal split sets counted by the
slice hypothesis.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

namespace SumLeadEnergyBound

def orthogonalSplitSet (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    normSq4 (primitivePart y) ≤ normSq4 e ∧ normSq4 (primitivePart (z - y)) ≤ normSq4 e}

theorem le_mul_self2 (a : ℤ) : a ≤ a * a := by
  rcases le_or_gt a 0 with h | h <;> nlinarith

theorem coord_bounds_of_orthogonal_split (y z : Fin 4 → ℤ) (h : y ⬝ᵥ (z - y) = 0) (i : Fin 4) :
    -normSq4 z ≤ y i ∧ y i ≤ normSq4 z := by
  simp only [normSq4, dotProduct, Fin.sum_univ_four, Pi.sub_apply] at h ⊢
  have h₀ := le_mul_self2 (y i)
  have h₁ := le_mul_self2 (-y i)
  have hi : y i * y i ≤ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
      mul_self_nonneg (y 3)]
  constructor <;> nlinarith [mul_self_nonneg (z 0 - y 0), mul_self_nonneg (z 1 - y 1),
    mul_self_nonneg (z 2 - y 2), mul_self_nonneg (z 3 - y 3)]

theorem orthogonal_split_set_finite (e z : Fin 4 → ℤ) : (orthogonalSplitSet e z).Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-normSq4 z) (normSq4 z)).finite_toSet.subset ?_
  intro y hy
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  exact coord_bounds_of_orthogonal_split y z hy.2.2.2.2.1

theorem ncard_le_of_injOn_split {α : Type*} {C : ℝ → ℝ} (hP : orthogonalPairCountBound C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {e z : Fin 4 → ℤ} (he : content2 e = 1) (hle : normSq4 e ≤ 4 * n) (hz : normSq4 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A) (hA : ∀ x ∈ A, f x ∈ orthogonalSplitSet e z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h₁ : A.ncard ≤ (orthogonalSplitSet e z).ncard := Set.ncard_le_ncard_of_injOn f hA hf (orthogonal_split_set_finite e z)
  have h₂ : ((orthogonalSplitSet e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact hle) (by push_cast; exact hz)
  have h₃ : ((4 * n : ℕ) : ℝ) ^ ε = 4 ^ ε * (n : ℝ) ^ ε := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
  calc (A.ncard : ℝ) ≤ (orthogonalSplitSet e z).ncard := by exact_mod_cast h₁
    _ ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := h₂
    _ = C ε * 4 ^ ε * (n : ℝ) ^ ε := by rw [h₃]; ring

theorem normSq_eq_of_mem_sphere {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ spherePoints 4 n) : normSq4 x = n :=
  (Finset.mem_filter.1 hx).2

theorem normSq_add_sub_le_four_mul {n : ℕ} {p q : Fin 4 → ℤ} (hp : normSq4 p = n) (hq : normSq4 q = n) :
    normSq4 (p + q) ≤ 4 * n ∧ normSq4 (p - q) ≤ 4 * n := by
  simp only [normSq4, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply] at hp hq ⊢
  constructor <;> nlinarith [mul_self_nonneg (p 0 - q 0), mul_self_nonneg (p 1 - q 1),
    mul_self_nonneg (p 2 - q 2), mul_self_nonneg (p 3 - q 3), mul_self_nonneg (p 0 + q 0),
    mul_self_nonneg (p 1 + q 1), mul_self_nonneg (p 2 + q 2), mul_self_nonneg (p 3 + q 3)]

theorem primitive_part_content_one_and_le (hL : PrimitivePartFacts) {x : Fin 4 → ℤ} (hx : x ≠ 0) :
    content2 (primitivePart x) = 1 ∧ normSq4 (primitivePart x) ≤ normSq4 x :=
  ⟨((hL 4 x x).2.2.1 hx).2, (hL 4 x x).2.2.2.2.2.2⟩

theorem orthogonal_pair_bound_nonneg (hL : PrimitivePartFacts) {C : ℝ → ℝ} (hP : orthogonalPairCountBound C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have hx : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨he, hle⟩ := primitive_part_content_one_and_le hL hx
  have hx1 : normSq4 (![1, 0, 0, 0] : Fin 4 → ℤ) = 1 := by simp [normSq4, dotProduct, Fin.sum_univ_four]
  have h := ncard_le_of_injOn_split hP hε hn (z := 0) he (by omega) (by simp [normSq4]) (∅ : Set (Fin 4 → ℤ)) id
    (Set.injOn_empty _) (by simp)
  simpa using h

theorem ncard_le_of_primitive_split {α : Type*} (hL : PrimitivePartFacts) {C : ℝ → ℝ} (hP : orthogonalPairCountBound C) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {x z : Fin 4 → ℤ} (hx : normSq4 x ≤ 4 * n) (hz : normSq4 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hA : ∀ a ∈ A, x ≠ 0 ∧ f a ∈ orthogonalSplitSet (primitivePart x) z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  by_cases hx0 : x = 0
  · have hNonneg : A = ∅ := Set.eq_empty_of_forall_notMem fun a ha => (hA a ha).1 hx0
    rw [hNonneg, Set.ncard_empty, Nat.cast_zero]
    exact orthogonal_pair_bound_nonneg hL hP hε hn
  · obtain ⟨he, hle⟩ := primitive_part_content_one_and_le hL hx0
    exact ncard_le_of_injOn_split hP hε hn he (hle.trans hx) hz A f hf fun a ha => (hA a ha).2

theorem mem_split_set_of_orthogonal (hL : PrimitivePartFacts) {x y w z : Fin 4 → ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz : z - y = w) (h₁ : x ⬝ᵥ y = 0) (h₂ : x ⬝ᵥ w = 0) (h₃ : y ⬝ᵥ w = 0)
    (hlBound3 : normSq4 (primitivePart y) ≤ normSq4 (primitivePart x))
    (hLogAux : normSq4 (primitivePart w) ≤ normSq4 (primitivePart x)) :
    x ≠ 0 ∧ y ∈ orthogonalSplitSet (primitivePart x) z := by
  rw [orthogonalSplitSet, Set.mem_ofPred_eq, hz]
  exact ⟨hx, hy, hw, ((hL 4 x y).2.2.2.2.2.1.1 h₁).resolve_right hx,
    ((hL 4 x w).2.2.2.2.2.1.1 h₂).resolve_right hx, h₃, hlBound3, hLogAux⟩

end SumLeadEnergyBound

open SumLeadEnergyBound in
theorem sum_lead_energy_bound_holds (hS : QuadrupleSumBoundOfFiberBounds) (hO : equalSum_orthogonality) (hL :
    PrimitivePartFacts) : SumLeadEnergyBound := by
  intro C hP ε hε n a hn
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    obtain ⟨hsum, hdiff⟩ := normSq_add_sub_le_four_mul (normSq_eq_of_mem_sphere hp) (normSq_eq_of_mem_sphere hq)
    refine ncard_le_of_primitive_split hL hP hε hn (x := p + q) (z := p - q) hsum hdiff _ (fun project2 => p - project2.1) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_right_injective hxy
      exact Prod.ext h₁ (by linear_combination hy - hx - h₁)
    · rintro ⟨r, s⟩ ⟨hr, hs, he, hu, hWitness, hw, hlv, hLogAux⟩
      obtain ⟨o₁, o₂, hThirdOpposite⟩ := hO 4 n p q r s (normSq_eq_of_mem_sphere hp) (normSq_eq_of_mem_sphere hq)
          (normSq_eq_of_mem_sphere hr)
        (normSq_eq_of_mem_sphere hs) he
      exact mem_split_set_of_orthogonal hL hu hWitness hw (by linear_combination -he) o₁ o₂ hThirdOpposite hlv hLogAux
  · intro r hr s hs
    obtain ⟨hsum, hdiff⟩ := normSq_add_sub_le_four_mul (normSq_eq_of_mem_sphere hs) (normSq_eq_of_mem_sphere hr)
    refine ncard_le_of_primitive_split hL hP hε hn (x := s + r) (z := s - r) hsum hdiff _ (fun hpq2 => hpq2.1 - r) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_left_injective hxy
      exact Prod.ext h₁ (by linear_combination hx - hy - h₁)
    · rintro ⟨p, q⟩ ⟨hp, hq, he, hu, hWitness, hw, hlv, hLogAux⟩
      obtain ⟨o₁, o₂, hThirdOpposite⟩ := hO 4 n p q r s (normSq_eq_of_mem_sphere hp) (normSq_eq_of_mem_sphere hq)
          (normSq_eq_of_mem_sphere hr)
        (normSq_eq_of_mem_sphere hs) he
      have heBound2 : p + q = s + r := by linear_combination he
      refine mem_split_set_of_orthogonal hL (w := -(p - s)) (heBound2 ▸ hu) hWitness (neg_ne_zero.2 hw) (by ring) (heBound2 ▸ o₁)
        (by rw [← heBound2, dotProduct_neg, o₂, neg_zero]) (by rw [dotProduct_neg, hThirdOpposite, neg_zero]) (heBound2 ▸ hlv) ?_
      rw [(hL 4 (p - s) 0).2.2.2.2.1, ← heBound2]
      exact hLogAux

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
