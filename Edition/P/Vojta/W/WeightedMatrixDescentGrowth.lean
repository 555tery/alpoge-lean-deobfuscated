/- Reading edition
Establishes scaled weight bounds for products and powers of Witt coordinate polynomials
and derives an explicit uniform growth bound for matrix descent.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure.QuantitativeMatrixDescent
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem mem_weight_at_most_of_le14 {Q : CoordPolynomial K dep} {γ γ' : ℝ} (hQ : Q ∈ weightAtMost p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weightAtMost p dep K ω γ' := by
  rw [weightAtMost, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show indexWeight p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem weight_at_most_mul_mono {c m m' : ℕ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ weightAtMost p dep K ω ((m' * c : ℕ) : ℝ) :=
  mem_weight_at_most_of_le14 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem mul_mem_weight_at_most {c m m' : ℕ} {Q R : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ weightAtMost p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ weightAtMost p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  mem_weight_at_most_of_le14 (mul_mem_weightAtMost hQ hR) (le_of_eq (by push_cast; ring))

theorem pow_mem_weightAtMost {c m : ℕ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ weightAtMost p dep K ω ((N * m * c : ℕ) : ℝ) :=
  mem_weight_at_most_of_le14 (pow_mem_weight_le hQ N) (le_of_eq (by push_cast; ring))

theorem prod_pow_mem_weightAtMost {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → CoordPolynomial K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightAtMost p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ weightAtMost p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
      simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_mem_weight_at_most (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end ArithmeticCore.V.QuotientClosure.QuantitativeMatrixDescent

namespace ArithmeticCore.V.QuotientClosure
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial Finset ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure.QuantitativeMatrixDescent

theorem exists_uniform_bound2 : IsGrowthBound := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg imported_bound_spec F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : JetCoeffIndex K n ι, y ∈ weightAtMost p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weightAtMost p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → JetCoeffIndex K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have hSumBound6 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have hProdMem : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      weightAtMost p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    prod_pow_mem_weightAtMost _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => pow_mem_weightAtMost (u _ (imported_bound_spec i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ weightAtMost p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact weight_at_most_mul_mono (mul_mem_weight_at_most (pow_mem_weightAtMost (u _ (imported_bound_spec i).2.1) (a + G i)) (hProdMem i))
        (Nat.add_le_add (Nat.mul_one _).le (hSumBound6 i))
    · exact weight_at_most_mul_mono (pow_mem_weightAtMost (u _ (imported_bound_spec i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hEraseSumLe : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have hWeightFamily : ∀ j' : ℕ, F j' ∈ weightAtMost p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact mul_mem_weight_at_most (u _ hg) (prod_pow_mem_weightAtMost univ _ _ fun i _ => hfac j' i)
  refine ⟨weight_at_most_mul_mono (hWeightFamily _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have hBDiagonal : B j j = h j ^ a := by rw [hB]; simp
  have hBSuccAtJ : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have hBSuccOffJ : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have hFAtJ : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hBDiagonal, hR]; ring
  have hFSucc : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hBSuccAtJ, hR, prod_congr rfl hBSuccOffJ]; ring
  have hWEq5 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have hRWeight : R ∈ weightAtMost p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact weight_at_most_mul_mono (mul_mem_weight_at_most (u _ hg) (prod_pow_mem_weightAtMost _ _ _ fun i _ => hfac j i)) (by omega)
  have hWWeight : W ∈ weightAtMost p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact weight_at_most_mul_mono (hProdMem j) ((hSumBound6 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ weightAtMost p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (mul_mem_weight_at_most (u _ (imported_bound_spec j).2.2.1) (u _ (imported_bound_spec j).1))
      (mul_mem_weight_at_most (u _ (imported_bound_spec j).2.2.2.1) (u _ (imported_bound_spec j).2.2.2.2.1))
  have hNLeS : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hProdMemT : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hSubMemT : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (imported_bound_spec j).2.2.2.2.2))
  have hRMulPowMemT : R * h j ^ a ∈ T := by rw [← hFAtJ]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hGeomSumMul := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hFSucc]; linear_combination (-(R * W)) * hGeomSumMul
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul hSubMemT ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        weightAtMost p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have upperScaleNN := mem_range.1 hi
      exact weight_at_most_mul_mono (mul_mem_weight_at_most (pow_mem_weightAtMost (u _ (imported_bound_spec j).2.1) i) (pow_mem_weightAtMost hxm _))
        (by omega)
    exact weight_at_most_mul_mono (mul_mem_weight_at_most (mul_mem_weight_at_most hRWeight hWWeight) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : JetCoeffIndex K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ weightAtMost p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      mul_mem_weight_at_most (u _ (imported_bound_spec j).2.2.2.1) (u _ (imported_bound_spec j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul hRMulPowMemT ?_
      exact weight_at_most_mul_mono (mul_mem_weight_at_most (mul_mem_weight_at_most (mul_mem_weight_at_most hWWeight
        (pow_mem_weightAtMost (u _ (imported_bound_spec j).2.2.1) _)) (pow_mem_weightAtMost (u _ (imported_bound_spec j).1) r)) (pow_mem_weightAtMost hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← hWEq5]
      refine Submodule.mul_mem_mul hProdMemT ?_
      have hMulWeight : t j * h j ∈ weightAtMost p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        mul_mem_weight_at_most (u _ (imported_bound_spec j).2.2.1) (u _ (imported_bound_spec j).1)
      exact weight_at_most_mul_mono (mul_mem_weight_at_most (mul_mem_weight_at_most (mul_mem_weight_at_most hRWeight (pow_mem_weightAtMost hMulWeight m))
        (pow_mem_weightAtMost (u _ (imported_bound_spec j).2.2.2.1) s)) (pow_mem_weightAtMost (u _ (imported_bound_spec j).2.2.2.2.1) _))
        (by omega)

end ArithmeticCore.V.QuotientClosure
