/- Reading edition
Establishes weight bounds for powers and finite products of Witt coordinate polynomials
and introduces a uniform bound for families satisfying polynomial relations modulo a
submodule.
-/

import P.ExplicitBounds.P.PeriodTransferConditions

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial Finset
open ArithBounds.Construction6 (TruncWittPoly)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem mem_weight_at_most_mono3 {Q : CoordPolynomial K dep} {γ γ' : ℝ} (hQ : Q ∈ weightAtMost p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weightAtMost p dep K ω γ' := by
  rw [weightAtMost, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show indexWeight p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem mem_weight_at_most_mul_mono {c m m' : ℕ} {Q : CoordPolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ weightAtMost p dep K ω ((m' * c : ℕ) : ℝ) :=
  mem_weight_at_most_mono3 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem mul_mem_weight_at_most_add_mul {c m m' : ℕ} {Q R : CoordPolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ weightAtMost p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ weightAtMost p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  mem_weight_at_most_mono3 (mul_mem_weightAtMost hQ hR) (le_of_eq (by push_cast; ring))

theorem pow_mem_weight_at_most_mul {c m : ℕ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ weightAtMost p dep K ω ((N * m * c : ℕ) : ℝ) :=
  mem_weight_at_most_mono3 (pow_mem_weight_le hQ N) (le_of_eq (by push_cast; ring))

theorem prod_mem_weight_at_most_sum_mul {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → CoordPolynomial K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightAtMost p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ weightAtMost p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_mem_weight_at_most_add_mul (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem exists_uniform_weight_bound_of_relations (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (TruncWittPoly K n ι)) (g : TruncWittPoly K n ι)
    (h ℓ t w v : Fin d → TruncWittPoly K n ι),
    g ∈ weightAtMost p _ K 1 c →
    (∀ i, h i ∈ weightAtMost p _ K 1 c ∧ ℓ i ∈ weightAtMost p _ K 1 c ∧ t i ∈ weightAtMost p _ K 1 c ∧ w i ∈ weightAtMost p _ K 1 c ∧
      v i ∈ weightAtMost p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → TruncWittPoly K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ weightAtMost p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        weightAtMost p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hCoeffs F j
  have hc : ∀ y : TruncWittPoly K n ι, y ∈ weightAtMost p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weightAtMost p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw hWitness hI using hCoeffs
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace hWitness := fun i => hc _ (hWitness i)
  set B : ℕ → Fin d → TruncWittPoly K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have hSumLe : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have hProdMem : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      weightAtMost p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    prod_mem_weight_at_most_sum_mul _ _ _ fun i' _ => pow_mem_weight_at_most_mul (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ weightAtMost p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact mem_weight_at_most_mul_mono (mul_mem_weight_at_most_add_mul (pow_mem_weight_at_most_mul (hℓ i) (a + G i)) (hProdMem i))
        (by have := hSumLe i; omega)
    · exact mem_weight_at_most_mul_mono (pow_mem_weight_at_most_mul (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hSumEraseLe : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨mem_weight_at_most_mul_mono (mul_mem_weight_at_most_add_mul hg (prod_mem_weight_at_most_sum_mul univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have hBStable : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have hFj : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have hFSucc : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl hBStable]; simp [hB]; ring
  have hProdPow : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have hRMem : R ∈ weightAtMost p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    mem_weight_at_most_mul_mono (mul_mem_weight_at_most_add_mul hg (prod_mem_weight_at_most_sum_mul _ _ _ fun i _ => hfac j i)) (by omega)
  have hWMem : W ∈ weightAtMost p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    mem_weight_at_most_mul_mono (hProdMem j) (by have := hSumLe j; have := he j; omega)
  have hTH := mul_mem_weight_at_most_add_mul (ht j) (hh j)
  have hwv := mul_mem_weight_at_most_add_mul (hw j) (hWitness j)
  have hxm : x ∈ weightAtMost p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ hTH hwv
  have hNLeS : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hProdMemT : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hEllMemT : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have hRMemT : R * h j ^ a ∈ T := hFj ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hFSucc]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul hEllMemT ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        weightAtMost p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => mem_weight_at_most_mul_mono
        (mul_mem_weight_at_most_add_mul (pow_mem_weight_at_most_mul (hℓ j) i) (pow_mem_weight_at_most_mul hxm _))
        (by have := mem_range.1 hi; omega)
    exact mem_weight_at_most_mul_mono (mul_mem_weight_at_most_add_mul (mul_mem_weight_at_most_add_mul hRMem hWMem) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : TruncWittPoly K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul hRMemT <| mem_weight_at_most_mul_mono
      (mul_mem_weight_at_most_add_mul (mul_mem_weight_at_most_add_mul (mul_mem_weight_at_most_add_mul hWMem
          (pow_mem_weight_at_most_mul (ht j) _))
        (pow_mem_weight_at_most_mul (hh j) r)) (pow_mem_weight_at_most_mul hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← hProdPow]
    exact Submodule.mul_mem_mul hProdMemT <| mem_weight_at_most_mul_mono
      (mul_mem_weight_at_most_add_mul (mul_mem_weight_at_most_add_mul (mul_mem_weight_at_most_add_mul hRMem
          (pow_mem_weight_at_most_mul hTH m))
        (pow_mem_weight_at_most_mul (hw j) s)) (pow_mem_weight_at_most_mul (hWitness j) _)) (by omega)

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
