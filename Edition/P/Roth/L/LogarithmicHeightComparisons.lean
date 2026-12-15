/- Reading edition
Relates projective and affine logarithmic heights to the normalized library height, proves
single-coordinate and subadditivity bounds, and uses them to bound heights in a minimal
vanishing subsum of S-unit terms.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem affineHeight_eq_logHeight_div {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    absoluteLogProjectiveHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [absoluteLogProjectiveHeight, relativeMultiplicativeHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem formHeight_eq_logHeight_cons {n : ℕ} (l : Fin n → K) :
    formHeight2 l = Height.logHeight (Fin.cons 1 l : Fin (n + 1) → K) / (Module.finrank ℚ K : ℝ) :=
  affineHeight_eq_logHeight_div _ fun h => one_ne_zero (congrFun h 0)

private theorem formHeight_nonneg3 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight2 l := by
  rw [formHeight_eq_logHeight_cons]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem formHeight_single_eq (t : K) :
    formHeight2 ![t] = Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) := by
  have h : (Fin.cons 1 ![t] : Fin 2 → K) = ![1, t] := rfl
  rw [formHeight_eq_logHeight_cons, h, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]

private theorem formHeight_single_le {m : ℕ} (x : Fin m → K) (i : Fin m) :
    formHeight2 ![x i] ≤ formHeight2 x := by
  rw [formHeight_eq_logHeight_cons, formHeight_eq_logHeight_cons]
  have h : (Fin.cons 1 ![x i] : Fin 2 → K) =
      (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![0, i.succ] := by
    funext p
    fin_cases p <;> rfl
  rw [h]
  gcongr
  exact Height.logHeight_comp_le _ _

private theorem formHeight_le_sum_single {m : ℕ} (t : Fin m → K) : formHeight2 t ≤ ∑ i, formHeight2 ![t i] := by
  simp only [formHeight_eq_logHeight_cons]
  rw [← Finset.sum_div]
  gcongr
  let y : Fin m → Fin 2 → K := fun i => ![1, t i]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h 0)
  have key := Height.logHeight_fun_prod_eq hy
  let g : Fin (m + 1) → Fin m → Fin 2 :=
    Fin.cons (fun _ => 0) fun i k => if k = i then 1 else 0
  have hcomp : (Fin.cons 1 t : Fin (m + 1) → K) =
      (fun I : Fin m → Fin 2 => ∏ a, y a (I a)) ∘ g := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [g, y]
    · simp only [Function.comp_apply, g, Fin.cons_succ]
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [y, hk]) (by simp)]
      simp [y]
  have hsum : ∑ i, Height.logHeight (Fin.cons 1 ![t i] : Fin 2 → K) =
      ∑ a, Height.logHeight (y a) := rfl
  rw [hsum, ← key, hcomp]
  exact Height.logHeight_comp_le _ _

private theorem log_abs_discr_nonneg29 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem log_placesNormProduct_nonneg (T : Finset (FinitePlace K)) : 0 ≤ Real.log (placesNormProduct T) := by
  unfold placesNormProduct
  rw [← Nat.cast_prod]
  exact Real.log_natCast_nonneg _

theorem minimal_subsum_height_bound (A : ℕ → ℕ → ℕ) : NormalizedHeightBoundReduction A := by
  intro hA K _ _ d hd T r a x I j₀ hjZero hx₀ hunit hMin j hj
  obtain ⟨-, hProdNe, hsum, hsub⟩ := hMin
  have ha₀ : a j₀ ≠ 0 := left_ne_zero_of_mul (hProdNe j₀ hjZero)
  have hLogDiscr : 0 ≤ Real.log |(discr K : ℝ)| := log_abs_discr_nonneg29
  have hL2 : 0 ≤ Real.log (placesNormProduct T) := log_placesNormProduct_nonneg T
  have hS : 0 ≤ ∑ j' ∈ I, formHeight2 ![a j' / a j₀] :=
    Finset.sum_nonneg fun _ _ => formHeight_nonneg3 _
  have hANonneg : (0 : ℝ) ≤ (A (I.card - 1) d : ℝ) := Nat.cast_nonneg _
  by_cases hJ3 : j = j₀
  · subst hJ3
    rw [hx₀, formHeight_single_eq, Height.logHeight₁_one, zero_div]
    exact mul_nonneg hANonneg (by linarith)
  have hjm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hJ3, hj⟩
  set m := I.card - 1
  have hCard : (I.erase j₀).card = m := Finset.card_erase_of_mem hjZero
  let e : Fin m ≃ ↥(I.erase j₀) := ((I.erase j₀).equivFinOfCardEq hCard).symm
  have hSumReindex : ∀ {M : Type} [AddCommMonoid M] (g : Fin r → M),
      ∑ i, g (e i) = ∑ j ∈ I.erase j₀, g j := fun g => by
    rw [← Finset.sum_coe_sort (I.erase j₀)]
    exact e.sum_comp (fun j => g j)
  let a' : Fin m → K := fun i => -(a (e i) / a j₀)
  let x' : Fin m → K := fun i => x (e i)
  have hUnit : ∀ i, isUnitOutside T (x' i) :=
    fun i => hunit _ (Finset.mem_of_mem_erase (e i).2)
  have hSumEq : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
    have h := Finset.add_sum_erase I (fun j => a j * x j) hjZero
    rw [hsum, hx₀, mul_one] at h
    linear_combination h
  have heq : ∑ i, a' i * x' i = 1 := by
    calc ∑ i, a' i * x' i = ∑ j ∈ I.erase j₀, -(a j / a j₀) * x j :=
          hSumReindex fun j => -(a j / a j₀) * x j
      _ = -(∑ j ∈ I.erase j₀, a j * x j) / a j₀ := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [hSumEq, neg_neg, div_self ha₀]
  have hSubsumNe : ∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a' i * x' i ≠ 0 := by
    intro J hJNonempty
    let f : Fin m ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hMapSub : J.map f ⊆ I.erase j₀ := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
      exact (e i).2
    have hne' := hsub _ (hMapSub.trans_ssubset (Finset.erase_ssubset hjZero)) (hJNonempty.map)
    rw [Finset.sum_map] at hne'
    have h : ∑ i ∈ J, a' i * x' i = -(∑ i ∈ J, a (f i) * x (f i)) / a j₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [a', x', f]; simp; ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 hne') ha₀
  have hB := hA m d K hd T a' x' hUnit heq hSubsumNe
  have ha' : formHeight2 a' ≤ ∑ j' ∈ I, formHeight2 ![a j' / a j₀] := by
    calc formHeight2 a' ≤ ∑ i, formHeight2 ![a' i] := formHeight_le_sum_single a'
      _ = ∑ i, formHeight2 ![a (e i) / a j₀] := Finset.sum_congr rfl fun i _ => by
          simp only [a', formHeight_single_eq, Height.logHeight₁_neg]
      _ = ∑ j ∈ I.erase j₀, formHeight2 ![a j / a j₀] := hSumReindex fun j => formHeight2 ![a j / a j₀]
      _ ≤ ∑ j' ∈ I, formHeight2 ![a j' / a j₀] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => formHeight_nonneg3 _
  have hxj : x' (e.symm ⟨j, hjm⟩) = x j := by simp [x']
  calc formHeight2 ![x j] ≤ formHeight2 x' := hxj ▸ formHeight_single_le x' (e.symm ⟨j, hjm⟩)
    _ ≤ (A m d : ℝ) * (1 + formHeight2 a' + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T)) := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hANonneg

end ArithmeticCore.Roth2.Subspace2
