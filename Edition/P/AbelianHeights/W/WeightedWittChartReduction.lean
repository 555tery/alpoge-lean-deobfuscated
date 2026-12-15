/- Reading edition
Develops degree and weight bounds for reducing length-two Witt polynomials modulo chart
equations, tracking how coordinate multiplication and denominator powers affect the
bounds.
-/

module
public import P.AbelianHeights.W.WittFirstCoordinateExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

namespace WittChartReduction2

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι)

def boundedEquationCombinations (γ : ℝ) : Set (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :=
  {F | ∃ B : V.dependent → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
    (∀ i, B i ∈ weightAtMost p _ _ 1 γ) ∧ F = ∑ i, B i * (V.differenceChartEquations p i).coeff 1}

omit [Fintype ι] in
theorem zero_mem_nilpotent_witt_ideal (γ : ℝ) : 0 ∈ boundedEquationCombinations p V γ :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

omit [Fintype ι] in
theorem add_mem_nilpotent_witt_ideal {γ : ℝ} {F G : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : F ∈ boundedEquationCombinations p V γ) (hG : G ∈ boundedEquationCombinations p V γ) :
    F + G ∈ boundedEquationCombinations p V γ := by
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨B', hB', rfl⟩ := hG
  exact ⟨B + B', fun i => Submodule.add_mem _ (hB i) (hB' i),
    by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Fintype ι] in
theorem nilpotent_witt_ideal_mono {γ γ' : ℝ} (h : γ ≤ γ') {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : F ∈ boundedEquationCombinations p V γ) : F ∈ boundedEquationCombinations p V γ' := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨B, fun i => mem_weight_at_most_mono9 (hB i) h, rfl⟩

omit [Fintype ι] in
theorem mul_mem_nilpotent_witt_ideal {γ γ' : ℝ} {G F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hG : G ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 γ') (hF : F ∈ boundedEquationCombinations p V γ) :
    G * F ∈ boundedEquationCombinations p V (γ' + γ) := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨fun i => G * B i, fun i => mul_mem_weightAtMost hG (hB i), by simp [Finset.mul_sum, mul_assoc]⟩

def IsBoundedIndependentPolynomial (s N : ℕ) (Q : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))) : Prop :=
  ∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ s ∧ (Q.coeff m).totalDegree ≤ N

omit [Fintype ι] in
theorem IsBoundedIndependentPolynomial.mono {s s' N N' : ℕ}
    {Q : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))}
    (h : IsBoundedIndependentPolynomial p V s N Q) (hs : s ≤ s') (hN : N ≤ N') : IsBoundedIndependentPolynomial p V s' N' Q :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.1.trans hs, (h m hm).2.2.trans hN⟩

omit [Fintype ι] in
theorem IsBoundedIndependentPolynomial.add {s N : ℕ} {Q Q' : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))}
    (h : IsBoundedIndependentPolynomial p V s N Q) (h' : IsBoundedIndependentPolynomial p V s N Q') : IsBoundedIndependentPolynomial p V s N (Q + Q') := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · by_cases hm' : m ∈ Q'.support
    · exact ⟨(h m hm).1, (h m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm).2.2 (h' m hm').2.2)⟩
    · rw [notMem_support_iff.1 hm', add_zero]
      exact h m hm
  · by_cases hm' : m ∈ Q.support
    · exact ⟨(h' m hm).1, (h' m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm').2.2 (h' m hm).2.2)⟩
    · rw [notMem_support_iff.1 hm', zero_add]
      exact h' m hm

omit [Fintype ι] in
theorem IsBoundedIndependentPolynomial.mul {s s' N N' : ℕ}
    {Q Q' : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))}
    (h : IsBoundedIndependentPolynomial p V s N Q) (h' : IsBoundedIndependentPolynomial p V s' N' Q') :
    IsBoundedIndependentPolynomial p V (s + s') (N + N') (Q * Q') := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q Q' hm)
  refine ⟨fun j hj => by simp [(h a ha).1 j hj, (h' b hb).1 j hj], ?_, ?_⟩
  · rw [map_add]
    exact Nat.add_le_add (h a ha).2.1 (h' b hb).2.1
  · rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    by_cases hx1 : x.1 ∈ Q.support
    · by_cases hx2 : x.2 ∈ Q'.support
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ hx1).2.2 (h' _ hx2).2.2)
      · rw [notMem_support_iff.1 hx2, mul_zero, totalDegree_zero]
        exact Nat.zero_le _
    · rw [notMem_support_iff.1 hx1, zero_mul, totalDegree_zero]
      exact Nat.zero_le _

omit [Fintype ι] in
theorem regular_at_infinity_C (g : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)) :
    IsBoundedIndependentPolynomial p V 0 g.totalDegree (C g) := by
  intro m hm
  obtain rfl : m = 0 := by
    by_contra hNonzero
    exact mem_support_iff.1 hm (by simp [coeff_C, Ne.symm hNonzero])
  exact ⟨fun _ _ => rfl, by simp, by simp [coeff_C]⟩

omit [Fintype ι] in
theorem regular_at_infinity_X {l : ι} (hl : l ∉ V.dependent) :
    IsBoundedIndependentPolynomial p V 1 0 (X l : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine ⟨fun j hj => ?_, by simp, ?_⟩
  · have hlj : l ≠ j := fun h => hl (h ▸ hj)
    simp [hlj]
  · simp

omit [Fintype ι] in
theorem witt_eval_mem_weight_at_most {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))}
    (h : IsBoundedIndependentPolynomial p V s N Q) :
    twoLevelEval _ Q ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 ((N : ℝ) / p + s) := by
  rw [twoLevelEval_eq_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine mem_weight_at_most_mono9 (mul_mem_weightAtMost (baseEmbedding_mem_weight p _ _) (eisensteinMonomial_mem_weight p _ m)) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((Q.coeff m).totalDegree : ℝ) ≤ N := by exact_mod_cast (h m hm).2.2
  have h2 : ((m.degree : ℕ) : ℝ) ≤ s := by exact_mod_cast (h m hm).2.1
  have h3 : ((Q.coeff m).totalDegree : ℝ) / p ≤ N / p := div_le_div_of_nonneg_right h1 hp0.le
  linarith

def HasBoundedWittReduction (s N : ℕ) (κ : ℝ) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) : Prop :=
  ∃ Q, IsBoundedIndependentPolynomial p V s N Q ∧ V.frobeniusDelta p ^ s * F - twoLevelEval _ Q ∈ boundedEquationCombinations p V κ

omit [Fintype ι] in
theorem HasBoundedWittReduction.of_le2 {s N N' : ℕ} {κ κ' : ℝ} {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : HasBoundedWittReduction p V s N κ F) (hN : N ≤ N') (hκ : κ ≤ κ') : HasBoundedWittReduction p V s N' κ' F := by
  obtain ⟨Q, hQ, hF⟩ := h
  exact ⟨Q, IsBoundedIndependentPolynomial.mono p V hQ le_rfl hN, nilpotent_witt_ideal_mono p V hκ hF⟩

omit [Fintype ι] in
theorem witt_reduction_one : HasBoundedWittReduction p V 0 0 0 1 := by
  refine ⟨C 1, IsBoundedIndependentPolynomial.mono p V (regular_at_infinity_C p V 1) le_rfl (by simp), ?_⟩
  simpa [twoLevelEval] using zero_mem_nilpotent_witt_ideal p V 0

omit [Fintype ι] [DecidableEq ι] in
theorem witt_eval_C (K : Type) [CommRing K] (g : MvPolynomial ι K) :
    twoLevelEval K (C g) = baseEmbedding2 K g := by
  simp [twoLevelEval]

omit [Fintype ι] [DecidableEq ι] in
theorem base_variable_mem_weight_at_most (l : ι) :
    (X (zeroWittCoordIdx3 l) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (1 / p) := by
  have h := baseEmbedding_mem_weight p (PrimeCoordinates.PrimeFieldClosure p) (X l)
  simpa [baseEmbedding2] using h

omit [Fintype ι] [DecidableEq ι] in
theorem second_variable_mem_weight_at_most (l : ι) :
    (X (fiberCoordinate l) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
  have h := eisensteinMonomial_mem_weight p (PrimeCoordinates.PrimeFieldClosure p) (Finsupp.single l 1)
  simpa [firstWittCoordMonomial, Finsupp.prod_single_index] using h

omit [Fintype ι] in
theorem frobenius_delta_mem_weight_at_most :
    V.frobeniusDelta p ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 V.Δ.totalDegree := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [frobeniusDelta_eq_pow]
  refine mem_weight_at_most_mono9 (pow_mem_weight_le (baseEmbedding_mem_weight p _ _) p) ?_
  have : (((map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ).totalDegree : ℕ) : ℝ) ≤
      V.Δ.totalDegree := by exact_mod_cast total_degree_map_le14 _ _
  rw [mul_div_assoc', div_le_iff₀ hp0]
  nlinarith

omit [Fintype ι] in
theorem HasBoundedWittReduction.base_variable_mul {s N : ℕ} {κ : ℝ} {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : HasBoundedWittReduction p V s N κ F) (l : ι) :
    HasBoundedWittReduction p V s (N + 1) (κ + 1 / p) (X (zeroWittCoordIdx3 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (X l) * Q,
    IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.mul p V (regular_at_infinity_C p V (X l)) hQ) (by omega) (by simp; omega),
    ?_⟩
  have e : V.frobeniusDelta p ^ s * (X (zeroWittCoordIdx3 l) * F) - twoLevelEval _ (C (X l) * Q) =
      X (zeroWittCoordIdx3 l) * (V.frobeniusDelta p ^ s * F - twoLevelEval _ Q) := by
    rw [map_mul, witt_eval_C]
    simp only [baseEmbedding2, aeval_X]
    ring
  rw [e, add_comm κ]
  exact mul_mem_nilpotent_witt_ideal p V (base_variable_mem_weight_at_most p l) hF

omit [Fintype ι] in
theorem HasBoundedWittReduction.second_variable_mul {s N M : ℕ} {κ integerShift R : ℝ}
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} (h : HasBoundedWittReduction p V s N κ F) (hκ : 0 ≤ κ)
    (hKappaNonneg10 : 0 ≤ integerShift) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)))
    (hL : IsBoundedIndependentPolynomial p V 1 M L)
    (hI : V.frobeniusDelta p * X (fiberCoordinate l) - twoLevelEval _ L ∈ boundedEquationCombinations p V integerShift)
    (hR : (N : ℝ) / p + s ≤ R) :
    HasBoundedWittReduction p V (s + 1) (M + N) (κ + (integerShift + V.Δ.totalDegree + 1 + R))
      (X (fiberCoordinate l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨L * Q, IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.mul p V hL hQ) (by omega) le_rfl, ?_⟩
  have e : V.frobeniusDelta p ^ (s + 1) * (X (fiberCoordinate l) * F) - twoLevelEval _ (L * Q) =
      (V.frobeniusDelta p * X (fiberCoordinate l)) * (V.frobeniusDelta p ^ s * F - twoLevelEval _ Q) +
        twoLevelEval _ Q * (V.frobeniusDelta p * X (fiberCoordinate l) - twoLevelEval _ L) := by
    rw [map_mul]
    ring
  rw [e]
  have hDiscNeZero : (0 : ℝ) ≤ V.Δ.totalDegree := by positivity
  have hSizePos2 : (0 : ℝ) ≤ R := le_trans (by positivity) hR
  refine add_mem_nilpotent_witt_ideal p V (nilpotent_witt_ideal_mono p V ?_
    (mul_mem_nilpotent_witt_ideal p V (mul_mem_weightAtMost (frobenius_delta_mem_weight_at_most p V) (second_variable_mem_weight_at_most p l)) hF))
    (nilpotent_witt_ideal_mono p V ?_ (mul_mem_nilpotent_witt_ideal p V (witt_eval_mem_weight_at_most p V hQ) hI))
  · linarith
  · linarith

omit [Fintype ι] in
theorem HasBoundedWittReduction.raise_order_of_vanishing {s N : ℕ} {κ : ℝ} {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : HasBoundedWittReduction p V s N κ F) :
    HasBoundedWittReduction p V (s + 1) (p * V.Δ.totalDegree + N) (V.Δ.totalDegree + κ) F := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ ^ p) * Q,
    IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.mul p V (regular_at_infinity_C p V _) hQ) (by omega) ?_, ?_⟩
  · refine Nat.add_le_add_right ((totalDegree_pow _ _).trans ?_) _
    exact Nat.mul_le_mul_left _ (total_degree_map_le14 _ _)
  · have e : V.frobeniusDelta p ^ (s + 1) * F -
        twoLevelEval _ (C (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ ^ p) * Q) =
        V.frobeniusDelta p * (V.frobeniusDelta p ^ s * F - twoLevelEval _ Q) := by
      rw [map_mul, witt_eval_C, map_pow, ← frobeniusDelta_eq_pow]
      ring
    rw [e]
    exact mul_mem_nilpotent_witt_ideal p V (frobenius_delta_mem_weight_at_most p V) hF

omit [Fintype ι] in
theorem IsBoundedIndependentPolynomial.neg2 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))}
    (h : IsBoundedIndependentPolynomial p V s N Q) : IsBoundedIndependentPolynomial p V s N (-Q) := by
  intro m hm
  rw [support_neg] at hm
  rw [coeff_neg, totalDegree_neg]
  exact h m hm

omit [Fintype ι] in
theorem IsBoundedIndependentPolynomial.sum2 {s N : ℕ} {α : Type} (t : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)))
    (h : ∀ a ∈ t, IsBoundedIndependentPolynomial p V s N (f a)) : IsBoundedIndependentPolynomial p V s N (∑ a ∈ t, f a) :=
  Finset.sum_induction f (IsBoundedIndependentPolynomial p V s N) (fun _ _ => IsBoundedIndependentPolynomial.add p V)
    (fun m hm => by simp at hm) h

omit [Fintype ι] in
theorem HasBoundedWittReduction.base_variable_pow_mul {s N : ℕ} {κ : ℝ} {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : HasBoundedWittReduction p V s N κ F) (l : ι) (e : ℕ) :
    HasBoundedWittReduction p V s (N + e) (κ + e / p) (X (zeroWittCoordIdx3 l) ^ e * F) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have h1 := HasBoundedWittReduction.base_variable_mul p V ih l
    rw [pow_succ', mul_assoc]
    refine HasBoundedWittReduction.of_le2 p V h1 (by omega) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem HasBoundedWittReduction.second_variable_pow_mul {s N M : ℕ} {κ integerShift R : ℝ}
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} (h : HasBoundedWittReduction p V s N κ F) (hκ : 0 ≤ κ)
    (hKappaNonneg10 : 0 ≤ integerShift) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)))
    (hL : IsBoundedIndependentPolynomial p V 1 M L)
    (hI : V.frobeniusDelta p * X (fiberCoordinate l) - twoLevelEval _ L ∈ boundedEquationCombinations p V integerShift) (e : ℕ)
    (hR : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R) :
    HasBoundedWittReduction p V (s + e) (N + e * M) (κ + e * (integerShift + V.Δ.totalDegree + 1 + R))
      (X (fiberCoordinate l) ^ e * F) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hSizePos2 : 0 ≤ R := le_trans (by positivity) hR
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hR' : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R := by
      refine le_trans ?_ hR
      have : ((N + e * M : ℕ) : ℝ) ≤ ((N + (e + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : N + e * M ≤ N + (e + 1) * M)
      have := div_le_div_of_nonneg_right this hp0.le
      push_cast at this ⊢
      linarith
    have hκ' : 0 ≤ κ + e * (integerShift + V.Δ.totalDegree + 1 + R) := by positivity
    have h1 := HasBoundedWittReduction.second_variable_mul (R := R) p V (ih hR') hκ' hKappaNonneg10 l L hL hI
      (by push_cast at hR' ⊢; linarith)
    rw [pow_succ', mul_assoc, show s + (e + 1) = s + e + 1 by omega]
    refine HasBoundedWittReduction.of_le2 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem HasBoundedWittReduction.raise_denominator_power {s N : ℕ} {κ : ℝ} {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (h : HasBoundedWittReduction p V s N κ F) (t : ℕ) :
    HasBoundedWittReduction p V (s + t) (N + t * (p * V.Δ.totalDegree)) (κ + t * V.Δ.totalDegree) F := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := HasBoundedWittReduction.raise_order_of_vanishing p V ih
    rw [show s + (t + 1) = s + t + 1 by omega]
    refine HasBoundedWittReduction.of_le2 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem witt_reduction_zero (s N : ℕ) (κ : ℝ) : HasBoundedWittReduction p V s N κ 0 := by
  refine ⟨0, fun m hm => by simp at hm, ?_⟩
  simpa using zero_mem_nilpotent_witt_ideal p V κ

omit [Fintype ι] in
theorem HasBoundedWittReduction.add {s N : ℕ} {κ : ℝ} {F G : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : HasBoundedWittReduction p V s N κ F) (hG : HasBoundedWittReduction p V s N κ G) : HasBoundedWittReduction p V s N κ (F + G) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  obtain ⟨Q', hQ', h2⟩ := hG
  refine ⟨Q + Q', IsBoundedIndependentPolynomial.add p V hQ hQ', ?_⟩
  have e : V.frobeniusDelta p ^ s * (F + G) - twoLevelEval _ (Q + Q') =
      (V.frobeniusDelta p ^ s * F - twoLevelEval _ Q) + (V.frobeniusDelta p ^ s * G - twoLevelEval _ Q') := by
    rw [map_add]
    ring
  rw [e]
  exact add_mem_nilpotent_witt_ideal p V h1 h2

omit [Fintype ι] in
theorem HasBoundedWittReduction.const_mul3 {s N : ℕ} {κ : ℝ} {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : HasBoundedWittReduction p V s N κ F) (c : PrimeCoordinates.PrimeFieldClosure p) : HasBoundedWittReduction p V s N κ (C c * F) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  refine ⟨C (C c) * Q, IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.mul p V (regular_at_infinity_C p V (C c)) hQ)
    (by omega) (by simp), ?_⟩
  have e : V.frobeniusDelta p ^ s * (C c * F) - twoLevelEval _ (C (C c) * Q) =
      C c * (V.frobeniusDelta p ^ s * F - twoLevelEval _ Q) := by
    rw [map_mul, witt_eval_C]
    simp only [baseEmbedding2, aeval_C, algebraMap_eq]
    ring
  rw [e]
  have hc : (C c : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 0 := by
    have h2 := baseEmbedding_mem_weight (ι := ι) p (PrimeCoordinates.PrimeFieldClosure p) (C c)
    simpa [baseEmbedding2] using h2
  simpa using mul_mem_nilpotent_witt_ideal p V hc h1

def secondCoordinateDegree (a : WittMultiIndex (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : CoordIndex (fun _ : ι => 2) => v.1.2) a

def baseCoordinateDegree (a : WittMultiIndex (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : CoordIndex (fun _ : ι => 2) => 1 - v.1.2) a

omit [Fintype ι] [DecidableEq ι] in
theorem index_weight_eq_coordinate_degrees (a : WittMultiIndex (fun _ : ι => 2)) :
    indexWeight p 1 a = (baseCoordinateDegree a : ℝ) / p + secondCoordinateDegree a := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction with
  | zero => simp [indexWeight, baseCoordinateDegree, secondCoordinateDegree]
  | single_add v e a _ _ ih =>
    have h1 : indexWeight p 1 (Finsupp.single v e + a) = indexWeight p 1 (Finsupp.single v e) + indexWeight p 1 a :=
      map_add _ _ _
    have e1 : secondCoordinateDegree (Finsupp.single v e + a) = e * v.1.2 + secondCoordinateDegree a := by
      rw [secondCoordinateDegree, secondCoordinateDegree, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : baseCoordinateDegree (Finsupp.single v e + a) = e * (1 - v.1.2) + baseCoordinateDegree a := by
      rw [baseCoordinateDegree, baseCoordinateDegree, map_add, Finsupp.weight_single, smul_eq_mul]
    have e3 : indexWeight p 1 (Finsupp.single v e) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ 2) := by
      rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
      simp [coordWeight]
    rw [h1, ih, e1, e2, e3]
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · push_cast
      field_simp
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_lift_eq_base_map_pow (g : MvPolynomial ι ℤ) :
    wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) g) =
      baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) g ^ p) := by
  induction g using MvPolynomial.induction_on with
  | C n =>
    have hn : ((n : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))) ^ p = n := by
      rw [← frobenius_def, map_intCast]
    simp [baseEmbedding2, hn]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, add_pow_char, map_add]
  | mul_X f l hf =>
    rw [map_mul, map_mul, hf, mul_pow, map_mul]
    congr 1
    simp [wittFrobeniusSubstitution, wittVariables, baseEmbedding2, zeroWittCoordIdx3]

end WittChartReduction2

end ArithmeticCore.AbelianHeights2
