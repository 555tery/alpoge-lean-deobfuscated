/- Reading edition
Combines weighted degree estimates, filtration bounds for matrix evaluations, and powers
of initial Witt coefficients to establish the rescaling transition matrix bound.
-/

import P.Arithmetic.W.WittRescalingTransitionReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

private lemma sum_slotDegree_eq_weight3 {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : WittMultiIndex fun _ : κ => n) :
    ∑ k, slotDegree p I k = Finsupp.weight (fun v : CoordIndex fun _ : κ => n => p ^ v.1.2) I := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma index_weight_mul_pow_eq_weight {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : WittMultiIndex fun _ : ζ => m + 1) :
    indexWeight p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : CoordIndex fun _ : ζ => m + 1 => p ^ v.1.2) b : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma two_mul_weight_le_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : WittMultiIndex fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : CoordIndex fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hWitness : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma matrix_eval_mem_filtration (hS : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (hWitness : ∀ l a, WittWeightBound p K (m + 1) w (C : ℕ) (v l a)) (I : WittMultiIndex fun _ : κ => m + 1)
    (M : JetCoeffIndex K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, slotDegree p b (i, k) = slotDegree p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ evalSpace p K (m + 1) w
      (C * ((Finsupp.weight (fun z : CoordIndex fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m)) := by
  have hPowPos7 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have hdeg : M ∈ weightAtMost p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : CoordIndex fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [weightAtMost, mem_restrictSupport_iff]
    intro b hb
    have h1 := index_weight_mul_pow_eq_weight (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : CoordIndex fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : CoordIndex fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← sum_slotDegree_eq_weight3, ← sum_slotDegree_eq_weight3, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change indexWeight p 1 b ≤ _
    rw [le_div_iff₀ hPowPos7, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ evalSpace p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : CoordIndex fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem hdeg
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => hWitness q.1 q.2) hmem

private lemma pow_mem_evaluatedFiltration (hS : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ evalSpace p K n w a) (r : ℕ) : z ^ r ∈ evalSpace p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring


private lemma coeff_zero_pow_mem_filtration (hS : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : WittWeightBound p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ evalSpace p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := pow_mem_evaluatedFiltration hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem assemble_linear_change_estimates : RescalingTransitionAssembly := by
  intro hS hL hId hSum2 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w hLevelSet hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, hWitness, hu, -, hy⟩ := hLevelSet
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have hPowPos7 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpCastPowPos : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hPowPos7
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have hScaledEq : v = rescalingLinearMatrix p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [rescalingLinearMatrix, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, hWitness l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨growthProp, hExpansion15, hIndexBound9⟩ := hL p m Γ K (Option ι) κ (by omega)
  have hEvalIndexLe : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (growthProp J' I) ≠ 0 → index p m Γ J' ≤ index p m Γ I := by
    intro J' I h
    have hNonzero : growthProp J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (growthProp J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (hExpansion15 J' I b hb).2.2
    omega
  have hMonomialCoeff : ∀ J J', (ev K _ (rescalingCorrectionFamily p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := hSum2 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : WittMultiIndex fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : CoordIndex fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤ θ + 1 := by
    intro I hI
    have := two_mul_weight_le_index (p := p) hΓ I
    rw [div_le_iff₀ hpCastPowPos]
    have hle : Finsupp.weight (fun z : CoordIndex fun _ : κ => m + 1 => p ^ z.1.2) I ≤ (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (segmentPoint p m x (rescalingLinearMatrix p x u₁ e δ) Q).support,
      (ev K _ (rescalingCorrectionFamily p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (growthProp J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [hScaledEq, (hIndexBound9 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (growthProp J' I) = 0
    · simp [h2]
    · have hle := hEvalIndexLe J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hNonzero
      exact (hMonomialCoeff _ _ h1).trans (hEvalIndexLe _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (growthProp J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := hEvalIndexLe J' I h2
    obtain ⟨-, hP⟩ := hSum2 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have log_house_one_div_le : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [log_house_one_div_le, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have hGeneratedAux := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', huOnePrime, hInvSpanBound⟩ := hu.2
    have hInvEq2 : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [huOnePrime, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have hWeightedSpanInv : WittWeightBound p K (m + 1) w (c : ℕ) u₁ := by rw [hInvEq2]; exact hInvSpanBound
    have hb := coeff_zero_pow_mem_filtration hS hWeightedSpanInv (δ * (θ + 1))
    have hNonneg6 : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (rescalingCorrectionFamily p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (rescalingCorrectionFamily p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), hNonneg6, one_pow, one_mul]
    have hGeneratedBound := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb hGeneratedAux
    rw [← hM₁] at hGeneratedBound
    have hWeightedEstimate2 := matrix_eval_mem_filtration (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (growthProp J' I) fun b hb k => (hExpansion15 J' I b hb).2.1 k
    have hua := coeff_zero_pow_mem_filtration hS hu.1 a
    have imported_bound_spec := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ hGeneratedBound hWeightedEstimate2)
    refine (hS p K (m + 1) η S w).1 ?_ imported_bound_spec
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have hPowBound40 : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have hDeltaTheta2 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have hCoeff4 : (c : ℝ) * (((Finsupp.weight (fun z : CoordIndex fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have hPowBoundReal : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hPowBound40
    push_cast at hPowBoundReal hCoeff4 ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (growthProp J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := hEvalIndexLe J' I h2
    obtain ⟨-, hP⟩ := hSum2 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have log_house_one_div_le : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt hpCastPowPos)
    rw [log_house_one_div_le] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : WittWeightBound p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have hPAux2 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have hUnitEstimate3 := matrix_eval_mem_filtration (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (growthProp J' I)
      fun b hb k => (hExpansion15 J' I b hb).2.1 k
    have imported_bound_spec := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ hPAux2 hUnitEstimate3
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ imported_bound_spec
    have hW := hWr I hI
    have hPowBound40 : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have hPowBoundReal : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hPowBound40
    push_cast at hPowBoundReal ⊢
    linarith

end ArithmeticCore.FixedDegree2
