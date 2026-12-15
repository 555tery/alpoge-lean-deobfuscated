/- Reading edition
Proves the zero set of an exponential sum over a number field is a finite union of cosets,
partitioning into minimal vanishing subsums and fixing their finitely many normalized
ratio vectors.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

variable {K : Type} [Field K] {r k : ℕ}

private def IsSupportPartition (a : Fin r → K) (P : Finset (Finset (Fin r))) : Prop :=
  (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I

private def minimalRatioSet (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (I : Finset (Fin r)) : Set (Fin r → K) :=
  {ρ | ∃ n : Fin k → ℤ, IsMinimalVanishingSubsum (fun j => a j * (unitMonomial2 (β j) n : K)) I ∧
    ρ = normalizedCharacterRatios β I (j₀ I) n}

private theorem unit_pow_div_eq_prod (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    unitMonomial2 γ n / unitMonomial2 δ n = ∏ i, (γ i / δ i) ^ n i := by
  simp only [unitMonomial2, div_zpow, Finset.prod_div_distrib]

private theorem normalized_ratios_eq_iff (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) :
    normalizedCharacterRatios β I j₀ n = normalizedCharacterRatios β I j₀ n' ↔ ∀ j ∈ I,
      unitMonomial2 (β j) n / unitMonomial2 (β j₀) n =
        unitMonomial2 (β j) n' / unitMonomial2 (β j₀) n' := by
  constructor
  · intro h j hj
    have hj' := congrFun h j
    simp only [normalizedCharacterRatios, hj, ↓reduceIte] at hj'
    exact Units.ext hj'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp only [normalizedCharacterRatios, hj, h j hj, ↓reduceIte]
    · simp only [normalizedCharacterRatios, hj, ↓reduceIte]

private theorem vanishing_of_equal_ratios (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) (h : normalizedCharacterRatios β I j₀ n = normalizedCharacterRatios β I j₀ n')
    (h0 : ∑ j ∈ I, a j * (unitMonomial2 (β j) n' : K) = 0) :
    ∑ j ∈ I, a j * (unitMonomial2 (β j) n : K) = 0 := by
  rw [normalized_ratios_eq_iff] at h
  have key : ∀ j ∈ I, unitMonomial2 (β j) n =
      unitMonomial2 (β j₀) n / unitMonomial2 (β j₀) n' * unitMonomial2 (β j) n' := by
    intro j hj
    have hq := h j hj
    calc unitMonomial2 (β j) n
        = unitMonomial2 (β j) n / unitMonomial2 (β j₀) n * unitMonomial2 (β j₀) n :=
          (div_mul_cancel _ _).symm
      _ = unitMonomial2 (β j) n' / unitMonomial2 (β j₀) n' * unitMonomial2 (β j₀) n := by rw [hq]
      _ = unitMonomial2 (β j₀) n / unitMonomial2 (β j₀) n' * unitMonomial2 (β j) n' := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  calc ∑ j ∈ I, a j * (unitMonomial2 (β j) n : K)
      = ∑ j ∈ I, ((unitMonomial2 (β j₀) n / unitMonomial2 (β j₀) n' : Kˣ) : K) *
          (a j * (unitMonomial2 (β j) n' : K)) :=
        Finset.sum_congr rfl fun j hj => by rw [key j hj, Units.val_mul]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

private theorem exp_sum_zero_of_partition (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (P : Finset (Finset (Fin r))) (n : Fin k → ℤ) (hP : IsSupportPartition a P)
    (hI : ∀ I ∈ P, ∑ j ∈ I, a j * (unitMonomial2 (β j) n : K) = 0) : exponentialSum a β n = 0 := by
  unfold exponentialSum
  rw [← Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) ?_]
  · rw [Finset.sum_biUnion fun I hI J hIndexJ hNonzero => hP.1 I hI J hIndexJ hNonzero]
    exact Finset.sum_eq_zero fun I hIP => hI I hIP
  · intro j _ hj
    by_contra hNonzero
    have ha : a j ≠ 0 := fun h => hNonzero (by simp [h])
    obtain ⟨I, hIP, hIntegralQ⟩ := hP.2 j ha
    exact hj (Finset.mem_biUnion.2 ⟨I, hIP, hIntegralQ⟩)

private theorem minimal_ratio_set_finite [NumberField K] (hBReal : MinimalSumRatioFiniteness)
    (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r)
    (hjZero : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) (I : Finset (Fin r)) :
    (minimalRatioSet a β j₀ I).Finite := by
  by_cases hI : I.Nonempty
  · exact hBReal K r k a β I (j₀ I) (hjZero I hI)
  · refine Set.finite_empty.subset ?_
    rintro ρ ⟨n, hMapEq, -⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hcard := hMapEq.1
    simp [hI] at hcard

private theorem empty_finite_union_cosets : IsFiniteUnionOfCosets (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem ratio_fiber_finite_union_cosets (hLocalEstimate4 : CosetEquationAndClosureLaws) (a : Fin r → K)
    (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r) (P : Finset (Finset (Fin r)))
    (ρ : ∀ I : P, minimalRatioSet a β j₀ I) :
    IsFiniteUnionOfCosets {n | IsSupportPartition a P ∧
      ∀ I : P, normalizedCharacterRatios β I (j₀ I) n = (ρ I : Fin r → K)} := by
  by_cases hP : IsSupportPartition a P
  · have hmem : ∀ I : P, ∃ n : Fin k → ℤ,
        IsMinimalVanishingSubsum (fun j => a j * (unitMonomial2 (β j) n : K)) I ∧
          (ρ I : Fin r → K) = normalizedCharacterRatios β I (j₀ I) n := fun I => (ρ I).2
    choose n' hn' using hmem
    have hLevelSet : {n | IsSupportPartition a P ∧
        ∀ I : P, normalizedCharacterRatios β I (j₀ I) n = (ρ I : Fin r → K)} =
        ⋂ I : P, ⋂ j : (I : Finset (Fin r)), {n : Fin k → ℤ | ∀ _l : Fin 1,
          ∏ i, (β j i / β (j₀ I) i) ^ n i =
            unitMonomial2 (β j) (n' I) / unitMonomial2 (β (j₀ I)) (n' I)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hP, true_and]
      refine forall_congr' fun I => ?_
      rw [(hn' I).2, normalized_ratios_eq_iff]
      constructor
      · intro h j _
        rw [← unit_pow_div_eq_prod]
        exact h j j.2
      · intro h j hj
        have hj' := h ⟨j, hj⟩ 0
        rwa [← unit_pow_div_eq_prod] at hj'
    rw [hLevelSet]
    exact hLocalEstimate4.2.2 k _ _ fun I => hLocalEstimate4.2.2 k _ _ fun j =>
      hLocalEstimate4.1 Kˣ k 1 (fun _ i => β j i / β (j₀ I) i)
        (fun _ => unitMonomial2 (β j) (n' I) / unitMonomial2 (β (j₀ I)) (n' I))
  · convert (empty_finite_union_cosets : IsFiniteUnionOfCosets (∅ : Set (Fin k → ℤ)))
    ext n
    simp [hP]

private theorem zero_set_exp_sum_aux [NumberField K] (hProdNe : MinimalZeroSumDecomposition)
    (hBReal : MinimalSumRatioFiniteness) (hLocalEstimate4 : CosetEquationAndClosureLaws) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (hjZero : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) :
    IsFiniteUnionOfCosets {n | exponentialSum a β n = 0} := by
  have : ∀ I, Finite (minimalRatioSet a β j₀ I) := fun I =>
    (minimal_ratio_set_finite hBReal a β j₀ hjZero I).to_subtype
  have hLevelSet : {n | exponentialSum a β n = 0} =
      ⋃ x : Σ P : Finset (Finset (Fin r)), ∀ I : P, minimalRatioSet a β j₀ I,
        {n | IsSupportPartition a x.1 ∧ ∀ I : x.1, normalizedCharacterRatios β I (j₀ I) n = (x.2 I : Fin r → K)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hn
      obtain ⟨P, hMin2, hdisj, hcov⟩ :=
        hProdNe K (Fin r) (fun j => a j * (unitMonomial2 (β j) n : K)) hn
      exact ⟨⟨P, fun I => ⟨normalizedCharacterRatios β I (j₀ I) n, n, hMin2 I I.2, rfl⟩⟩,
        ⟨hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _))⟩, fun I => rfl⟩
    · rintro ⟨⟨P, ρ⟩, hP, hρ⟩
      refine exp_sum_zero_of_partition a β P n hP fun I hI => ?_
      obtain ⟨n', hMapEq, hn'⟩ := (ρ ⟨I, hI⟩).2
      exact vanishing_of_equal_ratios a β I (j₀ I) n n' ((hρ ⟨I, hI⟩).trans hn') hMapEq.2.2.1
  rw [hLevelSet]
  exact hLocalEstimate4.2.1 k _ _ fun x => ratio_fiber_finite_union_cosets hLocalEstimate4 a β j₀ x.1 x.2

theorem exp_sum_zero_set_coset_union : ExponentialZerosOfFiniteRatios := by
  intro hProdNe hBReal hLocalEstimate4 K _ _ r k a β
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have hLevelSet : {n : Fin k → ℤ | exponentialSum a β n = 0} = Set.univ := by
      ext n
      simp [exponentialSum]
    rw [hLevelSet]
    exact ⟨1, fun _ => 0, fun _ => ⊤, by ext; simp⟩
  · classical
    exact zero_set_exp_sum_aux hProdNe hBReal hLocalEstimate4 a β
      (fun I => if h : I.Nonempty then I.min' h else Classical.arbitrary _)
      fun I hI => by simp only [hI, ↓reduceDIte]; exact Finset.min'_mem _ _

end ArithmeticCore.Roth2.Subspace2
