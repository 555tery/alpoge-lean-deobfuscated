/- Reading edition
Bounds integer combinations by factorial-power constants, rewrites option-indexed sums as
negated residuals, shifts exponents in vanishing subsums, and sums over disjoint
partitions to obtain a bound for exponential polynomial equations.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem abs_sum_mul_le_cramer_bound {L H : ℕ} (g a : Fin L → ℤ)
    (hg : ∀ r, |g r| ≤ minorDeterminantBound L H) (ha : ∀ r, |a r| ≤ H) :
    |∑ r, g r * a r| ≤ (eliminatedCoefficientBound L H : ℤ) := by
  have hF : (0 : ℤ) ≤ minorDeterminantBound L H := by positivity
  calc |∑ r, g r * a r| ≤ ∑ r, |g r * a r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin L, (minorDeterminantBound L H : ℤ) * H := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hg r) (ha r) (abs_nonneg _) hF
    _ = (L : ℤ) * ((minorDeterminantBound L H : ℤ) * H) := by simp
    _ ≤ (eliminatedCoefficientBound L H : ℤ) := by
        simp only [eliminatedCoefficientBound]
        push_cast
        nlinarith [hF, (Nat.cast_nonneg L : (0 : ℤ) ≤ L), (Nat.cast_nonneg H : (0 : ℤ) ≤ H)]

private theorem option_sum_eq_neg_residual {s L : ℕ} (f : Fin L → ℤ) (C : Fin L → Fin s → ℤ)
    (b : Fin L → ℤ) (q : Fin s → ℕ) (e : Option (Fin s) → ℕ) :
    ∑ i : Option (Fin s), (Option.elim i (-∑ r, f r * b r) fun j => ∑ r, f r * C r j) *
        ((Option.elim i 1 q : ℕ) : ℤ) ^ e i =
      -∑ r, f r * (b r - ∑ j, C r j * (q j : ℤ) ^ e (some j)) := by
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Nat.cast_one, one_pow, mul_one, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  ring

private theorem vanishing_subsum_shift_exponents {ι : Type} (c : ι → ℤ) (p e e' : ι → ℕ) (I : Finset ι)
    (δ : ℕ) (hp : ∀ i, p i ≠ 0) (hI : ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i))
    (hsum : ∑ i ∈ I, c i * (p i : ℤ) ^ e i = 0) : ∑ i ∈ I, c i * (p i : ℤ) ^ e' i = 0 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have key : ∀ i ∈ I, c i * (p i : ℤ) ^ e i = (p i₀ : ℤ) ^ δ * (c i * (p i : ℤ) ^ e' i) := by
    intro i hi
    rw [(hI i hi).1, pow_add]
    rcases Nat.eq_zero_or_pos δ with h | h
    · subst h
      ring
    · rw [(hI i₀ hi₀).2 h i hi]
      ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ (by exact_mod_cast hp i₀))

private theorem sum_eq_zero_of_vanishing_partition {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℤ)
    (P : Finset (Finset ι)) (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J)
    (hUniform2 : ∀ I ∈ P, ∑ i ∈ I, y i = 0) (hout : ∀ i, (∀ I ∈ P, i ∉ I) → y i = 0) :
    ∑ i, y i = 0 := by
  have hsub := Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) (f := y) (by
    intro i _ hi
    refine hout i fun I hI hiNotRange => hi (Finset.mem_biUnion.2 ⟨I, hI, hiNotRange⟩))
  rw [← hsub, Finset.sum_biUnion (fun I hI J hIndexJ hIJ => hdisj I hI J hIndexJ hIJ)]
  exact Finset.sum_eq_zero hUniform2

theorem exponential_polynomial_partition_bound (A : ℕ → ℕ) : SystemExponentBoundOfBlockReduction A := by
  intro hSubobject hPow hEstimate49 hConjEq hSetAux s L D H q C C' b hq hCoeffAbs hC hC' hb n z hSolution
  obtain ⟨M, f, hMBound, hMb, hfb, hiff, -⟩ := hSubobject L D H C' hC'
  let c : Fin L → Option (Fin s) → ℤ := fun l i =>
    Option.elim i (-∑ r, f l r * b r) fun j => ∑ r, f l r * C r j
  let p : Option (Fin s) → ℕ := fun i => Option.elim i 1 q
  let e : Option (Fin s) → ℕ := fun i => Option.elim i 0 n
  let y : Fin L → Option (Fin s) → ℤ := fun l i => c l i * (p i : ℤ) ^ e i
  have hp0 : ∀ i, p i ≠ 0 := by
    rintro (_ | j)
    · exact one_ne_zero
    · exact (hq j).ne_zero
  have hz : ∀ r, ∑ d, C' r d * z d = b r - ∑ j, C r j * (q j : ℤ) ^ n j := by
    intro r
    linarith [hSolution r]
  have hForms := ((hiff _).1 ⟨z, hz⟩).1
  have hy : ∀ l, ∑ i, y l i = 0 := by
    intro l
    simp only [y, c, p]
    rw [option_sum_eq_neg_residual (f l) C b q e]
    simp [e, hForms l]
  choose P hPMinimal hPoly7 hExistAux2 using fun l => hEstimate49 ℤ (Option (Fin s)) (y l) (hy l)
  have hcb : ∀ l i, |c l i| ≤ (eliminatedCoefficientBound L H : ℤ) := by
    rintro l (_ | j)
    · simp only [c, Option.elim_none, abs_neg]
      exact abs_sum_mul_le_cramer_bound _ _ (hfb l) hb
    · exact abs_sum_mul_le_cramer_bound _ _ (hfb l) fun r => hC r j
  have hEval : ∀ I ∈ Finset.univ.biUnion P, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < exponentialSystemBound A s (eliminatedCoefficientBound L H) (H + 1)) ∧
        (p i = p j → e i < e j + exponentialSystemBound A s (eliminatedCoefficientBound L H) (H + 1)) := by
    intro I hI
    obtain ⟨l, -, hMemEq2⟩ := Finset.mem_biUnion.1 hI
    refine hConjEq s (eliminatedCoefficientBound L H) (H + 1) (Option (Fin s)) (by simp) (c l) p e I (hcb l) ?_ ?_
      (hPMinimal l I hMemEq2)
    · rintro (_ | j)
      · exact Or.inl rfl
      · exact Or.inr (hq j)
    · rintro (_ | j)
      · simp [p]
      · exact (hCoeffAbs j).trans (Nat.le_succ H)
  obtain ⟨e', heBound2, hBounded3, hshift⟩ := hSetAux (Option (Fin s)) p e (Finset.univ.biUnion P)
    (exponentialSystemBound A s (eliminatedCoefficientBound L H) (H + 1)) (minorDeterminantBound L H)
        (minorDeterminantBound L H).factorial
    (Nat.factorial_pos _) hEval
  let n' : Fin s → ℕ := fun j => e' (some j)
  let w' : Fin L → ℤ := fun r => b r - ∑ j, C r j * (q j : ℤ) ^ n' j
  have hRelation25 : ∀ l, ∑ r, f l r * w' r = 0 := by
    intro l
    have hsum : ∑ i, c l i * (p i : ℤ) ^ e' i = 0 := by
      refine sum_eq_zero_of_vanishing_partition _ (P l) (hPoly7 l) (fun I hI => ?_) (fun i hi => ?_)
      · obtain ⟨δ, hδ⟩ := hshift I (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hI⟩)
        exact vanishing_subsum_shift_exponents (c l) p e e' I δ hp0 hδ (hPMinimal l I hI).2.2.1
      · have hyi : y l i = 0 := by
          by_contra hNonzero
          obtain ⟨I, hI, hiNotRange⟩ := hExistAux2 l i hNonzero
          exact hi I hI hiNotRange
        have hci : c l i = 0 :=
          (mul_eq_zero.1 hyi).resolve_right (pow_ne_zero _ (by exact_mod_cast hp0 i))
        simp [hci]
    simp only [c, p] at hsum
    rw [option_sum_eq_neg_residual (f l) C b q e'] at hsum
    simpa [w', n'] using hsum
  have hres : ∀ r, M ∣ w' r - ∑ d, C' r d * z d := by
    intro r
    have hdiff : w' r - ∑ d, C' r d * z d =
        ∑ j, C r j * ((q j : ℤ) ^ n j - (q j : ℤ) ^ n' j) := by
      rw [hz r]
      simp only [w', mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
    obtain ⟨hle, ⟨t, ht⟩, hLow4⟩ := heBound2 (some j)
    rcases hle.lt_or_eq with hlt | heq
    · have hn : n j = n' j + t * (minorDeterminantBound L H).factorial := by
        have := Nat.eq_add_of_sub_eq hle ht
        simp only [e, Option.elim_some] at this
        rw [this, mul_comm]
        ring
      rw [hn]
      exact hPow (q j) M (minorDeterminantBound L H) hMBound hMb (n' j) t (hLow4 hlt).1
    · have hn : n' j = n j := heq
      rw [hn, sub_self]
      exact dvd_zero M
  obtain ⟨z', hz'⟩ := (hiff w').2 ⟨hRelation25, z, hres⟩
  refine ⟨n', z', fun r => ?_, fun j => ?_⟩
  · have := hz' r
    simp only [w'] at this
    linarith
  · have h1 := hBounded3 (some j) (hq j).ne_one
    simp only [Fintype.card_option, Fintype.card_fin] at h1
    have h2 : (s + 1) * exponentialSystemBound A s (eliminatedCoefficientBound L H) (H + 1) ≤
        (s + 2) * exponentialSystemBound A s (eliminatedCoefficientBound L H) (H + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [eliminationHeightBound]
    exact h1.trans (by omega)

end ArithmeticCore.Roth2.Subspace2
