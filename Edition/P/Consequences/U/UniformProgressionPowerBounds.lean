/- Reading edition
Combines length and fixed-length bounds to obtain computable uniform bounds and
conditional finiteness for perfect powers in products of coprime arithmetic progressions.
-/

module
public import P.Consequences.M.MonotonePrimitiveRecursiveKBound
public import P.Consequences.F.FixedLengthProgressionPowerBound
public import P.Consequences.P.PerfectPowerProgressionFiniteness
public import P.Consequences.U.UniformPolynomialRadicalBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Polynomial

def combinedProgressionBound (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (combinedKBound c * ∑ k ∈ Finset.range (combinedKBound c), fixedLengthProgressionBound k (g k)) ^ combinedKBound c +
    combinedKBound c + ∑ k ∈ Finset.range (combinedKBound c), fixedLengthProgressionBound k (g k)

def progressionPowerBound (K : ℕ → ℕ → ℕ → ℕ) : ℕ := combinedProgressionBound (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

private lemma one_le_progression_length_bound (c : ℕ) : 1 ≤ combinedKBound c := by
  unfold combinedKBound
  exact le_trans (by norm_num) ((le_max_right _ 64).trans (le_max_right _ _))

theorem combined_progression_bound_mono {c c' : ℕ} {g g' : ℕ → ℕ} (hc : c ≤ c') (hg : ∀ k, g k ≤ g' k) :
    combinedProgressionBound c g ≤ combinedProgressionBound c' g' := by
  unfold combinedProgressionBound
  have hL : combinedKBound c ≤ combinedKBound c' := monotone_combinedKBound hc
  have hLBound2 : 1 ≤ combinedKBound c := one_le_progression_length_bound c
  have hS : ∑ k ∈ Finset.range (combinedKBound c), fixedLengthProgressionBound k (g k) ≤
      ∑ k ∈ Finset.range (combinedKBound c'), fixedLengthProgressionBound k (g' k) :=
    (Finset.sum_le_sum fun k _ => fixed_length_bound_monotone k (hg k)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hL))
  set L := combinedKBound c
  set L' := combinedKBound c'
  set S := ∑ k ∈ Finset.range L, fixedLengthProgressionBound k (g k)
  set S' := ∑ k ∈ Finset.range L', fixedLengthProgressionBound k (g' k)
  have hP : (L * S) ^ L ≤ (L' * S') ^ L' := by
    rcases Nat.eq_zero_or_pos (L' * S') with h0 | h0
    · have : L * S = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul hL hS)
      rw [this, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hL hS) L).trans (Nat.pow_le_pow_right h0 hL)
  omega

private lemma sum_range_eq_nat_rec (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem combined_progression_bound_computable {α : Type} [Primcodable α] {c : α → ℕ} {g : α → ℕ → ℕ}
    (hc : Computable c) (hg : Computable₂ g) : Computable fun x => combinedProgressionBound (c x) (g x) := by
  have hAddComp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hPowBound8 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hL : Computable fun x => combinedKBound (c x) := primrec_combinedKBound.to_comp.comp hc
  have hB : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + fixedLengthProgressionBound p.1 (g x p.1) :=
    hAddComp.comp (Computable.snd.comp Computable.snd)
      (fixed_length_bound_primrec.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
  have hS : Computable fun x =>
      ∑ k ∈ Finset.range (combinedKBound (c x)), fixedLengthProgressionBound k (g x k) := by
    refine (Computable.nat_rec hL (Computable.const 0) hB).of_eq fun x => ?_
    rw [sum_range_eq_nat_rec]
  unfold combinedProgressionBound
  exact hAddComp.comp (hAddComp.comp (hPowBound8.comp (hmul.comp hL hS) hL) hL) hS

private lemma progression_product_le_pow (n d k : ℕ) : progressionProduct n d k ≤ (k * max n d) ^ k := by
  unfold progressionProduct
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma two_le_progression_product {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ progressionProduct n d k := by
  have hpos : 0 < progressionProduct n d k :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)
  have hdvd : n + 1 * d ∣ progressionProduct n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem progression_power_parameters_le {K : ℕ → ℕ → ℕ → ℕ} (hK : HomogeneousRadicalBound K) {n d k y l : ℕ}
    (h : IsPerfectPowerProgression n d k y l) (hkLeLam : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ progressionPowerBound K ∧ d ≤ progressionPowerBound K ∧ k ≤ progressionPowerBound K ∧ y ≤ progressionPowerBound K ∧
      l ≤ progressionPowerBound K := by
  have hk : k < combinedKBound (K 30 (600 ^ 30) 1) := k_lt_combinedKBound hK h
  obtain ⟨hnB, hBBound2⟩ := progression_start_and_step_le hK h hkLeLam
  unfold progressionPowerBound combinedProgressionBound
  set k₀ := combinedKBound (K 30 (600 ^ 30) 1)
  set D := ∑ j ∈ Finset.range k₀, fixedLengthProgressionBound j (K j (j ^ j) 3)
  set X := (k₀ * D) ^ k₀
  have hBD : fixedLengthProgressionBound k (K k (k ^ k) 3) ≤ D :=
    Finset.single_le_sum (f := fun j => fixedLengthProgressionBound j (K j (j ^ j) 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := hBBound2.trans hBD
  obtain ⟨hnNonneg, hdNonneg, -, hl, hy⟩ := h
  have hLowerBound : l ≠ 0 := by omega
  have hkBound6 : 2 ≤ k := by rcases hkLeLam with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy]
    calc progressionProduct n d k ≤ (k * max n d) ^ k := progression_product_le_pow n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have hFixTwoP : 2 ≤ y ^ l := hy ▸ two_le_progression_product hnNonneg hdNonneg hkBound6
  have hTwo2 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow hLowerBound] at hFixTwoP
    · exact h
  have hKey3 : y ≤ X := (Nat.le_self_pow hLowerBound y).trans hP
  have hLogX2 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left hTwo2 l).trans hP)
  omega

theorem finite_progression_powers_of_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : HomogeneousRadicalBound K) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsPerfectPowerProgression t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  refine ((Set.finite_Iic (progressionPowerBound K)).prod ((Set.finite_Iic (progressionPowerBound K)).prod
    ((Set.finite_Iic (progressionPowerBound K)).prod ((Set.finite_Iic (progressionPowerBound K)).prod
      (Set.finite_Iic (progressionPowerBound K)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, hkLeLam⟩
  obtain ⟨hn, hd, hk, hy, hl⟩ := progression_power_parameters_le hK h hkLeLam
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hn, hd, hk, hy, hl⟩

theorem progression_power_bound_computable {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => progressionPowerBound (K x) := by
  have hPowBound8 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hc : Computable fun x => K x 30 (600 ^ 30) 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((30, 600 ^ 30, 1) : ℕ × ℕ × ℕ)))
  have hg : Computable₂ fun (x : α) (k : ℕ) => K x k (k ^ k) 3 :=
    hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.pair (hPowBound8.comp Computable.snd Computable.snd) (Computable.const 3))))
  exact combined_progression_bound_computable hc hg

theorem finite_progression_powers_of_radical (hF : BinaryFormRadicalLowerBound) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsPerfectPowerProgression t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite :=
  (exists_uniform_homogeneous_radical hF).elim fun _ hK =>
    finite_progression_powers_of_bound hK

end ArithmeticResults
