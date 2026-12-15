/- Reading edition
Combines intermediate prime estimates and shift averaging with a bound on exceptional
starting points where one of the shifted polynomial values vanishes.
-/

module

public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real

private theorem card_shifted_zeros_le_degree_mul (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
    (hr : f.natDegree ≤ r) (E : Finset ℤ)
    (hE : ∀ m ∈ E, ∃ i < J, f.eval (m + (i : ℤ)) = 0) : #E ≤ r * J := by
  classical
  calc #E ≤ #((f.roots.toFinset ×ˢ range J).image (fun q => q.1 - (q.2 : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨i, hi, h0⟩ := hE m hm
        rw [mem_image]
        refine ⟨(m + i, i), ?_, by ring⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ r * J := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hr)

private theorem le_rpow_inv_of_pow_le {N X e : ℝ} (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0)
    (he : e = 1 / (k : ℝ)) (h : N ^ k ≤ X) : N ≤ X ^ e := by
  calc N = (N ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hN hk).symm
    _ ≤ X ^ e := by
        rw [he, one_div]
        exact Real.rpow_le_rpow (pow_nonneg hN k) h (by positivity)

theorem square_count_bound_of_shift_averaging : GoodPrimeTailFromShiftBound := by
  classical
  intro C hMid hConjEq hPrimeBound8 r A a b z hz X hX f u v D t₀ H hf hdeg hCoeffBound hBezout ht₀ htBound2 hH
  have hT := hX
  simp only [goodPrimeSquareThreshold] at hT
  push_cast at hT
  set j₀ : ℕ := largeSquareShiftCountBound r A a with hj0_2
  set J : ℕ := largeSquareBlockLength r A a b with hJDef2
  set η : ℝ := 1 / ((a : ℝ) + 1) with hEtaDef
  set B : ℝ := (b : ℝ) + 1 with hBDef
  have hB : 0 < B := by positivity
  have hJPos : (0 : ℝ) < J := by
    have : 0 < J := by rw [hJDef2, largeSquareBlockLength]; omega
    exact_mod_cast this
  have hCountNonneg3 : (0 : ℝ) ≤ (largeSquareShiftThreshold C r a J : ℝ) := Nat.cast_nonneg _
  have hzNonneg2 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
  have hBaseNonneg3 : (0 : ℝ) ≤ 6 * B * ((j₀ : ℝ) + r * J) := by positivity
  have hOrdZpow : (0 : ℝ) ≤ (z : ℝ) ^ (2 * (a + 1)) := pow_nonneg hzNonneg2 _
  have hPowNonneg11 : (0 : ℝ) ≤ (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) := pow_nonneg hBaseNonneg3 _
  have hsb : (largeSquareShiftThreshold C r a J : ℝ) ≤ X := by linarith
  have hJX : (J : ℝ) ≤ X := by linarith
  have hzPowLe : (z : ℝ) ^ (2 * (a + 1)) ≤ X := by linarith
  have hwAux2 : (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) ≤ X := by linarith
  have hXZero : 0 < X := by linarith
  have hHNonneg5 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hzSpec4 : (z : ℝ) ≤ X ^ (η / 2) :=
    le_rpow_inv_of_pow_le hzNonneg2 (2 * (a + 1)) (by omega)
      (by rw [hEtaDef, div_div]; push_cast; congr 1; ring) hzPowLe
  have hjAux4 : 6 * B * ((j₀ : ℝ) + r * J) ≤ X ^ η :=
    le_rpow_inv_of_pow_le hBaseNonneg3 (a + 1) (by omega) (by rw [hEtaDef]; push_cast; ring) hwAux2
  have hzStep : 18 * ((r : ℝ) + 1) * B ≤ z := by
    have : ((goodPrimeCutoff r b : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    simp only [goodPrimeCutoff] at this
    push_cast at this
    linarith
  have hLt : 1 ≤ z := by
    have : 0 < goodPrimeCutoff r b := by rw [goodPrimeCutoff]; positivity
    omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hLt
  have h3 : 6 * B * (j₀ : ℝ) ≤ J := by
    have : ((largeSquareBlockLength r A a b : ℕ) : ℝ) = 6 * j₀ * B + 1 := by
      rw [largeSquareBlockLength, hBDef]; push_cast; ring
    rw [hJDef2, this]
    linarith
  have hPowAux2 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add hXZero]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle hzSpec4 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hS4
  have h1 := hMid f u v D hBezout t₀ H z hLt
  have hECard2 : #{m ∈ Ioc (t₀ - ((J * 1 : ℕ) : ℤ)) (t₀ + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply card_shifted_zeros_le_degree_mul f hf r J hdeg
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have hLo : (((t₀ - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have hMuLower : (m : ℝ) ≤ ((t₀ + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at hLo hMuLower
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have hCount := hPrimeBound8 r A a J X hsb f u v D m hf hdeg hCoeffBound hBezout habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans hCount)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨hiNotMem, hiS⟩ := hi
      rw [hS4, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, hpAux, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using hiNotMem, p, hp, hPowAux2 p hHp, hpAux, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have hEval := hConjEq S t₀ H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    hEval.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hECard2) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have hSumBound2 : (#S : ℝ) * (3 * B) ≤ H := by
    have hk : (J : ℝ) * (#S * (3 * B)) ≤ J * H := by
      linarith [mul_le_mul_of_nonneg_right h3 hHNonneg5, mul_le_mul_of_nonneg_left (hjAux4.trans hH)
        hJPos.le, mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 6 * B)]
    exact le_of_mul_le_mul_left hk hJPos
  set M : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧
    ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hMDef
  have hmid : (#M : ℝ) * (6 * B) ≤ H := by
    have hZBound : (#M : ℝ) * z ≤ 3 * f.natDegree * H := (le_div_iff₀ hzpos).1 h1
    have hd : (f.natDegree : ℝ) ≤ r + 1 := by
      have : (f.natDegree : ℝ) ≤ r := by exact_mod_cast hdeg
      linarith
    have hk : ((r : ℝ) + 1) * (#M * (6 * B)) ≤ ((r : ℝ) + 1) * H := by
      linarith [mul_le_mul_of_nonneg_left hzStep (Nat.cast_nonneg (α := ℝ) #M),
        mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 3 * H)]
    exact le_of_mul_le_mul_left hk (by positivity)
  have hsub : {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆ M ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨hIntegralAux, p, hp, hFAux6, hpAux, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [hMDef, mem_filter]
      exact ⟨hIntegralAux, p, hp, hFAux6, hpz, fun h => hpAux (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [hS4, mem_filter]
      exact ⟨hIntegralAux, p, hp, hFAux6, not_le.1 hpz, hpAux, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [le_div_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

end ArithmeticResults.PolynomialSieveBounds
