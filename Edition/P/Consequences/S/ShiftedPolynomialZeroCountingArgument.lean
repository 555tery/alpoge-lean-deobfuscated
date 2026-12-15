/- Reading edition
Combines three auxiliary hypotheses with a count of integers having a polynomial zero
among bounded shifts to derive the target estimate.
-/

module
public import P.Consequences.S.SieveAndSquarefreeStatementChain

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial Finset Filter Real

private theorem card_le_of_shifted_roots (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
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

theorem estimate_of_shifted_zero_bounds : ShortIntervalDensityChain := by
  classical
  intro hMid hConjEq hPrimeBound8 r A η δ hη hδ
  obtain ⟨j₀, hjZero⟩ := hPrimeBound8 r A η hη
  set J : ℕ := ⌈3 * (j₀ : ℝ) / δ⌉₊ + 1 with hJDef2
  refine ⟨⌈9 * (r : ℝ) / δ⌉₊ + 1, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hjZero J
  have hLt : 1 ≤ z := le_trans (Nat.le_add_left _ _) hz
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hLt
  have hJPos : (0 : ℝ) < J := by rw [hJDef2]; positivity
  have hJ1 : (1 : ℝ) ≤ J := by
    rw [hJDef2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈3 * (j₀ : ℝ) / δ⌉₊]
  have hGrowth : 9 * (r : ℝ) ≤ z * δ := by
    have hc : ⌈9 * (r : ℝ) / δ⌉₊ ≤ z := by omega
    exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (by exact_mod_cast hc))
  have h3 : 3 * (j₀ : ℝ) ≤ J * δ := by
    refine (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans ?_)
    rw [hJDef2]; push_cast; linarith
  have hRealization : ∀ᶠ X in atTop, X₁ ≤ X ∧ (J : ℝ) ≤ X ∧ (z : ℝ) ≤ X ^ (η / 2) ∧
      (j₀ : ℝ) + r * J ≤ δ * X ^ η / 3 := by
    refine (eventually_ge_atTop X₁).and ((eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and ?_))
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (3 * ((j₀ : ℝ) + r * J) / δ)]
      with X hX
    rw [div_le_iff₀ hδ] at hX
    linarith
  obtain ⟨X₀, hXZero2⟩ := eventually_atTop.1 hRealization
  refine ⟨X₀, fun X hX f u v D a H hf hdeg hCoeffBound hBezout ha hHomogeneous3 hH => ?_⟩
  obtain ⟨hXAux16, hJAux4, hzSpec4, hjAux4⟩ := hXZero2 X hX
  have hXZero : 0 < X := by linarith
  have hHNonneg5 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hPowAux2 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add hXZero]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle hzSpec4 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hS4
  have h1 := hMid f u v D hBezout a H z hLt
  have hECard2 : #{m ∈ Ioc (a - ((J * 1 : ℕ) : ℤ)) (a + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply card_le_of_shifted_roots f hf r J hdeg
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have hLo : (((a - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have hMuLower : (m : ℝ) ≤ ((a + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at hLo hMuLower
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have hCount := hX₁ X hXAux16 f u v D m hf hdeg hCoeffBound hBezout habs hno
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
  have hEval := hConjEq S a H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    hEval.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hECard2) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have hSumBound2 : (#S : ℝ) ≤ 2 * δ * H / 3 := by
    have hk : (J : ℝ) * #S ≤ J * (2 * δ * H / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 hHNonneg5, mul_le_mul_of_nonneg_left hjAux4 hJPos.le,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hδ.le hJPos.le)]
    exact le_of_mul_le_mul_left hk hJPos
  have hmid : 3 * (f.natDegree : ℝ) * H / z ≤ δ * H / 3 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    have hd : (f.natDegree : ℝ) ≤ r := by exact_mod_cast hdeg
    nlinarith [mul_le_mul_of_nonneg_right hd hHNonneg5, mul_le_mul_of_nonneg_right hGrowth hHNonneg5]
  have hsub : {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆
      {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
        (p : ℤ) ^ 2 ∣ f.eval m} ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨hIntegralAux, p, hp, hFAux6, hpAux, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [mem_filter]
      exact ⟨hIntegralAux, p, hp, hFAux6, hpz, fun h => hpAux (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [hS4, mem_filter]
      exact ⟨hIntegralAux, p, hp, hFAux6, not_le.1 hpz, hpAux, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  exact hc.trans (by linarith)

end ArithmeticResults
