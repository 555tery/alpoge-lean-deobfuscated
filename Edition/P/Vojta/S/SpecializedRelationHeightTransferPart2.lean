/- Reading edition
Combines polynomial support and coefficient height estimates to transfer a vanishing
relation among specialized independent elements to the specialized transcendence basis.
-/

module
public import P.Vojta.T.TangentFrameRelationTransferStatements
public import P.Vojta.E.EndpointWeightAndGermBasicsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open Fintype (card)

namespace SpecializedRelationTransfer2

theorem support_card_le_of_total_degree_le7 {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases hWitness : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hWitness
      · simp [Finsupp.notMem_support_iff.mp hWitness]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ card ι := by simp

theorem coeff_l1_le_of_coeff_height_le {ι : Type} [Fintype ι] {D : ℕ} {t : ℝ} (P : MvPolynomial ι ℤ)
    (hD : P.totalDegree ≤ D) (ht : ∀ e, ArithmeticCore.integerLogHeight (P.coeff e) ≤ t) :
    (coeffNatAbsSum5 P : ℝ) ≤ (((D + 1) ^ card ι : ℕ) : ℝ) * Real.exp t := by
  have hc : ∀ e, (((P.coeff e).natAbs : ℕ) : ℝ) ≤ Real.exp t := by
    intro e
    have h1 : (((P.coeff e).natAbs : ℕ) : ℝ) ≤ max 1 |((P.coeff e : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact le_max_right _ _
    refine h1.trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact Real.exp_le_exp.2 (ht e)
  unfold coeffNatAbsSum5
  rw [Nat.cast_sum]
  calc (∑ e ∈ P.support, (((P.coeff e).natAbs : ℕ) : ℝ)) ≤ ∑ _e ∈ P.support, Real.exp t :=
        Finset.sum_le_sum fun e _ => hc e
    _ = (P.support.card : ℝ) * Real.exp t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast support_card_le_of_total_degree_le7 P hD

theorem integer_log_height_le_of_nat_abs_le_pow {c : ℤ} {Y S : ℕ} (hY : 1 ≤ Y) (hc : c.natAbs ≤ Y ^ S) :
    ArithmeticCore.integerLogHeight c ≤ S * Real.log Y := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le
  · exact one_le_pow₀ (by exact_mod_cast hY)
  · have h : (((c.natAbs : ℕ) : ℝ)) ≤ ((Y ^ S : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    push_cast at h
    exact h

theorem log_size_add_one_le_two_pow (n : ℕ) : Real.log ((size n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
  have h0 : size n + 1 ≤ 2 ^ (2 ^ n + 1) := by
    unfold size; rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ n); omega
  have h1 : (size n : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ n + 1) := by exact_mod_cast h0
  have h2 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  calc Real.log ((size n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 ^ n + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = ((2 ^ n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((2 ^ n + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 2 ^ (n + 1) := by rw [mul_one]; exact_mod_cast h2

theorem integer_log_height_le_div {c : ℤ} {Q : ℕ} {J : ℝ} (hQ : 0 < Q) (h : (Q : ℝ) * ArithmeticCore.integerLogHeight c ≤ J) :
    ArithmeticCore.integerLogHeight c ≤ J / Q := by
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  linarith

theorem mul_log_height_le_of_max_pow {m S X N a n k : ℕ} {J : ℝ} {c : ℤ} (hX : 2 ≤ X) (hS : (0 : ℝ) < S)
    (hk : k ≤ a) (hc : c.natAbs ≤ max X N ^ S)
    (hN : (N : ℝ) ≤ (((size n + 1) ^ k : ℕ) : ℝ) * Real.exp (J / ((2 * (m + 1) * S : ℕ) : ℝ)))
    (hIndexJ : ((m * S : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2) :
    (m : ℝ) * ArithmeticCore.integerLogHeight c ≤ J := by
  push_cast at hN hIndexJ
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hLogXLe : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hJNonneg : 0 ≤ J := by
    have : 0 ≤ (m : ℝ) * S * (Real.log X + a * 2 ^ (n + 1)) := by positivity
    linarith
  set t : ℝ := J / (2 * (m + 1) * S) with ht
  have hPos12 : 0 ≤ t := by positivity
  set B : ℝ := ((size n : ℝ) + 1) ^ k * Real.exp t with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [(by positivity : (0 : ℝ) ≤ size n)])) (Real.one_le_exp hPos12)
  have hSizeBound2 : ((max X N : ℕ) : ℝ) ≤ X * B := by
    rw [Nat.cast_max]
    apply max_le <;> nlinarith
  have hLogX3 : Real.log (max X N : ℕ) ≤ Real.log X + a * 2 ^ (n + 1) + t := by
    have hPos3 : (0 : ℝ) < X := by linarith
    have h3 : 0 ≤ Real.log ((size n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ size n)])
    have h1 := log_size_add_one_le_two_pow n
    have h2 : (k : ℝ) ≤ a := by exact_mod_cast hk
    calc Real.log (max X N : ℕ) ≤ Real.log (X * B) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < max X N)) hSizeBound2
      _ = Real.log X + k * Real.log ((size n : ℝ) + 1) + t := by
          rw [hB, Real.log_mul hPos3.ne' (by positivity), Real.log_mul (by positivity)
            (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          ring
      _ ≤ Real.log X + a * 2 ^ (n + 1) + t := by
          have : (k : ℝ) * Real.log ((size n : ℝ) + 1) ≤ a * 2 ^ (n + 1) :=
            mul_le_mul h2 h1 h3 (by positivity)
          linarith
  have hLogHeight2 := integer_log_height_le_of_nat_abs_le_pow (by omega : 1 ≤ max X N) hc
  have hmStLe : (m : ℝ) * S * t ≤ J / 2 := by
    rw [ht, show (m : ℝ) * S * (J / (2 * (m + 1) * S)) = m * J / (2 * (m + 1)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (m : ℝ) * ArithmeticCore.integerLogHeight c ≤ m * (S * Real.log (max X N : ℕ)) :=
        mul_le_mul_of_nonneg_left hLogHeight2 hm0
    _ ≤ m * (S * (Real.log X + a * 2 ^ (n + 1) + t)) := by gcongr
    _ = m * S * (Real.log X + a * 2 ^ (n + 1)) + m * S * t := by ring
    _ ≤ J / 2 + J / 2 := add_le_add hIndexJ hmStLe
    _ = J := by ring

end SpecializedRelationTransfer2

open SpecializedRelationTransfer2 in
theorem transfer_specialized_relation : SpecializedRelationTransfer2 := by
  intro hR hL4 𝒢 a X L n L' m J β _ y H hs hβ hLimitEq hLogN hn hX hy hind hH hPolyBound hVal2 hIndexJ
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = size (n + endpointCutWeight a 1) := ⟨_, rfl⟩
  rw [← hS] at hPolyBound hIndexJ
  set X' := max X (coeffNatAbsSum5 H) with hX'
  have hXPrime4 : 2 ≤ X' := le_max_of_le_left hX
  have hUpper : Small2 X' (size n) H :=
    ⟨hPolyBound.1, (le_max_right _ _).trans (Nat.le_self_pow (size_pos n).ne' _)⟩
  have hyAux3 : ∀ b, 𝒢.weightedSimplex X' n (y b) := fun b =>
    𝒢.weightedSimplex_mono2 (by omega) (le_max_left _ _) hLogN (hy b)
  have hg : 𝒢.weightedSimplex X' (n + endpointCutWeight a 1) (aeval y H) :=
    (hR ℚ 𝒢 a X' n).2.2.2.1 β y H hs (hLimitEq.trans hLogN) hXPrime4 (le_two_pow_of_le2 hβ) hyAux3 hUpper
  have hg0 : aeval y H ≠ 0 := by
    intro h0
    have hMapEq12 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply hind
      rw [map_zero, MvPolynomial.aeval_map_algebraMap]
      exact h0
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hMapEq12, map_zero]))
  obtain ⟨hgA, hgEq⟩ := aeval_mem_and_val_aeval12 𝒢.z y (fun b => (hy b).1) H
  obtain ⟨p, hp0, hpdeg, hpc, hvAux6⟩ :=
    hL4 ℚ 𝒢 X' (n + endpointCutWeight a 1) (aeval y H) hgA hg0 (hgEq.trans hVal2) hg.2
  rw [← hS] at hpdeg hpc
  refine ⟨p, hp0, ⟨hpdeg.trans (by rw [hS]; exact size_mono10 hn), fun e => ?_⟩, hvAux6⟩
  have hSPos : (0 : ℝ) < S := by rw [hS]; exact_mod_cast size_pos _
  have hQ : 0 < 2 * (m + 1) * S := by rw [hS]; exact Nat.mul_pos (by omega) (size_pos _)
  exact mul_log_height_le_of_max_pow hX hSPos hβ (hpc e)
    (coeff_l1_le_of_coeff_height_le H hPolyBound.1 fun e' => integer_log_height_le_div hQ (hPolyBound.2 e')) hIndexJ

end ArithmeticCore.V.AtlasAssembly
