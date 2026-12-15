/- Reading edition
Proves additivity of Teichmüller word sums under concatenation and flattening, evaluates
single-coordinate words as truncated p-adic Teichmüller expansions, and derives word
approximations from digit expansions.
-/

import P.NumberFields.T.TeichmullerWordsFromDigitExpansionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector basisVector)

namespace TeichmullerDigitsGiveWords

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem teichmuller_word_sum_append (u v : List (LevelVector p m × PrimeFieldClosure p)) : teichmullerWordSum (u ++ v) =
    teichmullerWordSum u + teichmullerWordSum v := by
  simp [teichmullerWordSum, List.map_append, List.sum_append]

theorem teichmullerWordSum_flatMap {ι : Type} (L : List ι) (f : ι → List (LevelVector p m × PrimeFieldClosure p)) :
    teichmullerWordSum (L.flatMap f) = (L.map fun i => teichmullerWordSum (f i)).sum := by
  induction L with
  | nil => simp [teichmullerWordSum]
  | cons a L ih => simp [List.flatMap_cons, teichmuller_word_sum_append, ih]

theorem liftLevelVector_single_pPow (l c : ℕ) (hc : c < m + 1) :
    liftLevelVector (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : LevelVector p m) = Finsupp.single l ((p :
        ResidueClosureWittVectors p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold liftLevelVector
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def basisPrimePowerWord (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) : List (LevelVector p m × PrimeFieldClosure p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem teichmuller_word_sum_basis_prime_power (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) (hn : n ≤ m + 1) :
    teichmullerWordSum (basisPrimePowerWord (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [basisPrimePowerWord, teichmullerWordSum]
  | succ n ih =>
    have hlast := liftLevelVector_single_pPow (p := p) (m := m) l n (by omega)
    rw [basisPrimePowerWord, List.range_succ, List.map_append, teichmuller_word_sum_append, ← basisPrimePowerWord, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [teichmullerWordSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end TeichmullerDigitsGiveWords

open TeichmullerDigitsGiveWords in
theorem teichmuller_words_of_digits : TeichmullerDigitsGiveWords := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => basisPrimePowerWord l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, basisPrimePowerWord, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hLNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hLNeZero]
  · intro l
    rw [teichmullerWordSum_flatMap, Finset.sum_map_toList w.support fun i => teichmullerWordSum (basisPrimePowerWord (m :=
        m) i (t i) (m + 1))]
    simp only [teichmuller_word_sum_basis_prime_power _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
