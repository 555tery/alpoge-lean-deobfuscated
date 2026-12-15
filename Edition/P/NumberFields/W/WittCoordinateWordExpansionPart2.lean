/- Reading edition
Constructs a word for finitely supported Witt coordinates by concatenating
single-coordinate words obtained from Teichmüller expansions modulo a prime power.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2
import P.NumberFields.T.TeichmullerWordSumsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector basisVector)

namespace SupportedWordApproximation

theorem single_eq_smul_basisVector {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : LevelVector p m) = a • basisVector k := by
  simp [basisVector, Finsupp.smul_single]

end SupportedWordApproximation

open TeichmullerDigitsGiveWords SupportedWordApproximation in
theorem supported_teichmuller_words_exist : SupportedWordApproximation := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => basisPrimePowerWord l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, basisPrimePowerWord, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, single_eq_smul_basisVector l _⟩
  · intro l
    rw [teichmullerWordSum_flatMap, Finset.sum_map_toList w.support fun i => teichmullerWordSum (basisPrimePowerWord (m :=
        m) i (t i) (m + 1))]
    simp only [teichmuller_word_sum_basis_prime_power _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
