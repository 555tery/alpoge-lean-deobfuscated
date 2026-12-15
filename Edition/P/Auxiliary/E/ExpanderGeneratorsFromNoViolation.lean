/- Reading edition
Constructs generators with expansion and sum-restriction bounds. Under absence of a
four-point violation for cubic growth, derives the permutation approximation hypothesis
with K = 5.
-/

module

public import P.Auxiliary.F.FourPointObstructionApproximation
import P.Auxiliary.B.BinaryCayleyGraphExpansion
import P.Auxiliary.C.CutDominanceForTensorValuations
import P.Auxiliary.P.PermutationTensorCutRestriction

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace FourPointObstruction
open SignedSumProduct

theorem exists_expander_generators (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → BinaryField, Submodule.span BinaryField (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → BinaryField) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → BinaryField) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  ExpansionBounds.exists_expander_generators a

theorem sum_restricts_bound {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {CellSide : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (hIndexJ : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, CellSide v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, IsSignNetwork en (fun _ => l) (t j)) :
    IsSignNetwork en (fun _ => l + w) (∑ j ∈ s, t j) :=
  ExpansionBounds.sum_restricts_bound hc hIndexJ t s ht

private theorem exp_neg_le_inv_pow {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open ExpansionBounds in
private theorem signed_approx_implies_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (hIndexJ : J ≤ 2 ^ n)
    (h : SignedDyadicApprox (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (scale2 n (segmentPoint π (Fin (2 ^ β))))
      (scale2 n (incidenceDiagonal en (Fin (2 ^ l))))) :
    HasDyadicApproximation (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (IsSignNetwork en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => exists_network_of_signed_local_apply (A j) fun _ => r
  have hSignNetworks : ∀ j, IsSignNetwork en (fun _ => l * n) (t j) := fun j =>
    sign_network_iff_uniform.2 ((ht j).of_card_eq2 (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have hSignNetworkZero : IsSignNetwork (CellSide := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    sign_network_iff_uniform.2 uniform_sign_network_zero
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine HasDyadicApproximation.of_sum_closed (J := 2 ^ n) (fun t s ht => sum_restricts_bound en hc le_rfl t s ht) ?_
  refine has_dyadic_approx_of_scaled_error (b := l * n * Fintype.card P + n) hSignNetworkZero (by positivity) t hSignNetworks e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) hIndexJ fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (sign_network_iff_uniform.1 (hSignNetworks j)).abs_apply_le x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast hIndexJ
  · have := h fun v => r (x v)
    simp only [hA, r, tensor_pow_permutation_eq] at this
    simpa [segmentPoint, apply_ite] using this

open ExpansionBounds in
private theorem eventually_bound_of_asympRestricts
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : AsympRestricts cubicGrowth (segmentPoint π (Fin (2 ^ β))) (incidenceDiagonal en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      HasDyadicApproximation (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (IsSignNetwork en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hnPos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have hfLeN : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, hIndexJ, A, e, Z, hA⟩ := h _ hs n hfLeN (1 / 2 ^ (C' * n))
  refine signed_approx_implies_bound hc π hC' hnPos (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at hIndexJ
    exact_mod_cast hIndexJ
  · refine le_trans (le_of_eq ?_) (exp_neg_le_inv_pow (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem of_not_fourPointViolation (h : ¬ FourPointViolation cubicGrowth) : PermutationApproximationHypothesis := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, hGenSize, hGenExpander⟩ := exists_expander_generators a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → BinaryField) × Fin (4 ^ a) → Bool → Fin (a * a) → BinaryField := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → BinaryField) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => ExpansionBounds.connected_of_cut_expansion hD hGenExpander S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => eventually_bound_of_asympRestricts hc π (ExpansionBounds.permutation_asymp_restricts_of_expansion h en hGenExpander π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hGenSize, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end FourPointObstruction

end AuxiliaryTheory
