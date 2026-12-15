/- Reading edition
Combines an integral auxiliary polynomial statement with exponent counting and degree
inequalities to produce a nontrivial integer relation among powers of two bounded
polynomials modulo the leading relations.
-/

import Mathlib
import P.AdditionalResults.E.EliminationFrameworkDefinitions
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E

namespace Elimination4

open MvPolynomial CyclicIsogenyBounds.G

noncomputable def monomialOfFin (z N : ℕ) (α : Fin z → Fin (N + 1)) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0)

theorem monomialOfFin_apply (z N : ℕ) (α : Fin z → Fin (N + 1)) (i : Fin 10) :
    monomialOfFin z N α i = if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0 := by
  simp [monomialOfFin]

theorem monomialOfFin_injective (z N : ℕ) (hz : z ≤ 10) : Function.Injective (monomialOfFin z N) := by
  intro α α' h
  funext i
  have := DFunLike.congr_fun h ⟨i.val, by omega⟩
  rw [monomialOfFin_apply, monomialOfFin_apply] at this
  simp only [i.2, dite_true] at this
  exact Fin.ext this

theorem exponent_sum_le (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    ((monomialOfFin z N α).sum fun _ e => e) ≤ 10 * N := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i : Fin 10, monomialOfFin z N α i ≤ ∑ _i : Fin 10, N := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [monomialOfFin_apply]
        split_ifs with h
        · exact Nat.lt_succ_iff.mp (α ⟨i.val, h⟩).2
        · exact Nat.zero_le _
    _ = 10 * N := by simp

theorem support_subset_lower (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    (monomialOfFin z N α).support ⊆ lowerIndexFinset z := by
  intro i hi
  rw [Finsupp.mem_support_iff, monomialOfFin_apply] at hi
  simp only [lowerIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  exact hi (dif_neg h)

theorem coeffNorm_pow_le2 {σ : Type} (f : MvPolynomial σ ℤ) (β n : ℕ) (hf : mvPolynomialCoeffNorm f ≤ 2 ^ β) :
    mvPolynomialCoeffNorm (f ^ n) ≤ 2 ^ (β * n) :=
  le_trans (Bounds20.coeff_norm_pow_le3 f n)
    (le_trans (Nat.pow_le_pow_left hf n) (by rw [← pow_mul]))

theorem sq_le_eliminationOrder (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 2 ≤ eliminationOrder δ := by
  unfold eliminationOrder rho2
  have h1 : δ ^ 2 ≤ δ ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc δ ^ 2 ≤ δ ^ 10 := h1
    _ ≤ 11 ^ 10 * δ ^ 10 := Nat.le_mul_of_pos_left _ (by positivity)

theorem eleven_mul_le_degree (δ γ : ℕ) (hδ : 1024 ≤ δ) : 11 * (eliminationOrder δ * γ) ≤ δ ^ 14 * γ := by
  unfold eliminationOrder rho2
  have h4 : 11 ^ 11 ≤ δ ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
  have : 11 * (11 ^ 10 * δ ^ 10 * γ) = 11 ^ 11 * δ ^ 10 * γ := by ring
  rw [this, show δ ^ 14 = δ ^ 4 * δ ^ 10 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)

theorem lt_of_counting_bound (z δ γ P : ℕ) (hz : z ≤ 10) (hP : P ≤ δ ^ 10) :
    1 * P * (11 * (eliminationOrder δ * γ) + 0 * 1 + 1) ^ z < (eliminationOrder δ * γ + 1) ^ z * (eliminationOrder δ + 1) := by
  have h1 : (11 * (eliminationOrder δ * γ) + 0 * 1 + 1) ^ z ≤ 11 ^ 10 * (eliminationOrder δ * γ + 1) ^ z := by
    calc (11 * (eliminationOrder δ * γ) + 0 * 1 + 1) ^ z ≤ (11 * (eliminationOrder δ * γ + 1)) ^ z :=
          Nat.pow_le_pow_left (by omega) z
      _ = 11 ^ z * (eliminationOrder δ * γ + 1) ^ z := mul_pow _ _ _
      _ ≤ 11 ^ 10 * (eliminationOrder δ * γ + 1) ^ z :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hz)
  have hk : eliminationOrder δ = 11 ^ 10 * δ ^ 10 := by unfold eliminationOrder rho2; rfl
  have hpos : 0 < (eliminationOrder δ * γ + 1) ^ z := by positivity
  calc 1 * P * (11 * (eliminationOrder δ * γ) + 0 * 1 + 1) ^ z
        ≤ δ ^ 10 * (11 ^ 10 * (eliminationOrder δ * γ + 1) ^ z) := by
          rw [one_mul]; exact Nat.mul_le_mul hP h1
    _ = eliminationOrder δ * (eliminationOrder δ * γ + 1) ^ z := by rw [hk]; ring
    _ < (eliminationOrder δ * γ + 1) ^ z * (eliminationOrder δ + 1) := by nlinarith

end Elimination4

open MvPolynomial CyclicIsogenyBounds.G Elimination4 in
theorem integral_elimination_of_aux (h4 : IntegralAuxiliaryPolynomialExists) : IntegralEliminationExists := by
  classical
  intro z δ γ β m u v hz hδ hγ hβ hTriangle hdu hWeightEq hUnit hNormV
  set k := eliminationOrder δ with hk
  let I := (Fin z → Fin (k * γ + 1)) × Fin (k + 1)
  let Ψ : I → MvPolynomial (Fin 10) ℤ := fun ι =>
    monomial (monomialOfFin z (k * γ) ι.1) (1 : ℤ) * u ^ (k - ι.2.val) * v ^ ι.2.val
  have hDegLe : ∀ ι, (Ψ ι).totalDegree ≤ 11 * (k * γ) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc (Ψ ι).totalDegree ≤ (monomial (monomialOfFin z (k * γ) ι.1) (1 : ℤ)).totalDegree +
          (k - ι.2.val) * u.totalDegree + ι.2.val * v.totalDegree := by
          refine le_trans (totalDegree_mul _ _) (add_le_add (le_trans (totalDegree_mul _ _)
            (add_le_add le_rfl (totalDegree_pow _ _))) (totalDegree_pow _ _))
      _ ≤ 10 * (k * γ) + (k - ι.2.val) * γ + ι.2.val * γ := by
          gcongr
          exact le_trans (totalDegree_monomial_le _ _) (exponent_sum_le _ _ _)
      _ = 10 * (k * γ) + (k - ι.2.val + ι.2.val) * γ := by ring
      _ = 11 * (k * γ) := by rw [Nat.sub_add_cancel hi]; ring
  have hnorm : ∀ ι, mvPolynomialCoeffNorm (Ψ ι) ≤ 2 ^ (β * k) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc mvPolynomialCoeffNorm (Ψ ι) ≤ mvPolynomialCoeffNorm (monomial (monomialOfFin z (k * γ) ι.1) (1 : ℤ)) *
          mvPolynomialCoeffNorm (u ^ (k - ι.2.val)) * mvPolynomialCoeffNorm (v ^ ι.2.val) :=
          le_trans (Bounds20.coeff_norm_mul_le4 _ _)
            (Nat.mul_le_mul_right _ (Bounds20.coeff_norm_mul_le4 _ _))
      _ ≤ 1 * 2 ^ (β * (k - ι.2.val)) * 2 ^ (β * ι.2.val) := by
          gcongr
          · rw [Bounds20.coeff_norm_monomial4]; rfl
          · exact coeffNorm_pow_le2 _ _ _ hUnit
          · exact coeffNorm_pow_le2 _ _ _ hNormV
      _ = 2 ^ (β * k) := by
          rw [one_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hi]
  have hmNe : ∀ j : Fin 10, z ≤ j.val → m j ≠ 0 := by
    intro j hj h0
    have := (hTriangle j hj).1.1.2
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact this rfl
  have hCoeffSum : ∀ j : Fin 10, z ≤ j.val →
      ∑ i ∈ (Polynomial.C (m j)).support, mvPolynomialCoeffNorm ((Polynomial.C (m j)).coeff i) ≤ 2 ^ (β * k) := by
    intro j hj
    rw [Polynomial.support_C (hmNe j hj), Finset.sum_singleton, Polynomial.coeff_C_zero]
    refine le_trans (hTriangle j hj).2.2 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (sq_le_eliminationOrder δ hδ) (Nat.le_mul_of_pos_left _ hβ)
  have hP : ∏ j ∈ upperIndices (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree ≤ δ ^ 10 := by
    calc ∏ j ∈ upperIndices (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree
          ≤ δ ^ (upperIndices (n := 10) z).card := by
          refine Finset.prod_le_pow_card _ _ _ fun j hj => ?_
          rw [Polynomial.coeff_C_zero]
          exact (hTriangle j (Finset.mem_filter.mp hj).2).2.1
      _ ≤ δ ^ 10 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hcard : Fintype.card I = (k * γ + 1) ^ z * (k + 1) := by
    simp [I, Fintype.card_prod]
  obtain ⟨w, hw0, hwb, A, hA, -, hrel⟩ := h4 10 z 1 0 (11 * (k * γ)) (β * k)
    (fun j => Polynomial.C (m j)) I Ψ
    (fun j hj => by rw [Polynomial.coeff_C_zero]; exact (hTriangle j hj).1)
    (fun j _ i hi => by
      rw [Polynomial.coeff_C, if_neg (by omega)]; simp)
    hDegLe hnorm hCoeffSum
    (by rw [hcard]; exact lt_of_counting_bound z δ γ _ hz hP)
  have hCardLe : Fintype.card I + 10 * 1 * (11 * (k * γ) + 0 * 1 + 1) ^ 10 ≤ eliminationUnknownCount z δ γ := by
    unfold eliminationUnknownCount
    rw [hcard, ← hk]
    have := eleven_mul_le_degree δ γ hδ
    rw [← hk] at this
    gcongr
    omega
  have hB : ∀ ι, |w ι| ≤ (eliminationHeightBound2 z δ γ β : ℤ) := by
    intro ι
    refine le_trans (hwb ι) ?_
    unfold eliminationHeightBound2
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [← hk]
    gcongr
  let b : Fin (k + 1) → MvPolynomial (Fin 10) ℤ := fun i =>
    ∑ α : Fin z → Fin (k * γ + 1), monomial (monomialOfFin z (k * γ) α) (w (α, i))
  have hcoeff : ∀ i α, (b i).coeff (monomialOfFin z (k * γ) α) = w (α, i) := by
    intro i α
    simp only [b, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro α' _ hAlpha
      rw [if_neg]
      exact fun h => hAlpha (monomialOfFin_injective z (k * γ) hz h)
    · simp
  refine ⟨b, ?_, ?_, ?_⟩
  · obtain ⟨ι, hι⟩ := Function.ne_iff.mp hw0
    refine ⟨ι.2, fun h0 => hι ?_⟩
    have := hcoeff ι.2 ι.1
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [← this]
    rfl
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (vars_sum_subset _ _) (Finset.biUnion_subset.mpr fun α _ => ?_)
      by_cases hc : w (α, i) = 0
      · rw [hc, monomial_zero]; simp
      · rw [vars_monomial hc]; exact support_subset_lower _ _ _
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
      refine le_trans (totalDegree_monomial_le _ _) (le_trans (exponent_sum_le _ _ _) ?_)
      have := eleven_mul_le_degree δ γ hδ
      rw [← hk] at this
      omega
    · intro mon
      by_cases hex : ∃ α, monomialOfFin z (k * γ) α = mon
      · obtain ⟨α, rfl⟩ := hex
        rw [hcoeff]; exact hB _
      · have hex := not_exists.mp hex
        have : (b i).coeff mon = 0 := by
          simp only [b, coeff_sum, coeff_monomial]
          exact Finset.sum_eq_zero fun α _ => if_neg (hex α)
        rw [this, abs_zero]; exact Nat.cast_nonneg _
  · refine ⟨fun j => (A j).coeff 0, fun j => ?_, ?_⟩
    · show ((A j).coeff 0).totalDegree ≤ _
      have := hA j 0
      have h2 := eleven_mul_le_degree δ γ hδ
      rw [← hk] at h2
      omega
    · have h0 := hrel 0 (by norm_num)
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff] at h0
      simp only [Polynomial.coeff_mul_C] at h0
      rw [← sub_eq_zero, ← h0]
      congr 1
      simp only [b, Ψ, Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_mul_assoc, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]

end CyclicIsogenyBounds.E
