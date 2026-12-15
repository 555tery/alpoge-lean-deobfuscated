/- Reading edition
If an element of M lies locally in Qᵏ at every prime Q above p up to a unit, then
multiplying by some t ∉ p makes it integral in all those Qᵏ.
-/

import Mathlib
import P.Analytic.L.LocalTensorNormSubgroups

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

namespace PrimePowerIntegrality

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem exists_denominator_clearing_mod_prime_pow [IsGalois K M] {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (k : ℕ)
    (m : M) (h : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∃ y z : 𝓞 M, y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M)) :
    ∃ (t : 𝓞 K) (w : 𝓞 M), t ∉ p ∧
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ k) ∧
      algebraMap K M (t : K) * m = (w : M) := by
  classical
  have : p.IsMaximal := hp
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have hPrimesOverIff : ∀ Q : Ideal (𝓞 M), Q ∈ p.primesOver (𝓞 M) ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
    intro Q
    constructor
    · rintro ⟨hQp, hQl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hQl.over.symm⟩
    · rintro ⟨hQMaximal2, hLiesOver8⟩
      exact ⟨hQMaximal2.isPrime, ⟨hLiesOver8.symm⟩⟩
  set S : Finset (Ideal (𝓞 M)) := (IsDedekindDomain.primesOver_finite p (𝓞 M)).toFinset with hS4
  have hMemS : ∀ Q, Q ∈ S ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := fun Q => by
    rw [hS4, Set.Finite.mem_toFinset]
    exact hPrimesOverIff Q
  have h' : ∀ Q : Ideal (𝓞 M), ∃ y z : 𝓞 M,
      Q ∈ S → y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M) := by
    intro Q
    by_cases hQ : Q ∈ S
    · obtain ⟨y, z, h1, h2, h3⟩ := h Q ((hMemS Q).1 hQ).1 ((hMemS Q).1 hQ).2
      exact ⟨y, z, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hQ⟩
  choose y z hyz using h'
  have he : ∀ Q ∈ S, ∃ e : 𝓞 M, e ∈ ∏ Q' ∈ S.erase Q, Q' ^ (k + 1) ∧ e ∉ Q := by
    intro Q hQ
    have hQMaximal2 := ((hMemS Q).1 hQ).1
    have hnle : ¬ (∏ Q' ∈ S.erase Q, Q' ^ (k + 1)) ≤ Q := by
      rw [Ideal.IsPrime.prod_le hQMaximal2.isPrime]
      rintro ⟨Q', hQ', hle⟩
      have h1 : Q' ≤ Q := Ideal.IsPrime.le_of_pow_le (hP := hQMaximal2.isPrime) hle
      exact (Finset.ne_of_mem_erase hQ')
        ((((hMemS Q').1 (Finset.mem_of_mem_erase hQ')).1).eq_of_le hQMaximal2.ne_top h1)
    obtain ⟨e, he1, heNotMem⟩ := SetLike.not_le_iff_exists.1 hnle
    exact ⟨e, he1, heNotMem⟩
  choose! e he using he
  have hOffDiag : ∀ Q ∈ S, ∀ Q' ∈ S, Q' ≠ Q → e Q' ∈ Q ^ (k + 1) := by
    intro Q hQ Q' hQ' hNe
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q'' => Q'' ^ (k + 1))
      (Finset.mem_erase.2 ⟨hNe.symm, hQ⟩)) (he Q' hQ').1
  set Y : 𝓞 M := ∑ Q ∈ S, e Q * y Q with hY
  set W : 𝓞 M := ∑ Q ∈ S, e Q * z Q with hW
  have hWY : (W : M) = m * (Y : M) := by
    rw [hW, hY]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h3 := (hyz Q hQ).2.2
    linear_combination (-((e Q : 𝓞 M) : M)) * h3
  have hYNotMem : ∀ Q ∈ S, Y ∉ Q := by
    intro Q hQ hYMem
    have hQMaximal2 := ((hMemS Q).1 hQ).1
    have hSumMem : ∑ Q' ∈ S.erase Q, e Q' * y Q' ∈ Q :=
      Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
        (Ideal.pow_le_self (Nat.succ_ne_zero k)
          (hOffDiag Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
    rw [hY, ← Finset.add_sum_erase _ _ hQ] at hYMem
    have h2 : e Q * y Q ∈ Q := by
      have h3 := Q.sub_mem hYMem hSumMem
      simpa using h3
    rcases hQMaximal2.isPrime.mem_or_mem h2 with h3 | h3
    · exact (he Q hQ).2 h3
    · exact (hyz Q hQ).1 h3
  have hWMem : ∀ Q ∈ S, W ∈ Q ^ k := by
    intro Q hQ
    rw [hW, ← Finset.add_sum_erase _ _ hQ]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hyz Q hQ).2.1) ?_
    exact Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.le_succ k)
        (hOffDiag Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ Y =
      algebraMap (𝓞 K) (𝓞 M) t := ⟨_, prod_galRestrict_eq_norm (𝓞 K) K M (𝓞 M) Y⟩
  have hdvd : Y ∣ algebraMap (𝓞 K) (𝓞 M) t := by
    rw [← ht]
    have h1 := Finset.dvd_prod_of_mem (fun σ : Gal(M/K) => galRestrict (𝓞 K) K M (𝓞 M) σ Y)
      (Finset.mem_univ 1)
    simpa using h1
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨t, W * c, ?_, fun Q hQMaximal2 hLiesOver8 => Ideal.mul_mem_right _ _ (hWMem Q ((hMemS Q).2 ⟨hQMaximal2, hLiesOver8⟩)), ?_⟩
  · intro htp
    obtain ⟨maxIdeal, hMaximal, hLiesOver4⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hUnderEq2 : maxIdeal.under (𝓞 K) = p := hLiesOver4.over.symm
    have hmem : algebraMap (𝓞 K) (𝓞 M) t ∈ maxIdeal := by
      rw [← hUnderEq2] at htp
      exact Ideal.mem_comap.1 htp
    rw [← ht] at hmem
    obtain ⟨σ, -, hσ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hMaximal.isPrime)).1 hmem
    set conjIdeal : Ideal (𝓞 M) := maxIdeal.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hQLower
    have hComapMaximal : conjIdeal.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (EquivLike.surjective _)
    have hComapUnder : conjIdeal.under (𝓞 K) = p := by
      rw [← hUnderEq2]
      ext x
      change algebraMap (𝓞 K) (𝓞 M) x ∈ conjIdeal ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ maxIdeal
      rw [hQLower, Ideal.mem_comap, AlgEquiv.commutes]
    exact hYNotMem conjIdeal ((hMemS conjIdeal).2 ⟨hComapMaximal, hComapUnder⟩) (Ideal.mem_comap.2 hσ)
  · have h1 : algebraMap K M (t : K) = ((algebraMap (𝓞 K) (𝓞 M) t : 𝓞 M) : M) := rfl
    rw [h1, hc, show ((Y * c : 𝓞 M) : M) = (Y : M) * (c : M) from rfl,
      show ((W * c : 𝓞 M) : M) = (W : M) * (c : M) from rfl, hWY]
    ring

end PrimePowerIntegrality

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
