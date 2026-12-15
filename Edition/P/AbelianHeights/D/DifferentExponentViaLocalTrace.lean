/- Reading edition
Combines a simultaneous prime power congruence construction with trace divisibility, trace
congruences, and ideal contraction to bound exponents of the different.
-/

module
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

public section

namespace ArithmeticCore.AbelianHeights2

open NumberField

private theorem exists_local_indicator_in_ideal {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) (m : ℕ)
    (I : Ideal (𝓞 L)) (hIP : ¬ I ≤ P) :
    ∃ s ∈ I, s - 1 ∈ P ^ m ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      Q.under (𝓞 F) = P.under (𝓞 F) → Q ≠ P → s ∈ Q ^ m := by
  have hw0 : P.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have : (P.under (𝓞 F)).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under (𝓞 F) P) hw0
  have hPMaximal : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  obtain ⟨T, hMemT⟩ : ∃ T : Finset (Ideal (𝓞 L)),
      ∀ Q, Q ∈ T ↔ Q ∈ Ideal.primesOver (P.under (𝓞 F)) (𝓞 L) ∧ Q ≠ P :=
    ⟨(IsDedekindDomain.primesOver_finite (P.under (𝓞 F)) (𝓞 L)).toFinset.erase P,
      fun Q => by rw [Finset.mem_erase, Set.Finite.mem_toFinset, and_comm]⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal (𝓞 L), K = ∏ Q ∈ T, Q ^ m := ⟨_, rfl⟩
  have hJP : ¬ I * K ≤ P := by
    rw [Ideal.IsPrime.mul_le inferInstance]
    rintro (h | h)
    · exact hIP h
    · rw [hK] at h
      obtain ⟨Q, hQMem19, hQP⟩ := (Ideal.IsPrime.prod_le inferInstance).mp h
      obtain ⟨hQ, hNeZeroQ⟩ := (hMemT Q).mp hQMem19
      have : Q.IsPrime := hQ.1
      have hQNeBot : Q ≠ ⊥ := by
        rintro rfl
        exact hw0 (hQ.2.over.trans (Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))))
      have hQMaximal : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 hQNeBot
      exact hNeZeroQ (hQMaximal.eq_of_le hPMaximal.ne_top (Ideal.IsPrime.le_of_pow_le hQP))
  have hsup : P ^ m ⊔ I * K = ⊤ := by
    have h1 : P ⊔ I * K = ⊤ := by
      by_contra h
      exact hJP (le_sup_right.trans (hPMaximal.eq_of_le h le_sup_left).symm.le)
    simpa using Ideal.pow_sup_pow_eq_top (m := m) (n := 1) h1
  have hOneMem4 : (1 : 𝓞 L) ∈ P ^ m ⊔ I * K := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hOneMem4
  have hzI : z ∈ I := Ideal.mul_le_left (I := I) (J := K) hz
  refine ⟨z, hzI, ?_, ?_⟩
  · have hLt : z - 1 = -y := by rw [← hyz]; ring
    rw [hLt]
    exact neg_mem hy
  · intro Q hQ hPowNonnegQ hQP
    have hQMem19 : Q ∈ T := (hMemT Q).mpr ⟨⟨hQ, ⟨hPowNonnegQ.symm⟩⟩, hQP⟩
    rw [hK] at hz
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hQMem19)
      (Ideal.mul_le_right (I := I) (J := ∏ Q ∈ T, Q ^ m) hz)

theorem different_exponent_bound : differentExponentBound := by
  intro hDegree13 hFormulaAux hDeg10 hExistence6 F L _ _ _ _ _ _ P _ hP j m hn hm hm1 hD
  obtain ⟨a, ha0, haw, I, hIP, hSpan⟩ := hExistence6 F L P hP j m hm hm1
  obtain ⟨s, hISpec, hs1, hsAux4⟩ := exists_local_indicator_in_ideal (F := F) P hP m I hIP
  obtain ⟨c, t, hc, ht, htc⟩ := hDegree13 F L P m s hs1 hsAux4
  have hTC : t - (c : 𝓞 F) ∈ P.under (𝓞 F) ^ j := by
    apply hDeg10 F L P hP j m hm hm1
    rw [Ideal.mem_comap, map_sub, map_natCast]
    exact htc
  have hWeightLeFour : (c : 𝓞 F) ∉ P.under (𝓞 F) ^ j := by
    intro h
    obtain ⟨k, hk⟩ := hc
    apply hn
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨u, hu⟩ := hFormulaAux F L (P ^ m) a s ha0 hD (fun x hx => by
    rw [hSpan, mul_comm s x]
    exact Ideal.mul_mem_mul hx hISpec)
  have hut : a * u = t := RingOfIntegers.ext (hu.trans ht.symm)
  have hSlotAdd : t ∈ P.under (𝓞 F) ^ j := hut ▸ Ideal.mul_mem_right _ _ haw
  exact hWeightLeFour (by simpa using sub_mem hSlotAdd hTC)

end ArithmeticCore.AbelianHeights2
