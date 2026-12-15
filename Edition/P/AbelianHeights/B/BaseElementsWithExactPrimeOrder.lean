/- Reading edition
Constructs a nonzero base integer whose extended principal ideal has a prescribed exact
prime exponent and a remaining factor outside that prime.
-/

module
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

public section

namespace ArithmeticCore.AbelianHeights2

open NumberField

private lemma span_eq_pow_mul_of_exact_order {A : Type*} [CommRing A] [IsDedekindDomain A]
    {w : Ideal A} {j : ℕ} {a : A} (ha : a ∈ w ^ j) (ha' : a ∉ w ^ (j + 1)) :
    ∃ J : Ideal A, ¬ J ≤ w ∧ Ideal.span {a} = w ^ j * J := by
  have hdvd : w ^ j ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  obtain ⟨J, hIndexJ⟩ := hdvd
  refine ⟨J, fun hJMem7 => ha' ?_, hIndexJ⟩
  have hle : Ideal.span {a} ≤ w ^ (j + 1) := by
    rw [hIndexJ, pow_succ]
    exact Ideal.mul_mono_right hJMem7
  exact (Ideal.span_singleton_le_iff_mem _).mp hle

theorem exists_local_uniformizer_elem : existsLocalUniformizerElem := by
  intro F L _ _ _ _ _ P _ hP j m hm hm'
  set w := P.under (𝓞 F)
  have hw0 : w ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have hw1 : w ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  obtain ⟨a, ha, ha'⟩ :=
    SetLike.exists_of_lt (Ideal.pow_right_strictAnti w hw0 hw1 (Nat.lt_succ_self j))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha' (Ideal.zero_mem _)
  obtain ⟨J, hJMem7, hIndexJ⟩ := span_eq_pow_mul_of_exact_order ha ha'
  obtain ⟨I₀, hI₀⟩ := hm
  have hNotLe2 : ¬ I₀ ≤ P := by
    intro h
    apply hm'
    rw [hI₀, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
  have hJP : ¬ J.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P := by
    intro h
    exact hJMem7 (Ideal.map_le_iff_le_comap.mp h)
  refine ⟨a, ha0, ha, I₀ * J.map (algebraMap (𝓞 F) (𝓞 L)), ?_, ?_⟩
  · intro h
    rcases (Ideal.IsPrime.mul_le inferInstance).mp h with h | h
    · exact hNotLe2 h
    · exact hJP h
  · have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) hIndexJ
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, hI₀, mul_assoc] at this
    exact this

end ArithmeticCore.AbelianHeights2
