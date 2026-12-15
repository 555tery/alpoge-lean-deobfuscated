/- Reading edition
Combines local principality in Dedekind domains with a reduction in the number of
generators to obtain local generators under surjective polynomial evaluation.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField MvPolynomial

private theorem exists_local_prime_generators {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (hNonzero : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have hSpanRepr : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have htNotMem : t ∉ I := fun h ↦ ht (hIM h)
  have hPiNotMem : π ∉ I := by
    intro h
    refine hNonzero (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left htNotMem
  have hgMem : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (hgMem i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := hSpanRepr π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have hTPiEq : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, hTPiEq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have hDiffMem : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right hPiNotMem
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! hAllMem3
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (hAllMem3 i)
    exact ht (by simpa using M.add_mem (hIM hDiffMem) hs)
  have hgjNotMem : g j ∉ I := by
    intro hcjMem
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ hcjMem) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact hPiNotMem h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with hIndexJ
  have heMem : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [hIndexJ, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have hcjtNotMem : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := hSpanRepr P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (heMem i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have hSumMulEq : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [hSumMulEq]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (heMem i)))
      exact (hI.mem_or_mem this).resolve_right hgjNotMem
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have hNFG : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, hwSpec⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv hcjtNotMem
    have hMkQEq : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * hwSpec - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [hMkQEq]
    exact add_mem (Submodule.smul_mem_smul (hgMem j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', hSubOneMem, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N hNFG hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' hSubOneMem
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0

private theorem exists_local_principal_generator {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, hPiNotMemSq⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply hPiNotMemSq
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm

private theorem value_eq_aeval_squarefree_sum {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    value2 s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [value2, squarefreeMonomialDerivative, map_sum, map_prod]

theorem local_generators_of_surjective_aeval : localKernelGeneratorsReduction := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with hPhiEq4
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (value_eq_aeval_squarefree_sum s c).symm.trans hc⟩
  have hrel : evaluationIdeal s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have hMapMax : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at hMapMax
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 hMapMax)
  have hNonzero : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have hKerPrime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, hqMem⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq hqMem
  obtain ⟨π, hπ, a, ha, hloc⟩ := exists_local_principal_generator hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine exists_local_prime_generators hM hle hNonzero g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩

end ArithmeticCore.NumberFields
