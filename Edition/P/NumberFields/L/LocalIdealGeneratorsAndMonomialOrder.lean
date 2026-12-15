/- Reading edition
Establishes a local generator bound for prime ideals, constructs an ordering of bounded
monomials and bounds their number using total degree.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.W.WeightedPresentationAndCountingInputs
import P.NumberFields.B.BinaryPlaceTraceDualConstruction
import P.NumberFields.T.TraceDualCoversAndApproximationCounts
import P.NumberFields.C.CodifferentBoundsAndKernelLattices
import P.NumberFields.D.DenominatorClearingDuplicate
import P.NumberFields.R.ResidueEncodingAndTraceDualBounds
import P.NumberFields.S.SquarefreeExpansionByProductChains
import P.NumberFields.K.KernelApproximationAndIntegralLifts
import P.NumberFields.A.ApproximationParameterEstimates
import P.NumberFields.W.WeightedPolynomialCoefficientBounds
import P.NumberFields.B.BoundedSquarefreeKernelRelations
import P.NumberFields.W.WeightedTaylorRelationsAndGenerators
import P.NumberFields.O.OrderIdealsAndTruncatedTaylorLifts
import P.NumberFields.T.TaylorLinearizationAndIdealPowerInduction
import P.NumberFields.D.DifferentIdealAndEliminationBounds
import P.NumberFields.T.TracePolynomialTaylorInterpolation
import P.NumberFields.I.IntegralApproximationAndTaylorElimination
import P.NumberFields.B.BoundedTaylorRelationsFromGradients
import P.NumberFields.B.BoundedTaylorLiftsAndShearInversion
import P.NumberFields.I.ImplicitPolynomialApproximationBounds
import P.NumberFields.F.FrequencyProfilesAndTaylorSubstitution
import P.NumberFields.T.TruncatedWeightLeadingMonomials
import P.NumberFields.T.TranslatedMonomialsAndDyadicJets
import P.NumberFields.T.TruncatedTaylorShiftEstimates
import P.NumberFields.P.ProfileSubstitutionAndReplicatedFlags
import P.NumberFields.B.BoundedIntegralPresentationAssembly
import P.NumberFields.W.WeightedPresentationReduction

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
    by_contra! imported_bound_spec
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (imported_bound_spec i)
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

end

namespace ArithmeticCore.NumberFields

open Finset

private lemma mem_positive_exponents_iff {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ positiveDegreeIndicesBelow r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [positiveDegreeIndicesBelow, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma apply_le_degree2 {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma mul_add_lt_of_digit_lt {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def exponentRank {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma exponentRank_lt_of_precedes {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ positiveDegreeIndicesBelow r m)
    (hν : ν ∈ positiveDegreeIndicesBelow r m) (h : RefinedMonomialOrder i₁ i₂ ν μ) : exponentRank m i₁ i₂ ν < exponentRank m i₁ i₂ μ := by
  have hμm := (mem_positive_exponents_iff.1 hμ).2
  have hNuSpec := (mem_positive_exponents_iff.1 hν).2
  have hμ₁ := apply_le_degree2 μ i₁
  have hμ₂ := apply_le_degree2 μ i₂
  have hν₁ := apply_le_degree2 ν i₁
  have hν₂ := apply_le_degree2 ν i₂
  unfold exponentRank
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact mul_add_lt_of_digit_lt (mul_add_lt_of_digit_lt (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact mul_add_lt_of_digit_lt (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def swapExponents {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma swapExponents_apply {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    swapExponents i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [swapExponents, Finsupp.equivMapDomain_apply]

private lemma degree_swapExponents {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (swapExponents i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, swapExponents_apply]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma swapExponents_involutive {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    swapExponents i₁ i₂ (swapExponents i₁ i₂ μ) = μ := by
  ext j
  simp [swapExponents_apply]

private def exponentsAtMost (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma mem_exponentsAtMost_iff {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ exponentsAtMost r k ↔ μ.degree ≤ k := by
  simp only [exponentsAtMost, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_exponentsAtMost_le (r k : ℕ) : (exponentsAtMost r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : exponentsAtMost r 0 ⊆ {0} := by
      intro μ hμ
      rw [mem_exponentsAtMost_iff, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : exponentsAtMost r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ exponentsAtMost r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [mem_exponentsAtMost_iff] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, mem_exponentsAtMost_iff.2 hk⟩, by simp⟩
      · have hNonzero : ∃ i, μ i ≠ 0 := by
          by_contra imported_bound_spec
          simp only [not_exists, not_not] at imported_bound_spec
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => imported_bound_spec i] at hk
          omega
        obtain ⟨i, hi⟩ := hNonzero
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have hSubAddSingle : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have hDegSum2 : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← hSubAddSingle]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ exponentsAtMost r k := mem_exponentsAtMost_iff.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using hSubAddSingle
    calc (exponentsAtMost r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (exponentsAtMost r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma eq_single_of_degree_eq_coord {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem bounded_exponent_order_properties : monomialRankingAndCountStatement := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := positiveDegreeIndicesBelow r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have hCodeLtCard : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => exponentRank m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hCodeEq : exponentRank m i₁ i₂ μ = exponentRank m i₁ i₂ ν := by
        rcases lt_trichotomy (exponentRank m i₁ i₂ μ) (exponentRank m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (mul_add_lt_of_digit_lt hlt (hCodeLtCard μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (mul_add_lt_of_digit_lt hgt (hCodeLtCard ν hν)))
      have hc : code μ = code ν := by
        simp only [hCodeEq] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact mul_add_lt_of_digit_lt (exponentRank_lt_of_precedes hμ hν h) (hCodeLtCard ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (swapExponents i₁ i₂) (swapExponents i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_positive_exponents_iff, degree_swapExponents]
      exact mem_positive_exponents_iff.1 hμ
    · intro μ hμ
      rw [mem_positive_exponents_iff, degree_swapExponents]
      exact mem_positive_exponents_iff.1 hμ
    · intro μ _
      exact swapExponents_involutive i₁ i₂ μ
    · intro μ _
      exact swapExponents_involutive i₁ i₂ μ
    · intro μ _
      rw [degree_swapExponents, swapExponents_apply, Equiv.swap_apply_right]
  · calc (positiveDegreeIndicesBelow r m).card ≤ (exponentsAtMost r m).card := by
          refine card_le_card fun μ hμ => mem_exponentsAtMost_iff.2 ?_
          exact (mem_positive_exponents_iff.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_exponentsAtMost_le r m
  · have hsub : (positiveDegreeIndicesBelow r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨hMuMem, hDegSum2⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (eq_single_of_degree_eq_coord hDegSum2).symm⟩
      rw [mem_Ico, ← hDegSum2]
      exact mem_positive_exponents_iff.1 hMuMem
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem bounded_exponent_order : monomialRankingAndCountStatement := bounded_exponent_order_properties

end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields

theorem encoding_and_denominator_properties : WeightedPresentationInputs where
  code := exists_bounded_squarefree_trace_duals
  auxiliaryNumerator2 := assemble_approximation_count_bound house_count_lower_bound exists_bounded_trace_integral_cover ideal_box_count_upper_bound
      trace_approx_count_le_cover_mul (trace_multiplier_ideal_of_house_bound trace_integral_house_lower_bound)
  denominator := bounded_denominator_clearing
  finite := exists_bounded_residue_encoding
  infinite := exists_bounded_squarefree_remainder
  kernel := integer_kernel_approximation
  jacobianMatrix := parameter_choice_assembly2
  dual_final_assembly := weighted_polynomial_estimates
  extend := bounded_presentation_of_shift
  value := bounded_value_lift_of_presentation
  generators := bounded_kernel_relations
  not_dvd_different_of_not_mem := weighted_relations_of_taylor_bounds exists_bounded_trace_dual_basis linear_taylor_relation
      polynomial_weight_bound_laws
  conductor := taylor_generation_cubic_scaling
  maximal := maximal_generators_over_prime
  base17 := local_generators_of_surjective_aeval
  power := taylor_vanishing_of_generator_property
  symbol := taylor_elimination_step_assembly
  germs := trace_interpolation_polynomial_exists
  jets := bounded_taylor_lift_assembly
  integral3 := bounded_linear_taylor_relations
  normal := bounded_taylor_shear_data
  inverse := exists_truncated_shear_inverse
  parameter := bounded_implicit_approximation
  small := derive_from_point_reduction
  monomial := coeff_aeval_prod_of_not_related
  shift := dyadic_jet_substitution_assembly
  order := bounded_exponent_order
  flag := assemble_truncated_shift_estimates
  construct_replicated_shift_flag := replicated_shift_flag_reduction
  presentation := bounded_presentation_reduction
  data := weighted_presentation_reduction

theorem bound_of_encoding_properties : weightedPresentationStatement := weighted_presentation_of_inputs encoding_and_denominator_properties

end ArithmeticCore.NumberFields
