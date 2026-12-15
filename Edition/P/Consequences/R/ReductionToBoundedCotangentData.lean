/- Reading edition
Uses finite ideal generators and common denominators to transfer cotangent data and derive
height bounds from uniform numerator support and conductor estimates.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial IsDedekindDomain ArithmeticCore.Specialization16

section Helpers
variable {k : Type} [Field k] {r : ℕ}

private def tangentVanishingIdeal (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L) :
    Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {p | aeval x p = 0 ∧ ∑ l, y l * aeval x (pderiv l p) = 0}
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨by simp [hp, hq], ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp', hq', add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro a p ⟨hp, hp'⟩
    have h : ∀ l, aeval x (pderiv l (a * p)) = aeval x a * aeval x (pderiv l p) := by
      intro l; simp [Derivation.leibniz, hp]
    refine ⟨by simp [hp], ?_⟩
    simp only [smul_eq_mul, h, mul_left_comm _ (aeval x a), ← Finset.mul_sum, hp', mul_zero]

private lemma forall_mem_iff_of_span_eq {R : Type} [CommSemiring R] {ι ι' : Type} {ρ : ι → R}
    {ρ' : ι' → R} (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) (J : Ideal R) :
    (∀ i, ρ i ∈ J) ↔ ∀ j, ρ' j ∈ J := by
  have key : ∀ {κ : Type} (σ : κ → R), (∀ i, σ i ∈ J) ↔ Ideal.span (Set.range σ) ≤ J :=
    fun σ => by rw [Ideal.span_le, Set.range_subset_iff]; rfl
  rw [key, key, h]

private lemma tangent_iff_of_ideal_span_eq {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι' → MvPolynomial (Fin (r + 1)) k}
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {L : Type} [Field L]
    [Algebra k L] (x y : Fin (r + 1) → L) : IsTangentData ρ x y ↔ IsTangentData ρ' x y :=
  and_congr_right' (forall_mem_iff_of_span_eq h (tangentVanishingIdeal L x y))

private lemma ideal_span_mul_nonzero_const {ι : Type} (σ : ι → MvPolynomial (Fin (r + 1)) k) {m : k}
    (hm : m ≠ 0) : Ideal.span (Set.range fun i => C m * σ i) = Ideal.span (Set.range σ) := by
  simp_rw [← smul_eq_mul, ← Set.smul_set_range]
  exact Submodule.span_smul_eq_of_isUnit _ _ ((isUnit_iff_ne_zero.mpr hm).map C)

private lemma exists_finset_same_ideal_span {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ s : Finset ι, Ideal.span (Set.range fun i : s => ρ i) = Ideal.span (Set.range ρ) := by
  have hc := (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian (Ideal.span (Set.range ρ)))
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup (fun i => Ideal.span {ρ i})
    (by rw [Ideal.span, Submodule.span_range_eq_iSup])
  refine ⟨s, le_antisymm (Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)) (hs.trans ?_)⟩
  exact iSup₂_le fun i hi => Ideal.span_mono (by rintro _ rfl; exact ⟨⟨i, hi⟩, rfl⟩)

private lemma specialise_add (θ : k) (p q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    specialise2 θ (p + q) = specialise2 θ p + specialise2 θ q :=
  map_add _ _ _

private lemma specialise_mul (θ : k) (p q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    specialise2 θ (p * q) = specialise2 θ p * specialise2 θ q :=
  map_mul _ _ _

private lemma specialise_natCast_mul (θ : k) (n : ℕ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    specialise2 θ (C (n : ℤ) * q) = C (n : k) * specialise2 θ q := by
  simp [specialise2, map_natCast]

private lemma exists_scaled_constant_specialisation [NumberField k] (θ : k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (x : k) : ∃ m : ℕ, 0 < m ∧
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, specialise2 θ q = C ((m : k) * x) := by
  have hx : x ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ θ), hθ]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, one_pos, X none, by simp [specialise2]⟩
  | algebraMap c =>
    refine ⟨c.den, c.den_pos, C c.num, ?_⟩
    have hc : (c.den : k) * algebraMap ℚ k c = (c.num : k) := by
      rw [eq_ratCast]; exact_mod_cast Rat.den_mul_eq_num c
    rw [hc]
    simp [specialise2]
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, p, hp⟩ := hx
    obtain ⟨n, hn, q, hq⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * p + C (m : ℤ) * q, ?_⟩
    rw [specialise_add, specialise_natCast_mul, specialise_natCast_mul, hp, hq, ← C_mul, ← C_mul,
      ← C_add]
    congr 1
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, p, hp⟩ := hx
    obtain ⟨n, hn, q, hq⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, p * q, ?_⟩
    rw [specialise_mul, hp, hq, ← C_mul]
    congr 1
    push_cast
    ring

private lemma exists_scaled_polynomial_specialisation [NumberField k] (θ : k)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (P : MvPolynomial (Fin (r + 1)) k) :
    ∃ m : ℕ, 0 < m ∧
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, specialise2 θ q = C (m : k) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨m, hm, q, hq⟩ := exists_scaled_constant_specialisation (r := r) θ hθ a
    exact ⟨m, hm, q, by rw [hq, C_mul]⟩
  | add P Q hP hQ =>
    obtain ⟨m, hm, p, hp⟩ := hP
    obtain ⟨n, hn, q, hq⟩ := hQ
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * p + C (m : ℤ) * q, ?_⟩
    rw [specialise_add, specialise_natCast_mul, specialise_natCast_mul, hp, hq]
    push_cast
    simp only [C_mul]
    ring
  | mul_X P l hP =>
    obtain ⟨m, hm, p, hp⟩ := hP
    refine ⟨m, hm, p * X (some l), ?_⟩
    rw [specialise_mul, hp, mul_assoc]
    simp [specialise2]

private lemma exists_common_scaled_specialisations [NumberField k] {τ : Type} [Finite τ]
    (θ : k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (P : τ → MvPolynomial (Fin (r + 1)) k) :
    ∃ m : ℕ, 0 < m ∧ ∀ j,
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, specialise2 θ q = C (m : k) * P j := by
  classical
  have := Fintype.ofFinite τ
  choose m hm q hq using fun j => exists_scaled_polynomial_specialisation θ hθ (P j)
  refine ⟨∏ j, m j, Finset.prod_pos fun j _ => hm j,
    fun j => ⟨C ((∏ i ∈ Finset.univ.erase j, m i : ℕ) : ℤ) * q j, ?_⟩⟩
  rw [specialise_natCast_mul, hq j, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc,
    ← C_mul]
  push_cast
  rfl

end Helpers

section Transfer
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ρ' : ι' → MvPolynomial (Fin (r + 1)) k}

private def CotangentGenerators.transfer (ω : CotangentGenerators ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) (m : k) (hm : m ≠ 0) :
    CotangentGenerators ρ' where
  M := ω.M
  g := ω.g
  c a b l := C m * ω.c a b l
  homogeneous a b l := by simpa using (ω.homogeneous a b l).C_mul m
  glue L _ _ x y hxy a b b' := by
    have := ω.glue L x y ((tangent_iff_of_ideal_span_eq h x y).2 hxy) a b b'
    simp only [map_mul, aeval_C, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm, this, mul_left_comm]
  mvPolynomial_of_separately_polynomial L _ _ x y hxy := by
    have hm' : algebraMap k L m ≠ 0 := (map_ne_zero_iff _ (algebraMap k L).injective).mpr hm
    simp only [map_mul, aeval_C, mul_assoc, ← Finset.mul_sum, mul_eq_zero, hm', false_or]
    exact ω.mvPolynomial_of_separately_polynomial L x y ((tangent_iff_of_ideal_span_eq h x y).2 hxy)

private lemma CotangentGenerators.closed_transfer (ω : CotangentGenerators ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {m : k} (hm : m ≠ 0)
    (hω : ω.Closed2) : (ω.transfer h m hm).Closed2 := by
  intro L _ _ x y y' hy hy' a b hb hyb hyOne
  have := hω L x y y' ((tangent_iff_of_ideal_span_eq h x y).2 hy)
    ((tangent_iff_of_ideal_span_eq h x y').2 hy') a b hb hyb hyOne
  simp only [CotangentGenerators.transfer, pderiv_C_mul, map_mul, aeval_C, mul_assoc, ← Finset.mul_sum, this,
    mul_zero]

private lemma CotangentGenerators.mem_locus_of_transfer (ω : CotangentGenerators ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {m : k} (hm : m ≠ 0) {E : Type}
    [Field E] [Algebra k E] {z : Fin (r + 1) → E} (hz : (ω.transfer h m hm).HasFullRankDifferentialModel z) :
    ω.HasFullRankDifferentialModel z := by
  obtain ⟨b, K, _, _, ξ, hzb, hξ, hadj, hρ, hG, hpos, hSpan⟩ := hz
  unfold CotangentGenerators.HasFullRankDifferentialModel
  refine ⟨b, K, inferInstance, inferInstance, ξ, hzb, hξ, hadj, ?_, hG, hpos, ?_⟩
  · have := forall_mem_iff_of_span_eq h
      (RingHom.ker ((aeval ξ).toRingHom.comp (map (algebraMap k E))))
    simp only [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      at this
    exact this.2 hρ
  · have he : algebraMap k E m ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).mpr hm
    have hWitness : (fun a => ∑ l, aeval ξ (map (algebraMap k E) ((ω.transfer h m hm).c a b l)) •
        KaehlerDifferential.D E K (ξ l)) = fun a => algebraMap k E m • ∑ l,
          aeval ξ (map (algebraMap k E) (ω.c a b l)) • KaehlerDifferential.D E K (ξ l) := by
      funext a
      simp only [CotangentGenerators.transfer, map_mul, map_C, aeval_C, mul_smul, Finset.smul_sum,
        algebraMap_smul]
    rw [hWitness] at hSpan
    change finrank E (Submodule.span E (Set.range fun a : Fin ω.g => algebraMap k E m • ∑ l,
      aeval ξ (map (algebraMap k E) (ω.c a b l)) • KaehlerDifferential.D E K (ξ l))) = _ at hSpan
    rwa [← Set.smul_set_range,
      Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr he)] at hSpan

end Transfer

section Count
open IsDedekindDomain.HeightOneSpectrum

private lemma sum_log_abs_norm_le_finrank_mul_log2 {F : Type} [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 0 < m)
    (hT : ∀ v ∈ T, (m : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * Real.log m := by
  have hNonzero : ∀ v ∈ T, ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≠ 0 := fun v _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [← Real.log_prod hNonzero, ← Real.log_pow]
  have hdvd : ∏ v ∈ T, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) fun v hWitness => ?_
    · have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hT v hWitness
  have hle := Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hle
  apply Real.log_le_log
    (Finset.prod_pos fun v hWitness => lt_of_le_of_ne (Nat.cast_nonneg _) (hNonzero v hWitness).symm)
  exact_mod_cast hle

private lemma logNumeratorSupport_natCast_mul_le {r : ℕ} {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (t : F) (e : ℕ) {m : ℕ} (hm : 0 < m) :
    logCoordinateRadical z ((m : F) * t) e ≤ logCoordinateRadical z t e + finrank ℚ F * Real.log m := by
  classical
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set A := {v : HeightOneSpectrum (𝓞 F) |
    ∃ b, v.valuation F ((m : F) * t) < v.valuation F (z b) ^ e}
  set B := {v : HeightOneSpectrum (𝓞 F) | ∃ b, v.valuation F t < v.valuation F (z b) ^ e}
  have hf : ∀ v, 0 ≤ f v := fun v => Real.log_natCast_nonneg _
  have hlog : 0 ≤ finrank ℚ F * Real.log m :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hBA : B ⊆ A := by
    rintro v ⟨b, hb⟩
    refine ⟨b, lt_of_le_of_lt ?_ hb⟩
    rw [map_mul]
    exact mul_le_of_le_one_left' (by
      rw [← map_natCast (algebraMap (𝓞 F) F)]; exact v.valuation_le_one _)
  have hAB : ∀ v ∈ A, v ∉ B → (m : 𝓞 F) ∈ v.asIdeal := by
    rintro v ⟨b, hb⟩ hWitness
    rw [← valuation_lt_one_iff_mem (K := F)]
    by_contra h1
    have hFirst : 1 ≤ v.valuation F (m : F) := by simpa using not_lt.mp h1
    apply hWitness
    refine ⟨b, lt_of_le_of_lt ?_ hb⟩
    rw [map_mul]
    exact le_mul_of_one_le_left' hFirst
  change ∑ᶠ v ∈ A, f v ≤ ∑ᶠ v ∈ B, f v + _
  have hB0 : 0 ≤ ∑ᶠ v ∈ B, f v := finsum_nonneg fun v => finsum_nonneg fun _ => hf v
  by_cases hA : A.Finite
  · have hBf := hA.subset hBA
    rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hBf,
      ← Finset.sum_sdiff ((Set.Finite.toFinset_subset_toFinset (hs := hBf) (ht := hA)).mpr hBA),
      add_comm]
    gcongr
    refine sum_log_abs_norm_le_finrank_mul_log2 _ hm fun v hWitness => ?_
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hWitness
    exact hAB v hWitness.1 hWitness.2
  · have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun v => by
      have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
      have h1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    rw [finsum_mem_eq_zero_of_infinite (by rwa [hsupp, Set.inter_univ])]
    linarith

end Count

section SelectionBounds

private def size {σ : Type} (q : MvPolynomial σ ℤ) : ℕ :=
  q.totalDegree + ArithmeticCore.V.Vojta.coeffL1Norm q

private lemma bounded_of_size_le {σ : Type} {q : MvPolynomial σ ℤ} {g : ℕ} (h : size q ≤ g) :
    ArithmeticCore.V.Vojta.Bounded2 g q := by
  unfold size at h
  have := Nat.lt_two_pow_self (n := g)
  exact ArithmeticCore.V.Vojta.bounded_iff.mpr ⟨by omega, by omega⟩

private lemma exists_primitive_element_with_int_relation (k : Type) [Field k] [NumberField k] :
    ∃ θ : k, IntermediateField.adjoin ℚ {θ} = ⊤ ∧
      ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aeval (fun _ => θ) μ = 0 := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (IsAlgebraic.of_finite ℚ θ)
  refine ⟨θ, hθ, (uniqueAlgEquiv ℤ Unit).symm p,
    (map_ne_zero_iff _ (uniqueAlgEquiv ℤ Unit).symm.injective).mpr hp0, ?_⟩
  rw [MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv_symm, ← Polynomial.aeval_def, hp]

private lemma exists_finite_scaled_data_of_size {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (hμ : aeval (fun _ => θ) μ = 0) (ω : CotangentGenerators ρ)
    (g₀ : ℕ) :
    ∃ (S : Finset ι) (m₁ : ℕ) (hSpan : Ideal.span (Set.range ρ) =
        Ideal.span (Set.range fun i : S => C (m₁ : k) * ρ i)) (m : k) (hm : m ≠ 0) (g : ℕ),
      g₀ ≤ g ∧ DataOfSize2 g θ (fun i : S => C (m₁ : k) * ρ i) (ω.transfer hSpan m hm) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_same_ideal_span ρ
  obtain ⟨m₁, hm₁, hq₁⟩ := exists_common_scaled_specialisations θ hθ fun i : S => ρ i
  choose q₁ hq₁ using hq₁
  obtain ⟨m₂, hm₂, hq₂⟩ := exists_common_scaled_specialisations θ hθ
    fun x : Fin ω.g × Fin (r + 1) × Fin (r + 1) => ω.c x.1 x.2.1 x.2.2
  choose q₂ hq₂ using hq₂
  have hSpan : Ideal.span (Set.range ρ) =
      Ideal.span (Set.range fun i : S => C (m₁ : k) * ρ i) := by
    rw [ideal_span_mul_nonzero_const _ (Nat.cast_ne_zero.mpr hm₁.ne'), hS]
  let g := g₀ + size μ + ∑ i, size (q₁ i) + ∑ x, size (q₂ x) + S.card + (r + 1) + ω.M + ω.g
  have h₁ : ∀ i, size (q₁ i) ≤ g := fun i => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q₁ j))) (Finset.mem_univ i)
    omega
  have h₂ : ∀ x, size (q₂ x) ≤ g := fun x => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q₂ j))) (Finset.mem_univ x)
    omega
  refine ⟨S, m₁, hSpan, m₂, Nat.cast_ne_zero.mpr hm₂.ne', g, by omega, hθ,
    ⟨μ, hμ0, bounded_of_size_le (by omega), hμ⟩, by simp only [Fintype.card_coe]; omega,
    by omega, by simp only [CotangentGenerators.transfer]; omega, by simp only [CotangentGenerators.transfer]; omega,
    fun i => ⟨q₁ i, bounded_of_size_le (h₁ i), hq₁ i⟩,
    fun a b l => ⟨q₂ (a, b, l), bounded_of_size_le (h₂ _), hq₂ (a, b, l)⟩⟩

end SelectionBounds

theorem height_off_divisor_of_support_bound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (h : UniformNumeratorSupportHeightBound A B) :
    HeightBoundOffDivisor := by
  classical
  intro k _ _ r ι ρ deg hIndexWeightEq ⟨ω⟩ s e he hs d
  obtain ⟨θ, hθ, μ, hμ0, hμ⟩ := exists_primitive_element_with_int_relation k
  obtain ⟨m₃, hmThreeBound, q₃, hThirdAux⟩ := exists_scaled_polynomial_specialisation θ hθ s
  obtain ⟨S, m₁, hSpan, m, hm, g, hg, hData4⟩ := exists_finite_scaled_data_of_size hθ hμ0 hμ ω (size q₃ + e)
  have hhom : (specialise2 θ q₃).IsHomogeneous e := by rw [hThirdAux]; exact hs.C_mul _
  refine ⟨A g + A g * d * Real.log m₃ + B g d, fun F _ _ _ hDiff z hz hAtomCount2 => ?_⟩
  have hVal2 : aeval z (specialise2 θ q₃) = (m₃ : F) * aeval z s := by simp [hThirdAux]
  have hsz' : aeval z (specialise2 θ q₃) ≠ 0 := by
    rw [hVal2]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hmThreeBound.ne') hAtomCount2
  have hMainBound := h g k θ r S (fun i : S => C (m₁ : k) * ρ i) (fun i => deg i)
    (fun i => (hIndexWeightEq i).C_mul _) (ω.transfer hSpan m hm) hData4 q₃ e
    (bounded_of_size_le (by omega)) he (by omega) hhom F z (fun i => by simp [hz]) hsz'
  have hCount := logNumeratorSupport_natCast_mul_le z (aeval z s) e hmThreeBound
  rw [hVal2] at hMainBound
  rw [hDiff] at hMainBound hCount
  have hL := log_abs_discr_nonneg15 F
  have hDataZ := logNumeratorSupport_nonneg z (aeval z s) e
  have hlm : 0 ≤ Real.log m₃ := Real.log_natCast_nonneg _
  have hA : (0 : ℝ) ≤ A g := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B g d := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hAConditions : 0 ≤ (A g : ℝ) * d * Real.log m₃ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hCount hA, mul_nonneg hAConditions (add_nonneg hDataZ hL),
    mul_nonneg hA (add_nonneg hDataZ hL), mul_nonneg hB hDataZ, mul_nonneg hA hDataZ]

theorem height_outside_locus_of_conductor (B : ℕ → ℕ → ℕ) (h : UniformHeightConductorBound B) : HeightBoundOutsideLocus := by
  classical
  intro k _ _ r ι ρ deg hIndexWeightEq ω hω d
  obtain ⟨θ, hθ, μ, hμ0, hμ⟩ := exists_primitive_element_with_int_relation k
  obtain ⟨S, m₁, hSpan, m, hm, g, -, hData4⟩ := exists_finite_scaled_data_of_size hθ hμ0 hμ ω 0
  refine ⟨B g d, fun F _ _ _ hDiff z hZero hz homogeneous_eq_span_variable_pow => ?_⟩
  have hMainBound := h g k θ r S (fun i : S => C (m₁ : k) * ρ i) (fun i => deg i)
    (fun i => (hIndexWeightEq i).C_mul _) (ω.transfer hSpan m hm) (ω.closed_transfer hSpan hm hω) hData4 F
    z hZero (fun i => by simp [hz]) fun h' => homogeneous_eq_span_variable_pow (ω.mem_locus_of_transfer hSpan hm h')
  rwa [hDiff] at hMainBound

end ArithmeticResults.GeneratedCotangent2
