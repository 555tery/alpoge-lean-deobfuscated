/- Reading edition
Uses algebraic dependence in dimension at most one and clears denominators to obtain
bounded integral equations satisfied by every original integral solution.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs

public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting

open MvPolynomial

private lemma krullDim_le_of_injective_integral {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RelSeries.head l).asIdeal
    (⊥ : Ideal S) (by
      change Ideal.comap (algebraMap R S) ⊥ ≤ _
      rw [Ideal.comap_bot_of_injective _ hinj]
      exact bot_le)
  have : Q.LiesOver (RelSeries.head l).asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

private lemma not_independent_pair_of_dim_le_one {k B : Type} [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (hB : ringKrullDim B ≤ 1) (x : Fin 2 → B) : ¬ AlgebraicIndependent k x := by
  intro hx
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k B
  let _ : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have hdim : ((s : ℕ) : WithBot ℕ∞) ≤ 1 := by
    have h1 := krullDim_le_of_injective_integral (R := MvPolynomial (Fin s) k) (S := B) hg
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, Nat.card_fin,
      zero_add] at h1
    exact h1.trans hB
  have hStepError : Algebra.trdeg k B = s := by
    rw [← trdeg_add_eq k (MvPolynomial (Fin s) k), trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A :=
        B), add_zero, MvPolynomial.trdeg_of_isDomain]
    simp
  have h2 := hx.cardinalMk_le_trdeg
  rw [hStepError, Cardinal.mk_fin] at h2
  have hSqrtLe4 : 2 ≤ s := by exact_mod_cast h2
  have hs1 : s ≤ 1 := by exact_mod_cast hdim
  omega

private lemma exists_integral_multiple3 {σ : Type} (f : MvPolynomial σ ℚ) :
    ∃ (g : MvPolynomial σ ℤ) (d : ℤ), d ≠ 0 ∧ map (algebraMap ℤ ℚ) g = d • f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) f.coeffs
  have hmem : (b : ℤ) • f ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨e, he, rfl⟩ := mem_coeffs_iff.mp hc
    have hf : f.coeff e ≠ 0 := by
      intro h
      apply mem_support_iff.mp he
      rw [coeff_smul, h, smul_zero]
    rw [coeff_smul]
    obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs e hf)
    exact ⟨y, hy⟩
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, b, nonZeroDivisors.coe_ne_zero b, hg⟩

private lemma aeval_int_eq_smul_aeval_rat {σ Ω : Type} [CommRing Ω] [Algebra ℚ Ω] {f : MvPolynomial σ ℚ}
    {g : MvPolynomial σ ℤ} {d : ℤ} (hg : map (algebraMap ℤ ℚ) g = d • f) (u : σ → Ω) :
    aeval u g = d • aeval u f := by
  rw [← aeval_map_algebraMap ℚ u g, hg, map_zsmul]

private lemma aeval_eq_zero_of_mem_span {σ Ω : Type} [CommRing Ω] [Algebra ℚ Ω] {s : Set (MvPolynomial σ ℚ)}
    (u : σ → Ω) (h : ∀ F ∈ s, aeval u F = 0) {F : MvPolynomial σ ℚ} (hF : F ∈ Submodule.span ℚ s) :
    aeval u F = 0 :=
  (Submodule.span_le (p := LinearMap.ker (aeval u : MvPolynomial σ ℚ →ₐ[ℚ] Ω).toLinearMap)).mpr
    (fun G hG => LinearMap.mem_ker.mpr (h G hG)) hF

private lemma adjoin_pair_dependent_of_dim_le_one {m : ℕ} {I : Set (MvPolynomial (Fin m) ℚ)}
    (hdim : ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1) {Ω : Type} [Field Ω] [CharZero Ω]
    (u : Fin m → Ω) (hZeroTerm : ∀ F ∈ I, aeval u F = 0) {a b : Ω} (ha : a ∈ Algebra.adjoin ℚ (Set.range u))
    (hb : b ∈ Algebra.adjoin ℚ (Set.range u)) : ¬ AlgebraicIndependent ℚ ![a, b] := by
  intro hab
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  set φ := (aeval u : MvPolynomial (Fin m) ℚ →ₐ[ℚ] Ω)
  have hKer : ∀ F ∈ Ideal.span I, φ.rangeRestrict.toRingHom F = 0 := by
    refine fun F hF => (Ideal.span_le (I := RingHom.ker φ.rangeRestrict.toRingHom)).mpr ?_ hF
    intro G hG
    exact (RingHom.mem_ker).mpr (Subtype.ext (hZeroTerm G hG))
  have hB : ringKrullDim φ.range ≤ 1 :=
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ hKer
      φ.rangeRestrict_surjective)).trans hdim
  have : Algebra.FiniteType ℚ φ.range := Algebra.FiniteType.of_surjective _ φ.rangeRestrict_surjective
  refine not_independent_pair_of_dim_le_one hB ![⟨a, ha⟩, ⟨b, hb⟩] (AlgebraicIndependent.of_comp φ.range.val ?_)
  convert hab using 1
  ext i
  fin_cases i <;> rfl

theorem integral_system_of_dim_le_one : BoundedIntegralReduction := by
  intro n m I hdeg hdim
  classical
  have hle : Submodule.span ℚ I ≤ restrictTotalDegree (Fin m) ℚ n :=
    Submodule.span_le.mpr fun F hF => (mem_restrictTotalDegree _ _ _).mpr (hdeg F hF)
  obtain ⟨S, hS⟩ := Submodule.FG.of_le_of_isNoetherian hle
  choose g d hd hg using fun f : MvPolynomial (Fin m) ℚ => exists_integral_multiple3 f
  have hSI : ∀ F ∈ S, F ∈ Submodule.span ℚ I := fun F hF => hS ▸ Submodule.subset_span hF
  set total : ℝ := ∑ F ∈ S, ∑ a ∈ (g F).support, |((g F).coeff a : ℝ)|
  have hDegree : 0 ≤ total := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨↑(S.image g), Real.log (1 + total), Real.log_nonneg (by linarith), ?_, ?_, ?_⟩
  · intro f hf
    rw [Finset.coe_image] at hf
    obtain ⟨F, hF, rfl⟩ := hf
    refine ⟨?_, ?_⟩
    · have hMapEq12 : (g F).totalDegree = (map (algebraMap ℤ ℚ) (g F)).totalDegree := by
        unfold totalDegree
        rw [support_map_of_injective _ (RingHom.injective_int _)]
      rw [hMapEq12, hg F]
      exact (totalDegree_smul_le _ _).trans ((mem_restrictTotalDegree _ _ _).mp (hle (hSI F hF)))
    · rw [Real.exp_log (by linarith)]
      have := Finset.single_le_sum (f := fun F => ∑ a ∈ (g F).support, |((g F).coeff a : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hF
      linarith
  · intro Ω _ _ _ u hu a ha b hb
    refine adjoin_pair_dependent_of_dim_le_one hdim u (fun F hF => ?_) ha hb
    refine aeval_eq_zero_of_mem_span u (fun G hG => ?_) (hS ▸ Submodule.subset_span hF)
    have h0 := hu (g G) (by simpa using ⟨G, Finset.mem_coe.mp hG, rfl⟩)
    rw [aeval_int_eq_smul_aeval_rat (hg G)] at h0
    exact (smul_eq_zero.mp h0).resolve_left (hd G)
  · intro x hx f hf
    rw [Finset.coe_image] at hf
    obtain ⟨F, hF, rfl⟩ := hf
    have h0 : aeval (fun i => (x i : ℚ)) F = 0 := aeval_eq_zero_of_mem_span _ hx (hSI F hF)
    have h1 : ((aeval x (g F) : ℤ) : ℚ) = 0 := by
      have e := (aeval_algebraMap_apply ℚ x (g F)).symm
      simp only [algebraMap_int_eq, eq_intCast, Int.coe_castRingHom, Function.comp_def] at e
      rw [e, aeval_int_eq_smul_aeval_rat (hg F), h0, smul_zero]
    exact_mod_cast h1

end ArithmeticResults.IntegralPointCounting
