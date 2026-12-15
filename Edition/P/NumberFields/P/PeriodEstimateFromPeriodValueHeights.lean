/- Reading edition
Chooses algebraically independent coordinates and clears common denominators to derive a
period estimate from the assumed period value height bound.
-/

import P.Vojta.L.LogFormPeriodRepresentations
import P.Vojta.D.DerivationDimensionBoundsIndependence
import P.NumberFields.E.ExplicitHeightReductionStatements

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open StatementData NumberField Height MvPolynomial Module Filter ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem eventually_bounded_mv_polynomial {σ : Type} (H : MvPolynomial σ ℤ) :
    ∀ᶠ g in atTop, Bounded2 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

private theorem finite_set_of_bounded_polynomials (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hMon : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' hHReal h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hMon H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hMon H' hHReal a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem exists_aeval_ratio_of_adjoin_eq_top {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have hPolyBound4 : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w :=
    fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := hPolyBound4 r hr
  obtain ⟨b, rfl⟩ := hPolyBound4 s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

private theorem exists_common_denominator_of_adjoin_eq_top {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {N : ℕ} (f : Fin N → K) :
    ∃ (b : MvPolynomial ι ℤ) (p : Fin N → MvPolynomial ι ℤ), aeval x b ≠ 0 ∧
      ∀ i, aeval x b * f i = aeval x (p i) := by
  classical
  choose a b hb hab using fun i => exists_aeval_ratio_of_adjoin_eq_top hx (f i)
  refine ⟨∏ i, b i, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
    ring

private theorem derivation_eq_zero_of_is_algebraic_adjoin3 {K ι : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {z : ι → K} (hz : ∀ i, D (z i) = 0) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : D y = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range z)
  have hL : ∀ c : L, D (c : K) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial L,
      D (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hL c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply]
      ring
  have h := key (minpoly L y)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L y))

private theorem exists_int_poly_relation_of_is_algebraic {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra hNonzero
  have hDataZ : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => hNonzero ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (hDataZ.extendScalars ℚ)).2 hy

private theorem is_algebraic_of_field_adjoin_eq_top2 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hx ▸ IntermediateField.mem_top (x := y))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => hs0 ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hs0]

private theorem exists_coordinate_transcendence_basis2 (P : Pair) :
    ∃ T : Fin P.n → Fin (P.M + 1), AlgebraicIndependent ℚ (P.x ∘ T) ∧
      ∀ y : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) y := by
  classical
  have := is_algebraic_of_field_adjoin_eq_top2 P.auxProof
  obtain ⟨t, htSpec, hT⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range P.x)
  have : Finite t := ((Set.finite_range P.x).subset htSpec).to_subtype
  have := Fintype.ofFinite t
  have hcard : Nat.card t = P.n := by
    refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · let emb : Fin (P.n + 1) → t := fun i => (Finite.equivFin t).symm (Fin.castLE h i)
      have hEmbedding : Function.Injective emb := fun i j hij =>
        Fin.castLE_injective h ((Finite.equivFin t).symm.injective hij)
      exact Northcott3.not_alg_indep_of_derivation_basis P.shiftDerivation _ (hT.1.comp emb hEmbedding)
    · let ev : Derivation ℚ P.K P.K →ₗ[P.K] t → P.K :=
        { toFun := fun D u => D u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro D hD
        ext y
        exact derivation_eq_zero_of_is_algebraic_adjoin3 D (fun u => congrFun hD u)
          (hT.isAlgebraic_field.isAlgebraic y)
      have := Module.Finite.of_basis P.shiftDerivation
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_eq_card_basis P.shiftDerivation, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card] at this
  choose idx hidx using fun u : t => htSpec u.2
  let e := (Finite.equivFinOfCardEq hcard).symm
  have hxScale : P.x ∘ (idx ∘ e) = Subtype.val ∘ e := funext fun i => hidx (e i)
  refine ⟨idx ∘ e, ?_, fun y => ?_⟩
  · rw [hxScale]
    exact hT.1.comp e e.injective
  · rw [hxScale, e.surjective.range_comp]
    exact hT.isAlgebraic.isAlgebraic y

theorem period_estimate_of_period_value_height : PeriodEstimateOfPeriodValueHeight := by
  intro G hV P m k N f hf ε hε
  classical
  obtain ⟨T, hind, halg⟩ := exists_coordinate_transcendence_basis2 P
  let 𝒞 := (importedCharts.exists_period_representation P m k N f hf).some
  obtain ⟨b, p, hb, hp⟩ := exists_common_denominator_of_adjoin_eq_top P.auxProof f
  have hquot : ∀ w : P.K, ∀ᶠ g in atTop, QuotOfSize2 g P.x w := fun w => by
    obtain ⟨a, a', ha', ha⟩ := exists_aeval_ratio_of_adjoin_eq_top P.auxProof w
    exact ((eventually_bounded_mv_polynomial a).and (eventually_bounded_mv_polynomial a')).mono
      fun g h => ⟨a, a', h.1, h.2, ha', ha⟩
  have hrel : ∀ l, ∀ᶠ g in atTop, AlgOfSize2 g (P.x ∘ T) (P.x l) := fun l => by
    obtain ⟨H, hHNonneg, hH⟩ := exists_int_poly_relation_of_is_algebraic (halg (P.x l))
    exact (eventually_bounded_mv_polynomial H).mono fun g h => ⟨H, hHNonneg, h, hH⟩
  have hε' : ∀ᶠ g : ℕ in atTop, 1 / (g + 1 : ℝ) ≤ ε :=
    (eventually_ge_atTop ⌈ε⁻¹⌉₊).mono fun g hg => by
      rw [one_div]
      refine inv_le_of_inv_le₀ hε ?_
      have : (⌈ε⁻¹⌉₊ : ℝ) ≤ g := by exact_mod_cast hg
      linarith [Nat.le_ceil ε⁻¹]
  obtain ⟨g, ⟨⟨hM, hrel, hgPower⟩, hC, hsr, hc, hu⟩, hpg, hGEps⟩ : ∃ g, ((P.M + P.r ≤ g ∧
      (∀ l, AlgOfSize2 g (P.x ∘ T) (P.x l)) ∧ ∀ j, Bounded2 g (P.g j)) ∧
      (m + k + N + 𝒞.hPair6 + 𝒞.pairing_radical_bound + 𝒞.den ≤ g ∧
        (∀ t, Bounded2 g (𝒞.s t) ∧ Bounded2 g (𝒞.r t)) ∧ (∀ t i a, Bounded2 g (𝒞.c t i a)) ∧
        ∀ t a l i, QuotOfSize2 g P.x (𝒞.u t a l i))) ∧
      (∀ i, Bounded2 g (p i)) ∧ 1 / (g + 1 : ℝ) ≤ ε :=
    ((((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => eventually_bounded_mv_polynomial (P.g j)))).and ((eventually_ge_atTop _).and
      ((eventually_all.2 fun t => (eventually_bounded_mv_polynomial _).and (eventually_bounded_mv_polynomial _)).and
      ((eventually_all.2 fun t => eventually_all.2 fun i => eventually_all.2 fun a =>
        eventually_bounded_mv_polynomial _).and
      (eventually_all.2 fun t => eventually_all.2 fun a => eventually_all.2 fun l =>
        eventually_all.2 fun i => hquot _))))).and
      ((eventually_all.2 fun i => eventually_bounded_mv_polynomial (p i)).and hε')).exists
  have hS := finite_set_of_bounded_polynomials (Fin P.n) (G g)
  let gen : Set P.K := Set.range P.x ∪ Set.range f ∪
    insert (aeval P.x b)⁻¹ ((fun H => (aeval P.x (rename T H))⁻¹) '' {H | Bounded2 (G g) H})
  have hgen : gen.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union ((hS.image _).insert _)
  let U : P.SpecializationModel f := ⟨Algebra.adjoin ℚ gen, ⟨hgen.toFinset, by rw [hgen.coe_toFinset]⟩,
    fun i => Algebra.subset_adjoin (by simp [gen]), fun i => Algebra.subset_adjoin (by simp [gen])⟩
  refine ⟨U, G g, fun d F _ _ hd φ => ?_⟩
  subst hd
  let z : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.mapped_mem_singleton_field i⟩
  let y : Fin (P.M + 1) → F := fun i => φ (z i)
  have hVal2 : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, ((aeval z Q : U.A) : P.K) = aeval P.x Q :=
    fun Q => comp_aeval_apply (f := z) (U.A.val.restrictScalars ℤ) Q
  have hφ : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, φ (aeval z Q) = aeval y Q :=
    fun Q => comp_aeval_apply (f := z) (φ.restrictScalars ℤ) Q
  have hunit : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, (aeval P.x Q)⁻¹ ∈ U.A →
      aeval P.x Q ≠ 0 → aeval y Q ≠ 0 := fun Q hmem hNonzero h => by
    have h1 : (⟨_, hmem⟩ : U.A) * aeval z Q = 1 :=
      Subtype.ext (by simp [hVal2, inv_mul_cancel₀ hNonzero])
    have h2 := congrArg φ h1
    rw [map_mul, hφ, h, mul_zero, map_one] at h2
    exact zero_ne_one h2
  have hspec : Specialises2 P.x y := fun Q hQ => by
    rw [← hφ, show aeval z Q = 0 from Subtype.ext (by rw [hVal2, hQ]; rfl), map_zero]
  rcases hV g P T m k N f 𝒞 p (aeval P.x b) ⟨hM, hind, hrel, hgPower⟩ ⟨hC, hsr, hc, hu⟩ hpg hp F y
    hspec with ⟨H, hHNonneg, hEvalBound7, hH⟩ | hineq
  · refine absurd (by rwa [aeval_rename]) (hunit (rename T H) (Algebra.subset_adjoin ?_) ?_)
    · exact Or.inr (Or.inr ⟨H, hEvalBound7, rfl⟩)
    · rw [aeval_rename]
      have hDataZ := hind.restrictScalars (algebraMap ℤ ℚ).injective_int
      exact fun h => hHNonneg (hDataZ.eq_zero_of_aeval_eq_zero H h)
  · have hb' : aeval y b ≠ 0 := hunit b (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) hb
    have hFun : (fun i => aeval y (p i)) = aeval y b • fun i => φ ⟨f i, U.adjoinMem i⟩ :=
      funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hφ, ← hφ, ← map_mul]
        congr 1
        exact Subtype.ext (by rw [hVal2, MulMemClass.coe_mul, hVal2, hp])
    rw [hFun, logHeight_smul_eq_logHeight _ hb'] at hineq
    have h0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    refine hineq.trans ?_
    simp only [parameterBound4, logRootDiscriminant]
    gcongr

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
