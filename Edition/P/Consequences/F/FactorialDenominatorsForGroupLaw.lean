/- Reading edition
Shows a large factorial is expressible as a nonvanishing law value times an integral
polynomial in cone generators, checks coefficient integrality, finds primitive
coordinates, and assembles a bounded statement.
-/

module
public import P.Consequences.G.GroupLawPolynomialAndGeneratorBounds
public import P.Consequences.I.IndependentScaledGenericPointPairs
public import P.Consequences.I.IntegralPointsAndReductionKernel
public import P.Consequences.I.IntegralDifferencesFromChartEquations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace GroupLawGeneratorBounds
variable {G : ℕ → ℕ}

abbrev transcendenceDatum {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K)
    (h : AlgebraicIndependent ℚ y) : IndependentParameterField := ⟨K, τ, y, h⟩

theorem exists_factorial_denominator_expr (hT : QuantitativeInputs G) (hG : Good G) {S : ProductCompatibility}
    {g : ℕ} {θ : S.k} (hA : S.BoundedDataWithUniversalPoint g θ)
    {p q : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E} {b b' : Fin (S.r + 1)} (hp : p.Has2 x) (hq : q.Has2 y)
    (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ lawPolynomials S) (ha : aeval (Sum.elim x y) d₀ ≠ 0) :
    ∃ P : MvPolynomial (ChartRatioIndex S (lawPolynomials S)) ℤ, (((2 ^ G (G (G^[8] g))).factorial : ℕ) : S.E) =
      aeval (Sum.elim x y) d₀ * aeval (chartRatioValues S θ (lawPolynomials S) x y b b' (aeval (Sum.elim x y) d₀)) P := by
  classical
  obtain ⟨hS, hΛ, K₀, _, _, _, _, Z, pt0, ζ, T₀, hDataZ, hloc⟩ := hA
  obtain ⟨_, hD, hL⟩ := hS
  obtain ⟨hθ, ⟨μ, hμ0, hSpan5, hAtPoint3⟩, -, hr, -, -, -, -⟩ := hD
  obtain ⟨K₂, _, _, _, _, i, i', s, s', hind, hgen⟩ := exists_independent_scaled_pair S hloc hDataZ.2.1 hDataZ.2.2.1
  have hZetaBaseNeZero := (DifferenceEquationsReduction.specialises_of_witt_subst_family_eq_univ S hloc S.E
      p).ne_zero_of_ne_zero hDataZ.2.1 hp hxb
  have hybNeZero := (DifferenceEquationsReduction.specialises_of_witt_subst_family_eq_univ S hloc S.E
      q).ne_zero_of_ne_zero hDataZ.2.1 hq hyb
  obtain ⟨hRhoX, hRhoAux2, hspec⟩ := hgen b b' hZetaBaseNeZero hybNeZero
  have homogeneous_eq_span_variable_pow := hspec p q x y hp hq hxb hyb
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  set X₀ : Fin (S.r + 1) → K₂ := fun l => s * (i (ζ l) / i (ζ b))
  set Y₀ : Fin (S.r + 1) → K₂ := fun l => s' * (i' (ζ l) / i' (ζ b'))
  have ha₀ : aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := fun h0 => ha (by
    have := homogeneous_eq_span_variable_pow (MvPolynomial.map (algebraMap S.k S.E) d₀) (by rw [aeval_map_algebraMap]; exact h0)
    rwa [aeval_map_algebraMap] at this)
  have hXZeroNe2 : X₀ b ≠ 0 := by
    simp only [X₀, div_self ((map_ne_zero i).2 hZetaBaseNeZero), mul_one]
    exact hind.ne_zero (Sum.inl (Sum.inr ()))
  have hYZeroNe : Y₀ b' ≠ 0 := by
    simp only [Y₀, div_self ((map_ne_zero i').2 hybNeZero), mul_one]
    exact hind.ne_zero (Sum.inr (Sum.inr ()))
  have hmem := inv_ratio_mem_adjoin_of_cover S hθ (law_mem_law_polynomials S) hRhoX hRhoAux2 (hΛ b) (hΛ b') hXZeroNe2 hYZeroNe ha₀
  set conicParam : (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit) → K₂ :=
    Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ => s) (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ => s')
  let BoundedEntries2 := transcendenceDatum conicParam (hind.restrictScalars (algebraMap ℚ S.E).injective)
  have hA := hT.1.arithmetic
  have h4 : ∀ c, 4 ≤ G c := fun c => by have := three_mul_add_four_le_growth hG c; omega
  have hgLe : g ≤ G g := (ValuativeChartBound.lt_growth hG g).le
  have hθs : AlgOfSize2 g BoundedEntries2.y (algebraMap S.k K₂ θ) := alg_of_size_of_bounded_int_root _ hμ0 hSpan5 hAtPoint3
  have hCoord : ∀ (f : K₀ →ₐ[S.E] K₂) (j : T₀ → (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit)), Function.Injective j →
      (∀ t, conicParam (j t) = f (ζ t)) → ∀ (c : K₂), AlgOfSize2 2 BoundedEntries2.y c →
      ∀ o, ∀ l, AlgOfSize2 (G^[4] g) BoundedEntries2.y (c * (f (ζ l) / f (ζ o))) := by
    intro f j hj hyAux5 c hc o l
    have hz : ∀ m, AlgOfSize2 g BoundedEntries2.y (f (ζ m)) := fun m =>
      alg_of_size_map_reindex (f : K₀ →+* K₂) (w := fun t : T₀ => ζ t) j hj hyAux5 (hDataZ.2.2.2 m)
    have hinv := Size2.ArithmeticSizeBounds.inv2 hA (hz o)
    have h1 := (hA BoundedEntries2 (G g) _ _ ((hz l).mono hgLe) hinv).2.1
    have h2 := (hA BoundedEntries2 (G (G g)) _ _ (hc.mono ((h4 _).trans' (by omega))) h1).2.1
    rw [div_eq_mul_inv]
    refine h2.mono ?_
    exact iterate_growth_mono_in_count hG g (i := 3) (j := 4) (by omega)
  have hXs : ∀ l, AlgOfSize2 (G^[4] g) BoundedEntries2.y (X₀ l) :=
    hCoord i (fun t => Sum.inl (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s
      (alg_of_size_two_coordinate conicParam (Sum.inl (Sum.inr ()))) b
  have hYAux6 : ∀ l, AlgOfSize2 (G^[4] g) BoundedEntries2.y (Y₀ l) :=
    hCoord i' (fun t => Sum.inr (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s'
      (alg_of_size_two_coordinate conicParam (Sum.inr (Sum.inr ()))) b'
  have hT₀ : T₀.card ≤ S.r + 1 := (Finset.card_le_univ T₀).trans (by simp)
  have hτ : Fintype.card BoundedEntries2.τ ≤ G g := by
    have := three_mul_add_four_le_growth hG g
    simp only [BoundedEntries2, transcendenceDatum, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  obtain ⟨product_le_saturatedFamily, hInvSAux⟩ := cone_generators_and_inverse_bounds hT.1 hG S hL hr
      BoundedEntries2 hτ hθs hXs hYAux6 b b' hd₀
  have hEighthPowBound : G g ≤ G (G^[8] g) := hG.1 ((ValuativeChartBound.add_le_iterate hG g 8).trans' (by omega))
  obtain ⟨P, hP⟩ := exists_chart_denominator_identity hT.1 product_le_saturatedFamily (fun l =>
      (alg_of_size_two_coordinate conicParam l).mono ((h4 _).trans' (by omega)))
    (hτ.trans hEighthPowBound) hInvSAux ha₀ hmem
  exact ⟨P, specialize_chart_denominator_identity S θ (lawPolynomials S) b b' d₀ homogeneous_eq_span_variable_pow
      (mul_ne_zero (mul_ne_zero hxb hyb) ha) _ P hP⟩

theorem coeff_eval_mem_valuationSubring {σ k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) {θ : k}
    (hθ : algebraMap k E θ ∈ O) (q : MvPolynomial (Option σ) ℤ) (α : σ →₀ ℕ) :
    algebraMap k E ((aeval (fun o : Option σ => o.elim (C θ) X) q).coeff α) ∈ O := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp [intCast_mem]
    · rw [map_zero]; exact O.zero_mem
  | add p q hp hq => simpa [map_add] using add_mem (hp α) (hq α)
  | mul_X p o hp =>
    rcases o with _ | s
    · rw [map_mul, aeval_X, Option.elim_none, mul_comm, coeff_C_mul, map_mul]
      exact mul_mem hθ (hp α)
    · rw [map_mul, aeval_X, Option.elim_some, coeff_mul_X']
      split_ifs
      · exact hp _
      · rw [map_zero]; exact O.zero_mem

theorem exists_normalized_integral_rep {S : ProductCompatibility} (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (p : S.G.RationalPoint2 S.E) :
    ∃ x, p.Has2 x ∧ S.isNormalizedIntegral O x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have hNonzero : p.1.rep m ≠ 0 := by
    intro h0
    apply (importedLogForms.RationalPoint2.has_rep p).ne_zero_of_ne_zero
    funext l
    have := hm l (Finset.mem_univ l)
    rw [h0, map_zero] at this
    exact (map_eq_zero O.valuation).1 (le_antisymm this zero_le)
  refine ⟨(p.1.rep m)⁻¹ • p.1.rep, (importedLogForms.RationalPoint2.has_rep p).smul (inv_ne_zero hNonzero), fun l => ?_, m, hΛ m, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, mul_comm]
    have h1 : O.valuation (p.1.rep m) ≠ 0 := (map_ne_zero _).2 hNonzero
    calc O.valuation (p.1.rep l) * (O.valuation (p.1.rep m))⁻¹
        ≤ O.valuation (p.1.rep m) * (O.valuation (p.1.rep m))⁻¹ := mul_le_mul_left (hm l (Finset.mem_univ l)) _
      _ = 1 := mul_inv_cancel₀ h1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hNonzero, map_one]

end GroupLawGeneratorBounds

open GroupLawGeneratorBounds in
theorem cone_generator_bound_holds : GroupLawGeneratorBounds := by
  intro G G' hIndexJ hT S g θ hA
  classical
  have hG := hIndexJ.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hNonneg := hA
  obtain ⟨⟨_, hD, hL⟩, hΛ, -⟩ := hNonneg
  obtain ⟨-, ⟨μ, hμ0, hSpan5, hAtPoint3⟩, -⟩ := hD
  set R := (2 ^ G (G (G^[8] g))).factorial
  have hRBound : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hRBound3 : R ≤ G^[12] g := by
    calc R ≤ G (2 ^ G (G (G^[8] g))) := ValuativeChartBound.factorial_le_growth hG _
      _ ≤ G (G (G (G (G^[8] g)))) := hG.1 (ValuativeChartBound.two_pow_le_growth hG _)
      _ = G^[12] g := by simp only [growth_apply_iterate (G := G)]
  have h12 : G^[12] g + 2 ≤ G' g := by
    have key : G^[2] (G^[12] g) ≤ G' g := by
      rw [← Function.iterate_add_apply]
      exact ValuativeChartBound.iterate_le_lift_of_le_99_3 hIndexJ g (by norm_num)
    change G (G (G^[12] g)) ≤ G' g at key
    have a1 := ValuativeChartBound.lt_growth hG (G^[12] g)
    have a2 := ValuativeChartBound.lt_growth hG (G (G^[12] g))
    omega
  have hGPrimeLeAux : g ≤ G' g := (ValuativeChartBound.add_le_iterate hG g 12).trans' (by omega) |>.trans (by omega)
  refine ⟨{algebraMap S.k S.E θ, (R : S.E)⁻¹}, ⟨(Finset.card_le_two).trans (by omega), fun t ht => ?_⟩,
    fun O hO => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨μ, hμ0, hSpan5.mono hGPrimeLeAux, (map_aeval_int4 (algebraMap S.k S.E) (fun _ => θ) μ).symm.trans
        (by rw [hAtPoint3, map_zero])⟩
    · rw [Finset.mem_singleton.1 ht]
      refine ⟨C (R : ℤ) * X () - 1, fun h0 => ?_, ?_, ?_⟩
      · have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℤ)) h0
        simp at this
      · have h1 : Bounded2 (G^[12] g) (C (R : ℤ) : MvPolynomial Unit ℤ) := bounded_C _ (by
          have := Nat.lt_two_pow_self (n := G^[12] g)
          simp only [Int.natAbs_natCast]
          omega)
        exact (((h1.mul (bounded_X ())).sub2 (bounded_one _))).mono (by omega)
      · simp [hRBound]
  have hThetaMem14 : algebraMap S.k S.E θ ∈ O := hO _ (Finset.mem_insert_self _ _)
  have hIndepAux : (R : S.E)⁻¹ ∈ O := hO _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hR2 : O.valuation (R : S.E) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 hIndepAux
    have h2 : O.valuation (R : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O R)
    have h3 := congrArg O.valuation (mul_inv_cancel₀ hRBound)
    rw [map_mul, map_one] at h3
    refine le_antisymm h2 ?_
    by_contra h4
    exact absurd h3 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4)))
  have hcoeff : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := by
    intro j l t ht
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ht
    obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact coeff_eval_mem_valuationSubring O hThetaMem14 q α
  have hMainBound : ∀ (p q : S.G.RationalPoint2 S.E) x y, p.Has2 x → q.Has2 y → S.isNormalizedIntegral O x → S.isNormalizedIntegral O y →
      ∃ j, S.isNormalizedIntegral O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
    intro p q x y hp hq hx hy
    obtain ⟨hXIntegral, b, -, hxb⟩ := hx
    obtain ⟨hY5, b', -, hyb⟩ := hy
    have hSumMem8 : ∀ s, Sum.elim x y s ∈ O := by rintro (s | s) <;> simp [hXIntegral, hY5]
    have hNonneg6 : x b ≠ 0 := fun h => by simp [h] at hxb
    have hEvalBNe2 : y b' ≠ 0 := fun h => by simp [h] at hyb
    obtain ⟨j₁, l₁, h₁⟩ := S.G.complete _ p q x y hp hq
    obtain ⟨⟨j, l⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin S.G.n × Fin (S.r + 1) => O.valuation (aeval (Sum.elim x y) (S.G.law p.1 p.2)))
      ⟨(j₁, l₁), Finset.mem_univ _⟩
    set a := aeval (Sum.elim x y) (S.G.law j l)
    have ha : a ≠ 0 := by
      intro h0
      have hAtZero : O.valuation a = 0 := by rw [h0, map_zero]
      have := hmax (j₁, l₁) (Finset.mem_univ _)
      rw [hAtZero] at this
      exact h₁ ((map_eq_zero O.valuation).1 (le_antisymm this zero_le))
    have haMemO : ∀ j' l', aeval (Sum.elim x y) (S.G.law j' l') ∈ O := fun j' l' =>
      IntegralDifferenceTransfer.aeval_mem_valuation_subring5 O _ (hcoeff j' l') hSumMem8
    obtain ⟨P, hP⟩ := exists_factorial_denominator_expr hT hG hA hp hq hNonneg6 hEvalBNe2 (law_mem_law_polynomials S j l) ha
    have hInvMemO : ∀ t : S.E, O.valuation t = 1 → t⁻¹ ∈ O := fun t ht =>
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ht, inv_one])
    have hav : O.valuation a ≠ 0 := (map_ne_zero _).2 ha
    have hIntegralBound4 : ∀ i, chartRatioValues S θ (lawPolynomials S) x y b b' a i ∈ O := by
      rintro (_ | _ | s | (_ | _) | d)
      · exact haMemO j l
      · exact hThetaMem14
      · exact hSumMem8 s
      · exact hInvMemO _ hyb
      · exact hInvMemO _ hxb
      · obtain ⟨⟨j', l'⟩, -, hd⟩ := Finset.mem_image.1 d.2
        change aeval (Sum.elim x y) d.1 / a ∈ O
        rw [← hd, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hav)]
        exact hmax (j', l') (Finset.mem_univ _)
    have hProdMem2 : ∀ Q : MvPolynomial (ChartRatioIndex S (lawPolynomials S)) ℤ, aeval (chartRatioValues S θ
        (lawPolynomials S) x y b b' a) Q ∈ O := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hIntegralBound4 i)
    have h1 : O.valuation (aeval (chartRatioValues S θ (lawPolynomials S) x y b b' a) P) ≤ 1 := (O.valuation_le_one_iff _).2 (hProdMem2 P)
    have h2 := congrArg O.valuation hP
    rw [map_mul, hR2] at h2
    have h3 : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 (haMemO j l)
    have hWitness : O.valuation a = 1 := by
      refine le_antisymm h3 ?_
      by_contra h4
      exact absurd h2 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4))).symm
    exact ⟨j, fun l' => haMemO j l', l, hΛ l, hWitness⟩
  refine ⟨fun j l α => ?_, ?_, hMainBound⟩
  · obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact coeff_eval_mem_valuationSubring O hThetaMem14 q α
  · obtain ⟨x, hx, hxp⟩ := exists_normalized_integral_rep hΛ O 0
    obtain ⟨j, hj⟩ := hMainBound 0 0 x x hx hx hxp hxp
    have h0 := integralReductionSubgroups.has_difference_of_integral_law hx hx hj
    rw [sub_self] at h0
    exact ⟨_, h0, hj⟩

end ArithmeticResults.LogCotangent2
