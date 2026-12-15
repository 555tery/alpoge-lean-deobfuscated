/- Reading edition
Shows that selecting minimal consistent encodings preserves coverage and uniqueness, then
combines certificate bounds to establish correctness of the enumeration.
-/

import P.Periods.E.EffectivePolarizationComparisonBounds
import P.Periods.S.StandardCertificateBoundsVariant
import P.Periods.N.NodeTagEnumerationVariant
import P.Periods.P.PeriodEnumerationUniqueness
import P.Periods.P.PeriodMapsAndCertificateComparison
import P.Periods.L.LocalCriteriaForPeriodEnumeration
import P.Periods.S.SplitPresentationCodeSizeVariant

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.PeriodEncodingEnumeration

open Presentation3 Finset Module

variable {n : ℕ} {K : AlgebraicIntermediateField2} {β : Basis (Fin n) ℚ K}

theorem unique_minimal_encoding {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (CompanionAlgebra f)} {κ : Fin n →
    CompanionAlgebra f}
    {L : Finset (CertificateData2 n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : AbelianVariety5 K,
      EncodesVariety (x.2.2.toVarietyEncoding2 β) A →
      (EncodingsCorrespond2 Z κ q d x y ↔ EncodesVariety (y.2.2.toVarietyEncoding2 β) A)) (A : AbelianVariety5 K) :
    ((∃ x ∈ L, EncodesVariety (x.2.2.toVarietyEncoding2 β) A) → ∃ w ∈ minimalRelatedEncodings Z κ q d L, EncodesVariety (w.toVarietyEncoding2 β) A) ∧
      ∀ w ∈ minimalRelatedEncodings Z κ q d L, ∀ w' ∈ minimalRelatedEncodings Z κ q d L, EncodesVariety (w.toVarietyEncoding2 β) A →
        EncodesVariety (w'.toVarietyEncoding2 β) A → w = w' := by
  classical
  simp only [minimalRelatedEncodings, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | EncodesVariety (x.2.2.toVarietyEncoding2 β) A} (·.2.2.encodingCode) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact RawEncoding.encoding_code_injective ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem encodings_complete_unique (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encodingCode β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : IsogenyChartInputBound (fun _ => b + n) D)
    (hTorsion21 : MarkedPresentationExists (fun _ => b + n) Q W) (hg : g ≤ b) (hν : discriminantBound3 T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (densityDegreeBound g q d).factorial = k)
    (hH : W ν k + 2 * certificateDenominator g k ^ 2 = H) {out}
      (eq : minimalCodeUnion (candidateEncodingSets T δ g k q d H (fieldSearchBound2 T H)) = out) :
    (∀ w ∈ out, ∃ A : AbelianVariety5 K, dimension6 A = g ∧ HasGoodReductionAwayFrom b (encodingCode β δ) A ∧
      EncodesVariety (w.toVarietyEncoding2 β) A) ∧ ∀ A : AbelianVariety5 K,
      (dimension6 A = g → HasGoodReductionAwayFrom b (encodingCode β δ) A → ∃ w ∈ out, EncodesVariety (w.toVarietyEncoding2 β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, EncodesVariety (w.toVarietyEncoding2 β) A → EncodesVariety (w'.toVarietyEncoding2 β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := exists_presentation_minimal_eq (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (exists_presentation_at_bound table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    exists_certificate_candidate (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ inertia_fixes_above_modulus table)
    (fun p _ ι l => (norm_padic_eq_one_of_large_prime table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, discriminantBound3]
    omega
  have additional_joint_input_proof := (discr_natAbs_le table).trans hν.le
  have above {A : AbelianVariety5 K} (good : HasGoodReductionAwayFrom b (encodingCode β δ) A) : HasBoundedReduction (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (norm_padic_eq_one_of_large_prime table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have final_consequence (x) (hx : x ∈ certificateCandidates2 g k κ q T δ H (fieldSearchBound2 T H) ζ) :
    ∃ (c : _) (A : AbelianVariety5 K), x.RepresentsCertificate2 φ β c ∧
      c.IsValidCertificate3 K ν ∧ c.TableCompatibility3 (φ ζ) q (densityDegreeBound g q d) ∧ c.PresentsVariety2 A ∧ dimension6 A = g ∧
        HasGoodReductionAwayFrom b (encodingCode β δ) A :=
    have ⟨c, hProp13, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, hDepth9, _⟩ := valid.exists_abelianVariety
    ⟨c, A, hProp13, valid, deep, hDepth9, dim, dim.trans_le hg,
      (certificate_iff_inertia_fixes_torsion int valid nine hDepth9).1 ⟨two, three⟩⟩
  have key := unique_minimal_encoding (β := β) (Z := boundedRoots f (fieldSearchBound2 T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, hProp13, valid, deep, a, -, good⟩ := final_consequence x hx
    obtain ⟨c', B₀, hasDerivAt_coord, valid', hDeepPrime, a', -⟩ := final_consequence y hy
    have i := hProp13.2.2 A₀ a
    have i' := hasDerivAt_coord.2.2 B₀ a'
    exact (real.correspond_iff_certificate hκ hProp13 hasDerivAt_coord).trans ⟨fun l =>
      (i'.of_isomorphic (isomorphic_of_linked_certificates K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep hDeepPrime a a' l)).of_isomorphic (p.isomorphic_of_equivariant_period_equiv i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg additional_joint_input_proof (hg.trans le_self_add) (above good) valid valid' deep hDeepPrime a a'
          ((p'.of_isomorphic (i.isomorphic_of_equivariant_period_equiv p)).isomorphic_of_equivariant_period_equiv i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, hProp13, -, -, a, dim, good⟩ := final_consequence x (mem_filter.1 hx).1
    exact ⟨A, dim, good, hProp13.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      hTorsion21 K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg additional_joint_input_proof (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (certificate_iff_inertia_fixes_torsion int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem unique_enumeration_of_height_bounds : EncodingsCompleteUnique := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : GeneratedByShort (b + n) ν (heightSupportEncodingBound (b + n) ν (uniformLevelHeightBound e C (b + n))) :=
    isPolarizedBound_of_level (theta_bounds_of_weighted_tangent h) (rigidity_level_dvd_scaled_level e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    encodings_complete_unique table δ₀ int (comparisonBound_of_effective s).comparison_bound_of_power_bound (standard_certificates_of_bounds s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (nine_dvd_adjusted_factorial _ _) rfl rfl rfl
      rfl
  simp only [enumeratePeriodEncodings, enumerateEncodingsWithBound, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.isomorphic_of_equivariant_period_equiv a).dimension_eq2.trans (i.dimension_eq2.trans (b.isomorphic_of_equivariant_period_equiv p').dimension_eq2)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.of_isomorphic i)

end Reduction24.PeriodEncodingEnumeration
