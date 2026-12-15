/- Reading edition
Homogenizes chart polynomials to construct an integral homogeneous form satisfying the
vanishing condition whose normalized evaluations are units at a point outside the support.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField MvPolynomial

section AuxSection5

variable {σ R A : Type*} [CommRing R] [CommRing A]

private noncomputable def homogenizeAt2 (p : MvPolynomial σ R) (i : σ) (n : ℕ) :
    MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial α (p.coeff α) * X i ^ (n - α.degree)

private theorem homogenizeAt_isHomogeneous (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) : (homogenizeAt2 p i n).IsHomogeneous n := by
  classical
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have h := (isHomogeneous_monomial (d := α) (p.coeff α) rfl).mul
    (isHomogeneous_X_pow i (n - α.degree))
  rwa [Nat.add_sub_cancel' hα'] at h

private theorem monomial_eval_mul_scalar (α : σ →₀ ℕ) (s : A) (z : σ → A) :
    (α.prod fun j e => (s * z j) ^ e) = s ^ α.degree * α.prod fun j e => z j ^ e := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem eval_homogenizeAt_scaled (φ : R →+* A) (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) (s : A) (z : σ → A) (hz : z i = 1) :
    eval₂ φ (fun j => s * z j) (homogenizeAt2 p i n) = s ^ n * eval₂ φ z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [homogenizeAt2, ← coe_eval₂Hom, map_sum, map_mul, map_pow, eval₂Hom_X',
    eval₂Hom_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have hs : s ^ n = s ^ α.degree * s ^ (n - α.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' hα']
  rw [monomial_eval_mul_scalar, hz, mul_one, hs]
  ring

end AuxSection5

namespace SmoothProjModel

variable {k : Type} [Field k] (V : SmoothProjModel k)

private theorem regularAt_aeval_coord_ratios (b : Fin (V.M + 1)) (p : MvPolynomial (Fin (V.M + 1)) k)
    {z : V.X} (hz : z ∈ (V.chart2 b).1) :
    IsRegularAt2 z (aeval (fun i => V.coord i / V.coord b) p) :=
  (V.regularIff b _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩) z hz

end SmoothProjModel

private theorem isUnit_of_regularAt_inv {Y : Scheme} [IsIntegral Y] {x : Y}
    {c : Y.presheaf.stalk x} {y : Y.functionField} (hc : algebraMap _ _ c = y) (hy : y ≠ 0)
    (hinv : IsRegularAt2 x y⁻¹) : IsUnit c := by
  obtain ⟨d, hd⟩ := hinv
  have h : c * d = 1 := IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField (by
    rw [map_mul, map_one, hc, hd, mul_inv_cancel₀ hy])
  exact isUnit_iff_exists_inv.2 ⟨d, h⟩

theorem nonvanishing_form_off_support : NonvanishingFormOffSupport := by
  intro k _ _ V D x hx
  classical
  obtain ⟨b₀, hx₀⟩ := V.covers2 x
  have hXBound4 : x ∉ V.X.zeroLocus (U := (V.chart2 b₀).1) (D.ideal (V.chart2 b₀)) := by
    rwa [← D.mem_support_iff_of_mem hx₀]
  obtain ⟨f, hDeg4, hfx⟩ : ∃ f ∈ D.ideal (V.chart2 b₀), x ∈ V.X.basicOpen f := by
    by_contra h
    push Not at h
    exact hXBound4 ((Scheme.mem_zeroLocus_iff _ _ _).2 h)
  have : Nonempty (V.chart2 b₀).1 := ⟨⟨x, hx₀⟩⟩
  set factorialBoundedForms : V.K := V.X.germToFunctionField (V.chart2 b₀).1 f with hfK
  have hGerm3 : ∀ z (hz : z ∈ (V.chart2 b₀).1),
      algebraMap _ V.K (V.X.presheaf.germ (V.chart2 b₀).1 z hz f) = factorialBoundedForms := fun z hz =>
    Scheme.algebraMap_germ_eq_germToFunctionField _ hz f
  have hmem : factorialBoundedForms ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b₀) :=
    (V.regularIff b₀ factorialBoundedForms).1 fun z hz => ⟨_, hGerm3 z hz⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  replace hP : aeval (fun i => V.coord i / V.coord b₀) P = factorialBoundedForms := hP
  obtain ⟨⟨β, hβ⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) P.coeffs
  obtain ⟨Q, hQ⟩ :
      C (algebraMap (𝓞 k) k β) * P ∈
        Set.range (MvPolynomial.map (algebraMap (𝓞 k) k)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨α, hα, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    rw [coeff_C_mul]
    have hNonzero : P.coeff α ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, coeff_C_mul, h0, mul_zero] at hα
      exact hα rfl
    obtain ⟨r, hr⟩ := hint _ (MvPolynomial.coeff_mem_coeffs _ hNonzero)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have hBeta : algebraMap (𝓞 k) k β ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)]
    exact nonZeroDivisors.ne_zero hβ
  set betaImage : V.K := algebraMap k V.K (algebraMap (𝓞 k) k β) with hAlgMapNeZero
  have hBetaImageNeZero : betaImage ≠ 0 := (map_ne_zero _).2 hBeta
  set n := Q.totalDegree
  have heval : ∀ m, n ≤ m → ∀ b : Fin (V.M + 1),
      aeval (fun i => V.coord i / V.coord b)
          ((homogenizeAt2 Q b₀ m).map (algebraMap (𝓞 k) k)) =
        (V.coord b₀ / V.coord b) ^ m * (betaImage * factorialBoundedForms) := by
    intro m hm b
    have hFun : (fun i => V.coord i / V.coord b) =
        fun i => V.coord b₀ / V.coord b * (V.coord i / V.coord b₀) := by
      funext i
      field_simp [V.coordNeZero b, V.coordNeZero b₀]
    rw [aeval_def, eval₂_map, hFun, eval_homogenizeAt_scaled _ _ _ hm _ _
      (div_self (V.coordNeZero b₀)), ← eval₂_map, ← aeval_def, hQ, map_mul, aeval_C, hP]
  have hG : (homogenizeAt2 Q b₀ (n + 1)).IsHomogeneous (n + 1) :=
    homogenizeAt_isHomogeneous Q b₀ (Nat.le_succ n)
  have hBetaRegular : ∀ b z, z ∈ (V.chart2 b).1 → IsRegularAt2 z betaImage := fun b z hz => by
    simpa [aeval_C, hAlgMapNeZero] using V.regularAt_aeval_coord_ratios b (C (algebraMap (𝓞 k) k β)) hz
  refine ⟨homogenizeAt2 Q b₀ (n + 1), n + 1, hG, ⟨⟨n + 1, hG⟩, fun z hz b hzb => ?_⟩,
    fun b hxb => ?_⟩
  · obtain ⟨cs, hcs⟩ := (V.mem_chart_iff2 b z).1 hzb b₀
    by_cases hzMem : z ∈ (V.chart2 b₀).1
    · have hPointSupport := (D.mem_support_iff_of_mem hzMem).1 hz
      have hfz : V.X.presheaf.germ (V.chart2 b₀).1 z hzMem f ∈
          IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← Scheme.mem_basicOpen _ _ z hzMem]
        exact (Scheme.mem_zeroLocus_iff _ _ _).1 hPointSupport f hDeg4
      obtain ⟨cβ, hBetaStep2⟩ := hBetaRegular b z hzb
      refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.chart2 b₀).1 z hzMem f,
        Ideal.mul_mem_left _ _ hfz, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, hBetaStep2, hGerm3, mul_assoc]
    · have hcsMemMaximalIdeal : cs ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        apply hzMem
        refine (V.mem_chart_iff2 b₀ z).2 fun i => ?_
        obtain ⟨e, he⟩ := (V.mem_chart_iff2 b z).1 hzb i
        refine ⟨e * d, ?_⟩
        have hd' : algebraMap _ V.K d = V.coord b / V.coord b₀ := by
          have h1 : algebraMap _ V.K cs * algebraMap _ V.K d = 1 := by
            rw [← map_mul, hd, map_one]
          rw [hcs] at h1
          rw [eq_div_iff (V.coordNeZero b₀)]
          field_simp [V.coordNeZero b, V.coordNeZero b₀] at h1
          linear_combination h1
        rw [map_mul, he, hd']
        field_simp [V.coordNeZero b, V.coordNeZero b₀]
      obtain ⟨c₂, hc₂⟩ :=
        V.regularAt_aeval_coord_ratios b ((homogenizeAt2 Q b₀ n).map (algebraMap (𝓞 k) k)) hzb
      refine ⟨cs * c₂, Ideal.mul_mem_right _ _ hcsMemMaximalIdeal, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, hcs, hc₂, heval n le_rfl b, pow_succ]
      ring
  · obtain ⟨cs, hcs⟩ := (V.mem_chart_iff2 b x).1 hxb b₀
    obtain ⟨cβ, hBetaStep2⟩ := hBetaRegular b x hxb
    have hus : IsUnit cs := isUnit_of_regularAt_inv hcs
      (div_ne_zero (V.coordNeZero b₀) (V.coordNeZero b)) (by
        rw [inv_div]; exact (V.mem_chart_iff2 b₀ x).1 hx₀ b)
    have hUnitInv2 : IsUnit cβ := isUnit_of_regularAt_inv hBetaStep2 hBetaImageNeZero (by
      simpa [aeval_C, hAlgMapNeZero, map_inv₀] using
        V.regularAt_aeval_coord_ratios b (C (algebraMap (𝓞 k) k β)⁻¹) hxb)
    have huf : IsUnit (V.X.presheaf.germ (V.chart2 b₀).1 x hx₀ f) :=
      (Scheme.mem_basicOpen _ _ x hx₀).1 hfx
    refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.chart2 b₀).1 x hx₀ f,
      ((hus.pow _).mul hUnitInv2).mul huf, ?_⟩
    rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, hBetaStep2, hGerm3, mul_assoc]

end ArithmeticCore.V.SchemeSetting2
