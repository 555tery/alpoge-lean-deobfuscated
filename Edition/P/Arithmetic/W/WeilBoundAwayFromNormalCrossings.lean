/- Reading edition
Shows that a Weil function for a divisor dominating a normal crossings ideal sheaf is
bounded above at finite places, using dehomogenized saturating polynomials, chart changes
and uniform regularity exponents.
-/

module
public import P.Arithmetic.P.ProjectiveModelDivisorStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace IsDedekindDomain
  ArithmeticCore.V.SchemeSetting2 Variety2

namespace WeilBoundAwayFromSupportReduction

variable {k : Type} [Field k] [NumberField k]

private def dehomogenizedEval (V : SmoothProjModel k) (b : Fin (V.M + 1))
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : V.K :=
  aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

omit [NumberField k] in
private theorem aeval_div_of_isHomogeneous2 {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) {d : ℕ} (hG : G.IsHomogeneous d) (y : Fin n → K) (c : K) :
    aeval (fun i => y i / c) (G.map (algebraMap (𝓞 k) k)) =
      aeval y (G.map (algebraMap (𝓞 k) k)) / c ^ d := by
  classical
  simp only [aeval_def, eval₂_map]
  rw [eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ i, α i = d := by
    have h := hG (mem_support_iff.1 hα)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hdeg]

omit [NumberField k] in
private theorem isRegularAt_dehomogenize (V : SmoothProjModel k) {x : V.X} {b : Fin (V.M + 1)}
    (hx : x ∈ (V.chart2 b).1) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    IsRegularAt2 x (dehomogenizedEval V b g) := by
  refine (V.regularIff b _).2 ?_ x hx
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

omit [NumberField k] in
private theorem isRegularAt_aeval_and_value_aeval3 (V : SmoothProjModel k) {F : Type} [Field F] [Algebra k F]
    (P : (toVariety3 V).RationalPoint2 F) {n : ℕ} (t : Fin n → V.K) (ht : ∀ i, IsRegularAt2 P.pt (t i))
    (p : MvPolynomial (Fin n) k) :
    IsRegularAt2 P.pt (aeval t p) ∧ P.value2 (aeval t p) = aeval (fun i => P.value2 (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨isRegularAt_algebraMap (V := toVariety3 V) P.pt a, P.value_algebraMap a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨(localRing2 P.pt).add_mem hp.1 hq.1, by rw [P.value_add5 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨(localRing2 P.pt).mul_mem hp.1 (ht i), by rw [P.value_mul7 hp.1 (ht i), hp.2]⟩

omit [NumberField k] in
private theorem value_dehomogenize (V : SmoothProjModel k) {F : Type} [Field F] [Algebra k F]
    (P : (toVariety3 V).RationalPoint2 F) {b : Fin (V.M + 1)} (hP : P.pt ∈ (V.chart2 b).1)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    P.value2 (dehomogenizedEval V b g) =
      aeval (fun i => P.value2 (V.coord i / V.coord b)) (g.map (algebraMap (𝓞 k) k)) :=
  (isRegularAt_aeval_and_value_aeval3 V P _ (fun i => (V.mem_chart_iff2 b P.pt).1 hP i) _).2

omit [NumberField k] in
private theorem exists_closed_ne_top_in_chart (V : SmoothProjModel k) (b : Fin (V.M + 1)) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x, x ∉ Z → x ∈ (V.chart2 b).1 := by
  refine ⟨⟨((V.chart2 b).1 : Set V.X)ᶜ, (V.chart2 b).1.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ (V.chart2 b).1 :=
      (V.mem_chart_iff2 b _).2 fun i => is_regular_at_generic_point _
    have : genericPoint V.X ∈ (⊤ : Closeds V.X) := trivial
    rw [← h] at this
    exact this hη
  · exact fun x hx => by_contra fun h => hx h

private theorem exists_finite_generators_jacobianSaturated (V : SmoothProjModel k) (D : V.X.IdealSheafData) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (V.M + 1)) (𝓞 k)), (∀ i, V.HomogeneousLocallyVanishing D (g i)) ∧
      ∀ G, V.HomogeneousLocallyVanishing D G → G ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hsS, hSpan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {G : MvPolynomial (Fin (V.M + 1)) (𝓞 k) | V.HomogeneousLocallyVanishing D G}).1
      (IsNoetherian.noetherian (Ideal.span {G | V.HomogeneousLocallyVanishing D G}))
  refine ⟨s.card, fun i => (s.equivFin.symm i : MvPolynomial _ _),
    fun i => hsS (s.equivFin.symm i).2, fun G hG => ?_⟩
  have hrange : Set.range (fun i => (s.equivFin.symm i : MvPolynomial (Fin (V.M + 1)) (𝓞 k))) =
      (s : Set _) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hmem : G ∈ Ideal.span {G | V.HomogeneousLocallyVanishing D G} := Ideal.subset_span hG
  rw [hrange]
  change G ∈ Submodule.span _ _ at hmem
  rw [hSpan] at hmem
  exact hmem

omit [NumberField k] in
private theorem valuation_aeval_le_one2 {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F) (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (c : MvPolynomial (Fin n) (𝓞 k)) :
    w.valuation F (aeval z (c.map (algebraMap (𝓞 k) k))) ≤ 1 := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact w.valuation_le_one (K := F) ⟨algebraMap k F a, IsIntegral.algebraMap a.2⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz j)

omit [NumberField k] in
private theorem valuation_lt_one_of_mem_span {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) (𝓞 k)) (G : MvPolynomial (Fin n) (𝓞 k))
    (hG : G ∈ Ideal.span (Set.range g)) (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F)
    (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (hg : ∀ i, w.valuation F (aeval z ((g i).map (algebraMap (𝓞 k) k))) < 1) :
    w.valuation F (aeval z (G.map (algebraMap (𝓞 k) k))) < 1 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one2 w z hz c)) hx

omit [NumberField k] in
private theorem finite_places_small_dehomogenized {F : Type} [Field F] [NumberField F] [Algebra k F] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) (e : ℕ) (hG : G.IsHomogeneous e) (y : Fin n → F)
    (hy : aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) :
    {w : HeightOneSpectrum (𝓞 F) | ∃ b, y b ≠ 0 ∧
      (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
      w.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1}.Finite := by
  set degreeFactor3 := aeval y (G.map (algebraMap (𝓞 k) k)) with hyEq3
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) degreeFactor3⁻¹).union
    (Set.finite_iUnion fun i => HeightOneSpectrum.Support.finite (𝓞 F) (y i))).subset ?_
  rintro w ⟨b, hb, -, hlt⟩
  by_contra hw
  simp only [Set.mem_union, Set.mem_iUnion, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at hw
  obtain ⟨h1, h2⟩ := hw
  rw [aeval_div_of_isHomogeneous2 G hG y (y b), ← hyEq3, map_div₀, map_pow] at hlt
  have hValAux9 : 1 ≤ w.valuation F degreeFactor3 := by
    rw [map_inv₀] at h1
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).1 h1
  have hyb : w.valuation F (y b) ^ e ≤ 1 := pow_le_one' (h2 b) e
  have hpos : w.valuation F (y b) ^ e ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have : w.valuation F degreeFactor3 ≤ w.valuation F degreeFactor3 / w.valuation F (y b) ^ e := by
    rw [le_div_iff₀ (zero_lt_iff.2 hpos)]
    exact mul_le_of_le_one_right' hyb
  exact absurd (hValAux9.trans this) (not_le.2 hlt)

private theorem finitePlace_norm_le_iff_valuation {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (x y : F) :
    IndexSet.norm (.inr w) x ≤ IndexSet.norm (.inr w) y ↔
      w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  change w x ≤ w y ↔ _
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

omit [NumberField k] in
private theorem not_mem_support_of_dominates (V : SmoothProjModel k) {D : V.X.IdealSheafData}
    {D' : (toVariety3 V).Divisor2} (hD : IsStrictNormalCrossingsDivisor D) (hCut3 : IsLocalEquationOf D' D) {x : V.X}
    (hx : x ∉ D'.support2) : x ∉ D.support := by
  intro hxD
  obtain ⟨-, U, hxU, n, f, J, -, hOpenEq⟩ := hD x
  have hu := hCut3 U (∏ i ∈ J, f i) x hxU hOpenEq
  have hx' : IsUnitAt2 (V := toVariety3 V) x (D'.eqn x) := by
    simpa [Divisor2.support2] using hx
  have hunit : IsUnitAt2 (V := toVariety3 V) x
      (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU (∏ i ∈ J, f i))) := by
    have := hu.mul hx'
    rwa [div_mul_cancel₀ _ (Divisor2.eqn_ne_zero _ _)] at this
  rw [isUnitAt_algebraMap_iff] at hunit
  rw [D.mem_support_iff_of_mem hxU] at hxD
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 hxD _ (hOpenEq ▸ Ideal.mem_span_singleton_self _)
    ((Scheme.mem_basicOpen _ _ x hxU).2 hunit)

private theorem exists_pow_div_eqn_regular (V : SmoothProjModel k) {D : V.X.IdealSheafData}
    {D' : (toVariety3 V).Divisor2} (hD : IsStrictNormalCrossingsDivisor D) (hCut3 : IsLocalEquationOf D' D)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (hWitness : V.HomogeneousLocallyVanishing D g) (x : V.X)
    (b : Fin (V.M + 1)) (hx : x ∈ (V.chart2 b).1) :
    ∃ e : ℕ, IsRegularAt2 x (dehomogenizedEval V b g ^ e / D'.eqn x) := by
  classical
  obtain ⟨-, U, hxU, n, f, J, -, hOpenEq⟩ := hD x
  obtain ⟨s, hsb, hxs⟩ := U.2.exists_basicOpen_le (V := (V.chart2 b).1) ⟨x, hx⟩ hxU
  set U' : V.X.affineOpens := V.X.affineBasicOpen s with hU'
  have hOpenLe2 : U' ≤ U := V.X.affineBasicOpen_le s
  set h' : Γ(V.X, U'.1) :=
    (V.X.presheaf.map (CategoryTheory.homOfLE hOpenLe2).op).hom (∏ i ∈ J, f i) with hh'
  have hIdealEq : D.ideal U' = Ideal.span {h'} := by
    rw [← D.map_ideal hOpenLe2, hOpenEq, Ideal.map_span, Set.image_singleton]
  have hxMemOpen : x ∈ U'.1 := hxs
  have hOpenSubset : ∀ z ∈ U'.1, z ∈ (V.chart2 b).1 := fun z hz => hsb hz
  have : Nonempty U'.1 := ⟨⟨x, hxMemOpen⟩⟩
  obtain ⟨sq, hsq⟩ := (mem_range_germ_to_function_field_iff U'.2 (dehomogenizedEval V b g)).2
    fun z hz => isRegularAt_dehomogenize V (hOpenSubset z hz) g
  have hMemRadical : sq ∈ (Ideal.span {h'}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    let P : PrimeSpectrum Γ(V.X, U'.1) := ⟨p, hpp⟩
    have hz : U'.2.fromSpec P ∈ U'.1 := from_spec_mem U'.2 P
    have hDV : U'.2.fromSpec P ∈ D.support := by
      rw [D.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
      intro a ha hza
      rw [hIdealEq] at ha
      have h1 : P ∈ U'.2.fromSpec ⁻¹ᵁ V.X.basicOpen a := hza
      rw [U'.2.fromSpec_preimage_basicOpen] at h1
      exact h1 (hp ha)
    obtain ⟨c, hc, hcAux⟩ := hWitness.2 _ hDV b (hOpenSubset _ hz)
    let _ : Algebra Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) :=
      TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨U'.2.fromSpec P, hz⟩
    have : IsLocalization.AtPrime (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal :=
      U'.2.isLocalization_stalk' P hz
    have hGerm3 : algebraMap Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) sq = c := by
      apply stalk_algebraMap_injective (U'.2.fromSpec P)
      refine ((Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hz sq).trans hsq).trans ?_
      exact hcAux.symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal sq).1 (hGerm3 ▸ hc)
  obtain ⟨e, he⟩ := hMemRadical
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨e, ?_⟩
  have hApplied := hCut3 U' h' x hxMemOpen hIdealEq
  have hg : algebraMap _ V.K (V.X.presheaf.germ U'.1 x hxMemOpen h') =
      V.X.germToFunctionField U'.1 h' :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hxMemOpen h'
  have hq : dehomogenizedEval V b g ^ e =
      V.X.germToFunctionField U'.1 a * V.X.germToFunctionField U'.1 h' := by
    rw [← hsq, ← map_pow, ← ha, map_mul]
  rw [hq, mul_div_assoc, ← hg]
  exact (localRing2 x).mul_mem ⟨V.X.presheaf.germ U'.1 x hxMemOpen a,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hxMemOpen a⟩ hApplied.2.1

private theorem exists_chart_change_unit (V : SmoothProjModel k) {A : (toVariety3 V).Divisor2}
    (hA : IsHyperplaneDivisor V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) {x : V.X} {b : Fin (V.M + 1)} (hx : x ∈ (V.chart2 b).1) :
    ∃ u : V.K, IsRegularAt2 x u ∧ dehomogenizedEval V 0 g * A.eqn x ^ d = dehomogenizedEval V b g * u ^ d := by
  have h0 : V.coord 0 ≠ 0 := V.coordNeZero 0
  have hb : V.coord b ≠ 0 := V.coordNeZero b
  have hAx : A.eqn x ≠ 0 := A.eqn_ne_zero x
  have hu := hA b x hx
  refine ⟨A.eqn x / (V.coord 0 / V.coord b), ?_, ?_⟩
  · simpa [inv_div] using hu.2.2
  · have key : dehomogenizedEval V b g = dehomogenizedEval V 0 g / (V.coord b / V.coord 0) ^ d := by
      rw [dehomogenizedEval, dehomogenizedEval, ← aeval_div_of_isHomogeneous2 g hg _ _]
      simp only [div_div_div_cancel_right₀ h0]
    rw [key]
    field_simp
    ring

private theorem regular_succ_of_regular (V : SmoothProjModel k)
    {D' A : (toVariety3 V).Divisor2} (hA : IsHyperplaneDivisor V A)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ} (hg : g.IsHomogeneous d) (e : ℕ) (x : V.X)
    (h : IsRegularAt2 x (dehomogenizedEval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    IsRegularAt2 x
      (dehomogenizedEval V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.covers2 x
  obtain ⟨u, hu, hArithStep⟩ := exists_chart_change_unit V hA g hg hb
  have hreg : IsRegularAt2 x (dehomogenizedEval V 0 g * A.eqn x ^ d) := by
    rw [hArithStep]
    exact (localRing2 x).mul_mem (isRegularAt_dehomogenize V hb g) ((localRing2 x).pow_mem hu d)
  have : dehomogenizedEval V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ)) =
      dehomogenizedEval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (dehomogenizedEval V 0 g * A.eqn x ^ d) := by
    simp only [zpow_natCast, add_mul, one_mul, pow_add, pow_one]
    ring
  rw [this]
  exact (localRing2 x).mul_mem h hreg

private theorem exists_exponent_regular_at (V : SmoothProjModel k) {D : V.X.IdealSheafData}
    {D' A : (toVariety3 V).Divisor2} (hD : IsStrictNormalCrossingsDivisor D) (hCut3 : IsLocalEquationOf D' D)
    (hA : IsHyperplaneDivisor V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (hWitness : V.HomogeneousLocallyVanishing D g) (x : V.X) :
    ∃ e : ℕ, IsRegularAt2 x
      (dehomogenizedEval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.covers2 x
  obtain ⟨e, he⟩ := exists_pow_div_eqn_regular V hD hCut3 g hWitness x b hb
  obtain ⟨u, hu, hArithStep⟩ := exists_chart_change_unit V hA g hg hb
  refine ⟨e, ?_⟩
  have : dehomogenizedEval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) =
      dehomogenizedEval V b g ^ e / D'.eqn x * (u ^ d) ^ e := by
    rw [zpow_natCast, zpow_neg_one, pow_mul']
    have : dehomogenizedEval V 0 g ^ e * ((D'.eqn x)⁻¹ * (A.eqn x ^ d) ^ e) =
        (dehomogenizedEval V 0 g * A.eqn x ^ d) ^ e * (D'.eqn x)⁻¹ := by ring
    rw [this, hArithStep]
    ring
  rw [this]
  exact (localRing2 x).mul_mem he ((localRing2 x).pow_mem ((localRing2 x).pow_mem hu d) e)

omit [NumberField k] in
private theorem regular_on_open_nhd (V : SmoothProjModel k)
    {D' A : (toVariety3 V).Divisor2} (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (d e : ℕ) (x : V.X)
    (h : IsRegularAt2 x (dehomogenizedEval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U,
      IsRegularAt2 y (dehomogenizedEval V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨U₁, hx₁, h₁⟩ := exists_open_regular_of_regularAt h
  obtain ⟨U₂, hx₂, h₂⟩ := D'.locally x
  obtain ⟨U₃, hx₃, h₃⟩ := A.locally x
  refine ⟨U₁ ⊓ U₂ ⊓ U₃, ⟨⟨hx₁, hx₂⟩, hx₃⟩, fun y hy => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, hThirdAux2⟩ := hy
  obtain ⟨hCoeff2, hD2, hAx, hySpec2⟩ : D'.eqn x ≠ 0 ∧ D'.eqn y ≠ 0 ∧ A.eqn x ≠ 0 ∧ A.eqn y ≠ 0 :=
    ⟨D'.eqn_ne_zero x, D'.eqn_ne_zero y, A.eqn_ne_zero x, A.eqn_ne_zero y⟩
  have : dehomogenizedEval V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)) =
      dehomogenizedEval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (D'.eqn x / D'.eqn y) * ((A.eqn x / A.eqn y)⁻¹) ^ (e * d) := by
    rw [zpow_natCast, zpow_natCast, zpow_neg_one, zpow_neg_one, inv_div]
    have hn : A.eqn x ^ (e * d) ≠ 0 := pow_ne_zero _ hAx
    rw [div_pow]
    field_simp
  rw [this]
  exact (localRing2 y).mul_mem ((localRing2 y).mul_mem (h₁ y hy₁) (h₂ y hy₂).2.1)
    ((localRing2 y).pow_mem (h₃ y hThirdAux2).2.2 _)

private theorem exists_uniform_exponent_regular (V : SmoothProjModel k) {D : V.X.IdealSheafData}
    {D' A : (toVariety3 V).Divisor2} (hD : IsStrictNormalCrossingsDivisor D) (hCut3 : IsLocalEquationOf D' D)
    (hA : IsHyperplaneDivisor V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (hWitness : V.HomogeneousLocallyVanishing D g) :
    ∃ e : ℕ, ∀ x, IsRegularAt2 x
      (dehomogenizedEval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  let R : ℕ → V.X → Prop := fun e y =>
    IsRegularAt2 y (dehomogenizedEval V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)))
  let O : ℕ → Set V.X := fun e => {y | ∃ U : V.X.Opens, y ∈ U ∧ ∀ z ∈ U, R e z}
  have hO : ∀ e, IsOpen (O e) := fun e => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨U, hy, hU⟩ => ⟨U, fun z hz => ⟨U, hz, hU⟩, U.2, hy⟩
  have hmono : Monotone O := by
    refine monotone_nat_of_le_succ fun e y ⟨U, hy, hU⟩ => ⟨U, hy, fun z hz => ?_⟩
    exact regular_succ_of_regular V (D' := D') hA g hg e z (hU z hz)
  have hcover : (Set.univ : Set V.X) ⊆ ⋃ e, O e := fun x _ => by
    obtain ⟨e, he⟩ := exists_exponent_regular_at V hD hCut3 hA g hg hWitness x
    obtain ⟨U, hx, hU⟩ := regular_on_open_nhd V (D' := D') (A := A) g d e x he
    exact Set.mem_iUnion.2 ⟨e, U, hx, hU⟩
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨e, he⟩ := isCompact_univ.elim_directed_cover O hO hcover hmono.directed_le
  exact ⟨e, fun x => (he (Set.mem_univ x)).elim fun U ⟨hx, hU⟩ => hU x hx⟩

end WeilBoundAwayFromSupportReduction

open WeilBoundAwayFromSupportReduction in
theorem weil_bound_away_from_support_reduction : WeilBoundAwayFromSupportReduction := by
  intro hPL exists_polynomial_at_point hWBound hEntropyB hSB hHG closed_set_bounds k _ _ V D D' l hD hCut3 hl
  classical
  obtain ⟨A, hA, -⟩ := hEntropyB k V
  obtain ⟨lA2, hlAux⟩ := hWBound k (toVariety3 V) A
  obtain ⟨r, g, hgEq, hSpan⟩ := exists_finite_generators_jacobianSaturated V D
  choose d hd using fun i => (hgEq i).1
  choose e he using fun i => exists_uniform_exponent_regular V hD hCut3 hA (g i) (hd i) (hgEq i)
  obtain ⟨transport2, hZc, hClosedSpec⟩ := exists_closed_ne_top_in_chart V 0
  have hSection : ∀ i, ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F]
      [Algebra k F] (P : (toVariety3 V).RationalPoint2 F) (w : IndexSet F), P.pt ∉ Z → dehomogenizedEval V 0 (g i) ≠ 0 →
        Real.log (w.norm (P.value2 (dehomogenizedEval V 0 (g i) ^ e i))) ≤
          -l F P w + ((e i * d i : ℕ) : ℝ) * lA2 F P w + Real.log (w.bound N) := by
    intro i
    by_cases h0 : dehomogenizedEval V 0 (g i) = 0
    · exact ⟨transport2, 1, hZc, fun F _ _ _ P w _ h => absurd h0 h⟩
    obtain ⟨Z, N, hDataZ, hb⟩ := hSB k (toVariety3 V) (Fin 2) ![D', A] ![l, lA2]
      ![-1, ((e i * d i : ℕ) : ℤ)] (dehomogenizedEval V 0 (g i) ^ e i)
      (by intro j; fin_cases j <;> simpa) (pow_ne_zero _ h0)
      (by intro x; simpa [Fin.prod_univ_two] using he i x)
    refine ⟨Z, N, hDataZ, fun F _ _ _ P w hP _ => ?_⟩
    have := hb F P w hP
    simpa [Fin.sum_univ_two] using this
  choose scaledOrbitSet baseError hSizeBound19 hNBound3 using hSection
  have hAEq : ∀ x b, x ∈ (V.chart2 b).1 → ∃ u : V.K, IsUnitAt2 (V := toVariety3 V) x u ∧
      A.eqn x = V.coord 0 / V.coord b * u := by
    intro x b hx
    have h := hA b x hx
    refine ⟨(V.coord 0 / V.coord b / A.eqn x)⁻¹, h.inv2, ?_⟩
    have h1 : V.coord 0 / V.coord b ≠ 0 := div_ne_zero (V.coordNeZero 0) (V.coordNeZero b)
    rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1]
  obtain ⟨MulGroupRing, levelCount, CA, hZBound9, hgen⟩ := hHG k (toVariety3 V) A lA2 (V.M + 1)
    (fun j => V.coord j / V.coord 0) hlAux
    (by
      intro j x
      obtain ⟨b, hb⟩ := V.covers2 x
      obtain ⟨u, hu, huSpec⟩ := hAEq x b hb
      have : V.coord j / V.coord 0 * A.eqn x ^ 1 = V.coord j / V.coord b * u := by
        rw [pow_one, huSpec]
        field_simp [V.coordNeZero 0, V.coordNeZero b]
      change IsRegularAt2 x (V.coord j / V.coord 0 * A.eqn x ^ 1)
      rw [this]
      exact (localRing2 x).mul_mem ((V.mem_chart_iff2 b x).1 hb j) hu.2.1)
    (by
      intro x
      obtain ⟨b, hb⟩ := V.covers2 x
      obtain ⟨u, hu, huSpec⟩ := hAEq x b hb
      refine ⟨b, ?_⟩
      have : V.coord b / V.coord 0 * A.eqn x = u := by
        rw [huSpec]
        field_simp [V.coordNeZero 0, V.coordNeZero b]
      rw [this]
      exact hu)
  obtain ⟨invariantSubspaceClosed, hZEval, hDivisorSpec2⟩ := (closed_set_bounds k (toVariety3 V)).2.1 D'
  obtain ⟨TraceOrthogonalAndProjectionBounds, hOneLeZ, hUpperBound24⟩ := (closed_set_bounds k (toVariety3 V)).2.2 (Fin r) scaledOrbitSet hSizeBound19
  obtain ⟨Z, hDataZ, hZLePow⟩ := (closed_set_bounds k (toVariety3 V)).2.2 (Fin 4) ![TraceOrthogonalAndProjectionBounds, MulGroupRing, transport2, invariantSubspaceClosed]
    (by intro j; fin_cases j <;> simpa)
  have hFirstLeZ : TraceOrthogonalAndProjectionBounds ≤ Z := by simpa using hZLePow 0
  have hSecondLeZ : MulGroupRing ≤ Z := by simpa using hZLePow 1
  have hThirdLeZ : transport2 ≤ Z := by simpa using hZLePow 2
  have hFourthLeZ : invariantSubspaceClosed ≤ Z := by simpa using hZLePow 3
  refine ⟨Z, ∏ i, (levelCount ^ (e i * d i) * baseError i), hDataZ, ?_⟩
  intro F _ _ _ P c hPCast hc
  have hP0 : P.pt ∈ (V.chart2 0).1 := hClosedSpec _ fun h => hPCast (hThirdLeZ h)
  have hPD : P.pt ∉ D'.support2 := fun h => hPCast (hFourthLeZ (hDivisorSpec2 h))
  have hA3 : P.pt ∉ MulGroupRing := fun h => hPCast (hSecondLeZ h)
  have hPs : ∀ i, P.pt ∉ scaledOrbitSet i := fun i h => hPCast (hFirstLeZ (hUpperBound24 i h))
  set u : Fin (V.M + 1) → F := fun j => P.value2 (V.coord j / V.coord 0) with hu
  have hu0 : u 0 = 1 := by
    simp only [hu, div_self (V.coordNeZero 0)]
    rw [← map_one (algebraMap k V.K), RationalPoint2.value_algebraMap, map_one]
  have hY2 : (c • fun i => P.value2 (V.coord i / V.coord 0)) = fun j => c * u j :=
    funext fun j => by simp [hu]
  rw [hY2]
  refine ⟨?_, ?_⟩
  · have hxD : P.pt ∉ D.support := not_mem_support_of_dominates V hD hCut3 hPD
    obtain ⟨G, hGEq, hGPrime2, hGAux5, hSwap3⟩ := exists_polynomial_at_point k V D P.pt hxD
    obtain ⟨cc, hcc, hCoeffSpec9⟩ := hSwap3 0 hP0
    have hGVal : aeval u (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [← value_dehomogenize V P hP0 G, RationalPoint2.value_ne_zero_iff_isUnitAt]
      have : dehomogenizedEval V 0 G = algebraMap _ V.K cc := hCoeffSpec9.symm
      rw [this]
      exact isUnitAt_algebraMap_iff.2 hcc
    have hy : aeval (fun j => c * u j) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      intro h0
      apply hGVal
      have := aeval_div_of_isHomogeneous2 G hGPrime2 (fun j => c * u j) c
      simp only [mul_div_cancel_left₀ _ hc] at this
      rw [this, h0, zero_div]
    refine (finite_places_small_dehomogenized G hGEq hGPrime2 _ hy).subset ?_
    intro w hw
    exact hw G hGAux5
  · intro w hnot
    simp only [SmoothProjModel.IsBadPlace] at hnot
    push Not at hnot
    obtain ⟨G, hGAux5, hG⟩ := hnot
    set v := w.maximalIdeal.valuation F with hWitness
    set wp : IndexSet F := .inr w with hwp
    obtain ⟨prodB, -, hNonneg6⟩ := Finset.exists_max_image Finset.univ (fun j => v (c * u j))
      Finset.univ_nonempty
    have hy0 : c * u 0 ≠ 0 := by rw [hu0, mul_one]; exact hc
    have hCoordNe5 : c * u prodB ≠ 0 := by
      intro h
      have := hNonneg6 0 (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have hubNe : u prodB ≠ 0 := right_ne_zero_of_mul hCoordNe5
    have hGOne := hG prodB hCoordNe5 (fun j => hNonneg6 j (Finset.mem_univ _))
    set z : Fin (V.M + 1) → F := fun j => c * u j / (c * u prodB) with hz
    have hValLeOne4 : ∀ j, v (z j) ≤ 1 := by
      intro j
      rw [hz, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hCoordNe5))).2
        (hNonneg6 j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (aeval z ((g i).map (algebraMap (𝓞 k) k))) := by
      by_contra hcon
      push Not at hcon
      exact absurd (valuation_lt_one_of_mem_span g G (hSpan G hGAux5) w.maximalIdeal z hValLeOne4 hcon)
        (not_lt.2 hGOne)
    obtain ⟨hmul, hBounded3, -, -, -⟩ := hPL F
    have hMulAux8 : ∀ x y, wp.norm (x * y) = wp.norm x * wp.norm y := fun x y => (hmul wp x y).1
    have hnpos : ∀ x, x ≠ 0 → 0 < wp.norm x := fun x hx =>
      lt_of_le_of_ne (hmul wp x x).2.2.1 (Ne.symm fun h => hx ((hmul wp x x).2.2.2.1.1 h))
    have hn1 : wp.norm 1 = 1 := map_one w
    have hPowAux14 : ∀ x (m : ℕ), wp.norm (x ^ m) = wp.norm x ^ m := by
      intro x m
      induction m with
      | zero => simp [hn1]
      | succ m ih => rw [pow_succ, hMulAux8, ih, pow_succ]
    have hLogBoundMul : ∀ N N' : ℕ+, Real.log (wp.bound (N * N')) =
        Real.log (wp.bound N) + Real.log (wp.bound N') := by
      intro N N'
      have h1 := (hBounded3 wp N N').1
      have h2 := (hBounded3 wp N' N).1
      rw [(hBounded3 wp N N').2.1, Real.log_mul (by linarith) (by linarith)]
    have hBoundNonneg6 : ∀ N : ℕ+, 0 ≤ Real.log (wp.bound N) := fun N => Real.log_nonneg (hBounded3 wp N N).1
    have hPowEq10 : ∀ (N : ℕ+) (m : ℕ), Real.log (wp.bound (N ^ m)) = m * Real.log (wp.bound N) := by
      intro N m
      induction m with
      | zero =>
        have h := hLogBoundMul 1 1
        rw [mul_one] at h
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ m ih => rw [pow_succ, hLogBoundMul, ih]; push_cast; ring
    have hValPow2 : ∀ (f : V.K) (m : ℕ), IsRegularAt2 P.pt f →
        P.value2 (f ^ m) = P.value2 f ^ m ∧ IsRegularAt2 P.pt (f ^ m) := by
      intro f m hf
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), RationalPoint2.value_algebraMap, map_one]
        · rw [pow_zero, ← map_one (algebraMap k V.K)]
          exact isRegularAt_algebraMap _ _
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, P.value_mul7 ih.2 hf, ih.1, pow_succ]
        · rw [pow_succ]
          exact (localRing2 P.pt).mul_mem ih.2 hf
    have hzu : z = fun j => u j / u prodB := by
      ext j
      simp only [hz]
      exact mul_div_mul_left _ _ hc
    have hEvalZNe : aeval z ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := fun h => by
      rw [h, map_zero] at hi; exact absurd hi (by simp)
    have hgu : aeval u ((g i).map (algebraMap (𝓞 k) k)) =
        aeval z ((g i).map (algebraMap (𝓞 k) k)) * u prodB ^ d i := by
      rw [hzu, aeval_div_of_isHomogeneous2 (g i) (hd i) u (u prodB), div_mul_cancel₀ _ (pow_ne_zero _ hubNe)]
    have hVal2 : P.value2 (dehomogenizedEval V 0 (g i)) = aeval u ((g i).map (algebraMap (𝓞 k) k)) :=
      value_dehomogenize V P hP0 (g i)
    have hEvalUNe : aeval u ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [hgu]
      exact mul_ne_zero hEvalZNe (pow_ne_zero _ hubNe)
    have hSectionNe : dehomogenizedEval V 0 (g i) ≠ 0 := ((RationalPoint2.value_ne_zero_iff_isUnitAt P).1 (hVal2 ▸ hEvalUNe)).1
    have hsb := hNBound3 i F P wp (hPs i) hSectionNe
    rw [(hValPow2 _ (e i) (isRegularAt_dehomogenize V hP0 (g i))).1, hVal2, hPowAux14, hgu, hMulAux8, hPowAux14,
      Real.log_pow, Real.log_mul (hnpos _ hEvalZNe).ne' (pow_pos (hnpos _ hubNe) _).ne',
      Real.log_pow] at hsb
    have hLogNormNonneg3 : 0 ≤ Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) := by
      apply Real.log_nonneg
      rw [← hn1]
      exact (finitePlace_norm_le_iff_valuation w 1 _).2 (by rw [map_one]; exact hi)
    have hNormMax : ∀ j, wp.norm (u j) ≤ wp.norm (u prodB) := by
      intro j
      have h := (finitePlace_norm_le_iff_valuation w (c * u j) (c * u prodB)).2 (hNonneg6 j (Finset.mem_univ _))
      have hcpos := hnpos c hc
      change wp.norm (c * u j) ≤ wp.norm (c * u prodB) at h
      rw [hMulAux8, hMulAux8] at h
      exact le_of_mul_le_mul_left h hcpos
    have hsup : (⨆ j, wp.norm (u j)) = wp.norm (u prodB) :=
      le_antisymm (ciSup_le hNormMax)
        (le_ciSup (f := fun j => wp.norm (u j)) (Set.finite_range _).bddAbove prodB)
    have hA' := ((hgen F P hA3).1 wp)
    change |lA2 F P wp - Real.log (⨆ j, wp.norm (u j))| ≤ _ at hA'
    rw [hsup] at hA'
    have hAbsUpper := (abs_le.1 hA').2
    have hProdBound : Real.log (wp.bound (levelCount ^ (e i * d i) * baseError i)) ≤
        Real.log (wp.bound (∏ i, (levelCount ^ (e i * d i) * baseError i))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        hLogBoundMul (levelCount ^ (e i * d i) * baseError i)]
      linarith [hBoundNonneg6 (∏ j ∈ Finset.univ.erase i, (levelCount ^ (e j * d j) * baseError j))]
    rw [hLogBoundMul, hPowEq10] at hProdBound
    have key : ((e i * d i : ℕ) : ℝ) * lA2 F P wp ≤ ((e i * d i : ℕ) : ℝ) *
        (Real.log (wp.norm (u prodB)) + Real.log (wp.bound levelCount)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hcast : ((e i * d i : ℕ) : ℝ) = (e i : ℝ) * d i := by push_cast; ring
    rw [hcast] at key hProdBound hsb
    have hWeightedLogNonneg : 0 ≤ (e i : ℝ) * Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) :=
      mul_nonneg (Nat.cast_nonneg _) hLogNormNonneg3
    change l F P wp ≤ _
    nlinarith [hsb, key, hProdBound, hWeightedLogNonneg]

end ArithmeticCore.Complete2
