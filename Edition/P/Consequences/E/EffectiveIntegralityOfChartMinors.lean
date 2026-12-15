/- Reading edition
Combines bounds for chart generators and cotangent minors with an integrality estimate to
prove integrality of normalized minor powers divided by the chart section.
-/

module
public import P.Consequences.A.AlgebraicSizeOfCotangentMinorExpressions
public import P.Consequences.B.BoundedDenominatorClearingForMinors
public import P.Consequences.C.CotangentGeneratorsOnRationalCharts
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta AlgebraicSize

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀)

private theorem exists_bounded_integral_minor_power {G : ℕ → ℕ} (hint : Size2.Integral G) (E : IndependentParameterField)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.StructuralData g c)
    (ha : E.StructuralData g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (hfNe14 : f ≠ 0)
    (hDetMem3 : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (hDetUpdate3 : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (hEvalNe50 : AlgOfSize2 g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', AlgOfSize2 g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (exists_pos_bounded_integral_minor_pow hint E g c a hc ha hcard D hK w s f hw hs hs0 hfNe14 hDetMem3
    (fun J => ?_) hEvalNe50 hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert hDetUpdate3 (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def ChartLift.parameterFamily3 : Unit → uniformThetaSelfBound.Z.K := fun _ => uniformThetaSelfBound.w ChartVariable.doubleLowerThreshold

open Classical in
def ChartLift.chartGeneratorFamily (ω : CotangentGenerators ρ) (b : B) (f₀ : uniformThetaSelfBound.Z.K) :
    Fin (r + 1) ⊕ (uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b) →
      uniformThetaSelfBound.Z.K :=
  Sum.elim (fun l => uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b)) fun f => f / f₀

theorem ChartLift.algebra_map_mem_gen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k uniformThetaSelfBound.Z.K c ∈ gen uniformThetaSelfBound.parameterFamily3 := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k uniformThetaSelfBound.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k uniformThetaSelfBound.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range uniformThetaSelfBound.parameterFamily3 = {algebraMap k uniformThetaSelfBound.Z.K θ} := by
    ext
    simp [ChartLift.parameterFamily3, uniformThetaSelfBound.thresholdEq, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem ChartLift.exists_algebra_map_eq_of_mem_gen {a : uniformThetaSelfBound.Z.K} (ha : a ∈ gen uniformThetaSelfBound.parameterFamily3) :
    ∃ c : k, algebraMap k uniformThetaSelfBound.Z.K c = a := by
  have hle : gen uniformThetaSelfBound.parameterFamily3 ≤ (algebraMap k uniformThetaSelfBound.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [ChartLift.parameterFamily3, uniformThetaSelfBound.thresholdEq]⟩
  exact hle ha

theorem ChartLift.mem_adjoin_of_mem_chart (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : CotangentGenerators ρ) (b : B)
    (f₀ : uniformThetaSelfBound.Z.K) {x : uniformThetaSelfBound.Z.K} (hx : x ∈ uniformThetaSelfBound.Z.chart2 b) :
    x ∈ Algebra.adjoin (gen uniformThetaSelfBound.parameterFamily3) (Set.range (uniformThetaSelfBound.chartGeneratorFamily ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b) = uniformThetaSelfBound.Z.ξ l / uniformThetaSelfBound.Z.ξ b := by
      rw [eq_div_iff (uniformThetaSelfBound.xi_ne_zero b), uniformThetaSelfBound.quotient_mul_coord_eq]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [ChartLift.chartGeneratorFamily, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, uniformThetaSelfBound.algebra_map_mem_gen hθ c⟩ : gen uniformThetaSelfBound.parameterFamily3)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem ChartLift.mem_span_chart_generator_derivatives (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : CotangentGenerators ρ)
    (b : B) (f₀ : uniformThetaSelfBound.Z.K) {v : Fin uniformThetaSelfBound.Z.n → uniformThetaSelfBound.Z.K} (hWitness : v ∈ uniformThetaSelfBound.Z.chartDifferentialSpan b) :
    v ∈ Submodule.span (Algebra.adjoin (gen uniformThetaSelfBound.parameterFamily3) (Set.range (uniformThetaSelfBound.chartGeneratorFamily ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen uniformThetaSelfBound.parameterFamily3) (Set.range (uniformThetaSelfBound.chartGeneratorFamily ω b f₀)),
        y = fun i => uniformThetaSelfBound.Z.D i u} := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, uniformThetaSelfBound.mem_adjoin_of_mem_chart hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, uniformThetaSelfBound.mem_adjoin_of_mem_chart hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen uniformThetaSelfBound.parameterFamily3) (Set.range (uniformThetaSelfBound.chartGeneratorFamily ω b f₀))) hx

open Classical in
theorem ChartLift.card_chartMinors_le (hG : Good G) (hr : r + 1 ≤ uniformThetaSelfBound.m) {ω : CotangentGenerators ρ}
    (hGenusLe : ω.g ≤ uniformThetaSelfBound.m) (t : uniformThetaSelfBound.Z.K) (b : Fin (r + 1)) :
    (uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) t e b).card ≤ G^[3] uniformThetaSelfBound.m := by
  have hn : uniformThetaSelfBound.Z.n ≤ uniformThetaSelfBound.m := (Nat.le_succ_of_le uniformThetaSelfBound.derivation_rank_le).trans hr
  have h1 : ω.g ^ uniformThetaSelfBound.Z.n ≤ G^[1] uniformThetaSelfBound.m := hG.twice_pow_le (i := 0) hGenusLe hn
  have h2 : ω.g ^ uniformThetaSelfBound.Z.n * uniformThetaSelfBound.Z.n ≤ G^[2] uniformThetaSelfBound.m := hG.val_prod_le_add h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.val_add_le (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem ChartLift.graded_parameterFamily (hG : Good G) (hr : r + 1 ≤ uniformThetaSelfBound.m) :
    uniformThetaSelfBound.independentCoordinates.StructuralData (G^[5] uniformThetaSelfBound.m) uniformThetaSelfBound.parameterFamily3 :=
  ⟨(Nat.le_succ_of_le uniformThetaSelfBound.card_free_le_r).trans (hr.trans (hG.le_growth_iterate 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.le_growth_iterate 5 _))),
    fun _ => AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (uniformThetaSelfBound.size _)⟩

open Classical in
theorem ChartLift.graded_chartGeneratorFamily_and_card (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) (hr : r + 1 ≤ uniformThetaSelfBound.m)
    {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G uniformThetaSelfBound.m) (hGenusLe : ω.g ≤ uniformThetaSelfBound.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : uniformThetaSelfBound.Z.K}
    (hf₀ : f₀ ∈ uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b)
    (hfNe14 : f₀ ≠ 0) :
    uniformThetaSelfBound.independentCoordinates.StructuralData (G^[5] uniformThetaSelfBound.m) (uniformThetaSelfBound.chartGeneratorFamily ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b)) + 1 ≤
        G^[5] uniformThetaSelfBound.m := by
  have hFour : 1 ≤ G^[4] uniformThetaSelfBound.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b)) + 1 ≤
      G^[5] uniformThetaSelfBound.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := uniformThetaSelfBound.card_chartMinors_le hG hr hGenusLe (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] uniformThetaSelfBound.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : uniformThetaSelfBound.m + 1 ≤ uniformThetaSelfBound.m + 2).trans
        ((hG.add_two_le_growth _).trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.val_add_le h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le uniformThetaSelfBound.card_free_le_r).trans (hr.trans (hG.le_growth_iterate 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (uniformThetaSelfBound.size _)
  · exact alg_of_size_div2 hGrowthAux3 _ hFour (uniformThetaSelfBound.alg_size_of_mem_chart_family hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b hf)
      (uniformThetaSelfBound.alg_size_of_mem_chart_family hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b hf₀) hfNe14

open Classical in
theorem ChartLift.isIntegral_chart_minor_power_div (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) (hr : r + 1 ≤ uniformThetaSelfBound.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : CotangentGenerators ρ} {g : ℕ} (hg : g ≤ G uniformThetaSelfBound.m)
    (hGenusLe : ω.g ≤ uniformThetaSelfBound.m) (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise2 θ q = ω.c a b l)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : uniformThetaSelfBound.Z.K}
    (hf₀ : f₀ ∈ uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b)
    (hfNe14 : f₀ ≠ 0) (I : Fin uniformThetaSelfBound.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen uniformThetaSelfBound.parameterFamily3) (Set.range (uniformThetaSelfBound.chartGeneratorFamily ω b f₀)))
      ((uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I / f₀) ^ (G^[6] uniformThetaSelfBound.m) / uniformThetaSelfBound.w (ChartVariable.sectionRatio b)) := by
  set A := Algebra.adjoin (gen uniformThetaSelfBound.parameterFamily3) (Set.range (uniformThetaSelfBound.chartGeneratorFamily ω b f₀))
  set s := uniformThetaSelfBound.w (ChartVariable.sectionRatio b)
  set t := aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)
  have hs0 : s ≠ 0 := uniformThetaSelfBound.chart_section_ne_zero hs hEvalNe50 hB b
  have hsub : ∀ f ∈ uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have hDet3 : ∀ I, uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I ∈ uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] uniformThetaSelfBound.m, IsIntegral A ((uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] uniformThetaSelfBound.m = (G^[6] uniformThetaSelfBound.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (hDet3 I)⟩)).pow _).mul hint
  by_cases hn : uniformThetaSelfBound.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (uniformThetaSelfBound.Z.isAlgebraic_of_n_eq_zero hn _).isIntegral.tower_top⟩
  have hMulBound10 : uniformThetaSelfBound.m ≤ G^[5] uniformThetaSelfBound.m := hG.le_growth_iterate 5 _
  have hFour : 1 ≤ G^[4] uniformThetaSelfBound.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
  have hsize := fun {f} (hf : f ∈ uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) t e b) =>
    uniformThetaSelfBound.alg_size_of_mem_chart_family hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b hf
  obtain ⟨hThetaSpec12, hcard⟩ := uniformThetaSelfBound.graded_chartGeneratorFamily_and_card hG hGrowthAux3 hr hg hGenusLe hc hs hEvalNe50 hB b hf₀ hfNe14
  have hThetaAux20 := uniformThetaSelfBound.graded_parameterFamily hG hr
  have hK : ∀ x : uniformThetaSelfBound.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := uniformThetaSelfBound.Z.exists_div_of_mem_chart b (uniformThetaSelfBound.xi_ne_zero b) x
    exact ⟨p, uniformThetaSelfBound.mem_adjoin_of_mem_chart hθ ω b f₀ hp, q, uniformThetaSelfBound.mem_adjoin_of_mem_chart hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, cotangentRows uniformThetaSelfBound.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => uniformThetaSelfBound.Z.D i u} :=
    fun j => uniformThetaSelfBound.mem_span_chart_generator_derivatives hθ ω b f₀
      ((cotangent_generator_properties k r ι ρ deg hρ ω uniformThetaSelfBound.Z uniformThetaSelfBound.eqns).1 j b (uniformThetaSelfBound.xi_ne_zero b))
  have hsA : s ∈ A := by
    have h := uniformThetaSelfBound.Z.homogeneous_aeval_div_pow_mem_chart _ hs b (uniformThetaSelfBound.xi_ne_zero b)
    rw [← uniformThetaSelfBound.section_mul_coord_pow_eq b, mul_div_cancel_right₀ _ (pow_ne_zero _ (uniformThetaSelfBound.xi_ne_zero b))] at h
    exact uniformThetaSelfBound.mem_adjoin_of_mem_chart hθ ω b f₀ h.2
  have hDetUpdate3 : ∀ (J : Fin uniformThetaSelfBound.Z.n → Fin ω.g) (i₀ : Fin uniformThetaSelfBound.Z.n),
      (Matrix.updateRow (Matrix.of fun i => cotangentRows uniformThetaSelfBound.Z ω (J i)) i₀
        fun i => uniformThetaSelfBound.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => uniformThetaSelfBound.Z.D i s / s) = uniformThetaSelfBound.Z.chartLogDifferential2 t e b :=
      funext fun i => (uniformThetaSelfBound.log_derivative_eq_chart_quotient b i).symm
    have hm : uniformThetaSelfBound.Z.rowReplacementMinor (cotangentRows uniformThetaSelfBound.Z ω) (uniformThetaSelfBound.Z.chartLogDifferential2 t e b) J i₀ ∈
        uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have hInvAlg2 : AlgOfSize2 (G^[5] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y s⁻¹ :=
    AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 2) (j := 5) (by norm_num) le_rfl)
      (hGrowthAux3.arithmetic.inv2 (uniformThetaSelfBound.size _))
  have hyz : ∀ I, AlgOfSize2 (G^[5] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y (uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I = 0
    · rw [h0, div_zero]
      exact AlgOfSize2.mono (le_trans (by omega : 2 ≤ uniformThetaSelfBound.m + 2) ((hG.add_two_le_growth _).trans
        (hG.iterate_growth_le_tower (i := 1) (j := 5) (by norm_num) le_rfl)))
        (alg_of_size_of_eq_zero_or_one _ (Or.inl rfl))
    · exact alg_of_size_div2 hGrowthAux3 _ hFour (hsize hf₀) (hsize (hDet3 I)) h0
  obtain ⟨N, hN, hint⟩ := exists_bounded_integral_minor_power hGrowthAux3.integral2 uniformThetaSelfBound.independentCoordinates
    (G^[5] uniformThetaSelfBound.m) uniformThetaSelfBound.parameterFamily3 (uniformThetaSelfBound.chartGeneratorFamily ω b f₀) hThetaAux20 hThetaSpec12 hcard (Nat.pos_of_ne_zero hn)
    uniformThetaSelfBound.Z.D hK (cotangentRows uniformThetaSelfBound.Z ω) s f₀ hw hsA hs0 hfNe14 (fun I => hsub _ (hDet3 I)) hDetUpdate3 hInvAlg2
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end Vojta

end ArithmeticResults.GeneratedCotangent2
