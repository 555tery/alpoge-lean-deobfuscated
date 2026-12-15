/- Reading edition
Defines a Shafarevich-type bound for genus g ≥ 2 curves with good reduction outside S,
then reduces it to uniform geometric data by base changing each curve to the algebraic
closure.
-/

import P.Arithmetic.E.EffectivePlaneModelBounds
import P.Curves.C.CurveArithmeticDependencyAssembly

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 FrobeniusProjectiveFiltration coordinateData.V Module NumberField IsDedekindDomain IntermediateField Filter

def SmallModel2 (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.genus2 → C.IsGoodOutside2 S →
    HasPlaneModel2 F C.field (8 * C.genus2 - 8) (A (C.genus2 + finrank ℚ F) * conductorSize2 F S)

theorem function_field_of_has_genus {k L : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} (h : HasRiemannRochGenus k L g) : hasGraphSizeBound k L :=
  ⟨h.1.imp fun φ hφ => ⟨(h.2 φ hφ).1, (h.2 φ hφ).2.1⟩⟩

theorem genus_eq_of_has_genus (hTranscRank : IntegralClosureChartProperties) {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {g : ℕ}
    (h : HasRiemannRochGenus k L g) : coordinateData.V.genus2 k L = g := by
  have := function_field_of_has_genus h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨tr, fin, ev⟩ := h.2 φ hφ
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := L)
  obtain ⟨m, hm, hundred_le_lam⟩ := (ev.and (eventually_ge_atTop N.toNat)).exists
  have ne : φ ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have deg : (m • (principalDivisorOfFunction k φ)⁻).degree = (m * finrank k⟮φ⟯ L : ℕ) := by simp [degree_pole_divisor_eq_finrank tr]
  have key (P : Place2 k L) (f : L) : P.1.valuationSubring.valuation f ≤ max 1 (P.1.valuationSubring.valuation φ) ^ m ↔
      P.1 f ≤ WithZero.exp ((m • (principalDivisorOfFunction k φ)⁻) P) := by
    have e := Valuation.isEquiv_valuation_valuationSubring P.1
    have d : (principalDivisorOfFunction k φ)⁻ P = max (-P.ord2 φ) 0 := by simp [negPart_def, principal_divisor_apply]
    rw [Finsupp.smul_apply, d]
    rcases le_total 0 (P.ord2 φ) with o | o
    · rw [max_eq_left (e.le_one_iff_le_one.1 ((P.order_nonneg_iff_valuation_le_one2 φ).1 o)), max_eq_right (neg_nonpos.2 o), one_pow,
        ← e.le_one_iff_le_one, smul_zero, WithZero.exp_zero]
    · have : 1 ≤ P.1 φ := by rw [P.v_eq_sum_V ne, ← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonneg.2 o
      rw [max_eq_right (e.one_le_iff_one_le.1 this), max_eq_left (neg_nonneg.2 o), ← map_pow, ← e, map_pow, P.v_eq_sum_V ne,
        WithZero.exp_nsmul]
  have eq : polePowerSpace k φ m = combinedStageValue (m • (principalDivisorOfFunction k φ)⁻) := by
    ext f
    rw [(hTranscRank k L ⟨φ, tr, fin⟩ φ tr).2.2.2.1, mem_riemann_roch_iff_valuation_le]
    refine ⟨fun a P => (key P f).1 (a _ fun c => (P.order_nonneg_iff_valuation_le_one2 _).1 (P.order_algebraMap c).ge), fun a W hW => ?_⟩
    by_cases top : W = ⊤
    · exact ((W.valuation_le_one_iff f).2 (top ▸ trivial)).trans (one_le_pow₀ (le_max_left _ _))
    obtain ⟨P, hP⟩ := exists_place_of_valuation_subring W top hW
    obtain rfl : W = P.1.valuationSubring := by ext; exact hP _
    exact (key P f).2 (a P)
  have pos : 0 < finrank k⟮φ⟯ L := finrank_pos
  have := hN (m • (principalDivisorOfFunction k φ)⁻) (by rw [deg]; have := Nat.le_mul_of_pos_right m pos; omega)
  rw [deg, divisorSpaceDimension, ← eq] at this
  omega

theorem ExplicitBoundsAndTwoVarietyInputs.exists_geometric_base_change (T : ExplicitBoundsAndTwoVarietyInputs) {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra C.field L) (_ : Algebra (AlgebraicClosure F) L) (_ : Algebra F L) (_ : IsScalarTower F C.field L)
    (_ : IsScalarTower F (AlgebraicClosure F) L), Algebra.IsPushout F C.field (AlgebraicClosure F) L ∧
      hasGraphSizeBound (AlgebraicClosure F) L ∧ coordinateData.V.genus2 (AlgebraicClosure F) L = C.genus2 ∧ ∀ l : HeightOneSpectrum (𝓞 F),
        C.HasGoodReduction2 (l.valuation F).valuationSubring → HasGoodFrobeniusReduction C.field (AlgebraicClosure F) L l := by
  obtain ⟨fn, -, gen, -⟩ := T.curveFieldComparison F C
  obtain ⟨L, _, _, _, _, _, _, top⟩ := T.commonExt F C.field (AlgebraicClosure F)
  have up := T.lift10 F C.field _ L fn inferInstance top _ gen
  refine ⟨L, _, _, _, _, ‹_›, ‹_›, (T.familyData F C.field _ L fn inferInstance top).1, function_field_of_has_genus up,
    genus_eq_of_has_genus T.standard up, fun l good => ?_⟩
  obtain ⟨hFirstCoord2, ExtendedLabel, _, _, _, _, W, ρ, τ, x, jet_block_map_eq_top, hMuSurj, const, base, low, ⟨y, hy⟩, tr, deg, span⟩ :=
    T.descend3 F C.field _ L _ _ top gen ((T.genus_input F C _ _ (T.orderValuationSubring F l)).1 good)
  let R : FrobeniusPointReduction (AlgebraicClosure F) L hFirstCoord2 ExtendedLabel := ⟨W, ρ, τ, jet_block_map_eq_top, (T.jetLift L ExtendedLabel W ρ ⊤ jet_block_map_eq_top).1, hMuSurj, const⟩
  have res (f : W) : R.residueMap8 f = ρ f := FrobeniusPointReduction.reduce_coe (R := R) f
  refine ⟨hFirstCoord2, ExtendedLabel, _, _, _, ‹_›, function_field_of_has_genus low, R, fun a => (base a).trans (T.orderValuationSubring F l a).symm,
    ⟨y, hy ▸ ⟨x.2, (res x).symm ▸ tr, (res x).symm ▸ deg⟩⟩,
    (genus_eq_of_has_genus T.standard up).trans (genus_eq_of_has_genus T.standard low).symm, top_unique (span.ge.trans ?_)⟩
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  exact ⟨a, (congrArg R.residueMap8 ha).trans (res f)⟩

theorem shafarevich_bound_of_uniform (T : ExplicitBoundsAndTwoVarietyInputs) {A : ℕ → ℕ} (h : ∀ g d, 2 ≤ g → PlaneHeightBoundForGenusDegree g d (A (g + d))) : SmallModel2 A := by
  intro F _ _ C S two good
  obtain ⟨L, _, _, _, _, _, _, push, fn, gen, red⟩ := T.exists_geometric_base_change C
  exact h _ _ two F rfl _ L push fn gen S fun l hl => red l (good l hl)

theorem companion_bound_of_input (T : ExplicitBoundsAndTwoVarietyInputs) (h : FinitePlaneModelList) : ShafarevichFiniteness := by
  intro F _ _ S g two
  obtain ⟨B, hB⟩ := h F g S two
  obtain ⟨n, C, -, hC⟩ := T.classes F B fun G => FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G.1})
  refine ⟨n, C, fun C' gen good => ?_⟩
  obtain ⟨L, _, _, _, _, _, _, push, fn, target2, red⟩ := T.exists_geometric_base_change C'
  obtain ⟨G, mem, -, e⟩ := hB _ L push fn (target2.trans gen) fun l hl => red l (good l hl)
  exact hC C' ⟨G, mem⟩ e

end ArithmeticCore.SmoothCurveData
