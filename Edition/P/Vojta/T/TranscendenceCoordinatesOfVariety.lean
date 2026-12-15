/- Reading edition
Proves size bounds always exist for polynomials and rational expressions, then picks
coordinate ratios forming an algebraically independent family that algebraically generates
the field and whose differentials span.
-/

module
public import P.Vojta.E.EffectiveSchemeHeightStatements
public import P.AbelianHeights.D.DifferentialsOfSeparatingBases
public import P.AbelianHeights.D.DifferentialsOfIndependentGenerators
public import P.AbelianHeights.D.DifferentialBasesUnderSeparableExtension

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module MvPolynomial ArithmeticCore.V.Vojta SmoothProjModel

private theorem bounded_mono36 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exists_bounded {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Bounded2 g P :=
  ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs,
    ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩⟩

private def integerPolynomialQuotientField {τ K : Type} [Field K] [CharZero K] (w : τ → K) :
    IntermediateField ℚ K where
  carrier := {x | ∃ a b : MvPolynomial τ ℤ, aeval w b ≠ 0 ∧ aeval w b * x = aeval w a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * b' + a' * b, b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' := by
    intro q
    refine ⟨C q.num, C (q.den : ℤ), ?_, ?_⟩
    · simp
    · have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
      simp only [map_natCast, eq_ratCast, Rat.cast_def, eq_intCast, map_intCast]
      field_simp
  inv_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    by_cases h0 : x = 0
    · subst h0
      exact ⟨0, 1, by simp, by simp⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← hx]
        exact mul_ne_zero hb h0
      · rw [← hx]
        field_simp

theorem exists_quot_of_size_of_adjoin_eq_top {τ K : Type} [Field K] [CharZero K] {w : τ → K}
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (x : K) : ∃ g, QuotOfSize2 g w x := by
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ integerPolynomialQuotientField w := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  obtain ⟨a, b, hb, hab⟩ : x ∈ integerPolynomialQuotientField w := hle (hw ▸ IntermediateField.mem_top)
  obtain ⟨ga, hga⟩ := exists_bounded a
  obtain ⟨gb, hgb⟩ := exists_bounded b
  exact ⟨max ga gb, a, b, bounded_mono36 (le_max_left _ _) hga,
    bounded_mono36 (le_max_right _ _) hgb, hb, hab⟩

theorem cone_even_coord_eq_div2 {k : Type} [Field k] [NumberField k] (V : SmoothProjModel k)
    (θ : 𝓞 k) (i : Fin (V.M + 1)) : V.thetaInterleavedCoords θ (evenCoordIndex i) = V.coord i / V.coord 0 := by
  have h2 : (2 * (i : ℕ)) % 2 = 0 := Nat.mul_mod_right 2 _
  have h3 : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = i := Fin.ext (by simp)
  simp only [SmoothProjModel.thetaInterleavedCoords, interleaveWithTheta, evenCoordIndex, h2, pow_zero, mul_one]
  rw [h3]


private theorem isTranscendenceBasis_comp_bijective {ι ι' F E : Type} [Field F] [Field E]
    [Algebra F E] {x : ι → E} {y : ι' → E} (hx : IsTranscendenceBasis F x)
    (e : ι' → ι) (he : Function.Bijective e) (hy : y = x ∘ e) : IsTranscendenceBasis F y := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  have hr : Set.range y = Set.range x := by rw [hy, he.surjective.range_comp]
  refine ⟨hy ▸ hx.1.comp e he.injective, ?_⟩
  rw [hr]
  exact hx.isAlgebraic

theorem exists_transcendence_coords_spanning (hK : DifferentialRankEqDim) {k : Type} [Field k]
    [NumberField k] (V : SmoothProjModel k) (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) = ⊤) :
    ∃ T : Fin V.dim → Fin (V.M + 1),
      AlgebraicIndependent ℚ (fun l => V.thetaInterleavedCoords θ (evenCoordIndex (T l))) ∧
      (∀ b, ∃ g, AlgOfSize2 g (fun l => V.thetaInterleavedCoords θ (evenCoordIndex (T l))) (V.thetaInterleavedCoords θ b)) ∧
      Submodule.span V.K (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) = ⊤ := by
  set S : Set V.K := Set.range fun i : Fin (V.M + 1) => V.coord i / V.coord 0
  have hgen : IntermediateField.adjoin k S = ⊤ := by
    have hle : IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) ≤
        (IntermediateField.adjoin k S).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      change V.thetaInterleavedCoords θ j ∈ IntermediateField.adjoin k S
      exact mul_mem (IntermediateField.subset_adjoin k S ⟨_, rfl⟩)
        (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    rw [eq_top_iff]
    intro x _
    exact hle (hθ ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k S := hgen ▸ IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k S))
  obtain ⟨t, htS, htBound5⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have htf : t.Finite := (Set.finite_range _).subset htS
  have := htf.fintype
  set g := Fintype.card t
  let e : t ≃ Fin g := Fintype.equivFin t
  let x : Fin g → V.K := fun j => (e.symm j : V.K)
  have hxb : IsTranscendenceBasis k x :=
    isTranscendenceBasis_comp_bijective htBound5 e.symm e.symm.bijective rfl
  have hsep : ArithmeticCore.AbelianHeights2.IsSeparatingTranscendenceBasis k x := by
    refine ⟨hxb, ?_⟩
    have := hxb.isAlgebraic_field
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, homogeneous_eq_span_variable_pow⟩ := ArithmeticCore.AbelianHeights2.deriv_basis_of_separating_basis
      ArithmeticCore.AbelianHeights2.deriv_independent_and_spanning
    ArithmeticCore.AbelianHeights2.deriv_basis_of_separable_extension k V.K g x hsep
  have hg : g = V.dim := by
    have h1 := rank_eq_card_basis (Basis.mk hli homogeneous_eq_span_variable_pow.ge)
    rw [hK k V, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  choose ten_pow_eight_le_T hSizeNonneg2 using fun j => htS (e.symm j).2
  have hy : (fun l => V.thetaInterleavedCoords θ (evenCoordIndex (ten_pow_eight_le_T (Fin.cast hg.symm l)))) =
      x ∘ Fin.cast hg.symm := by
    funext l
    rw [cone_even_coord_eq_div2]
    exact hSizeNonneg2 _
  have hyb : IsTranscendenceBasis k
      (fun l => V.thetaInterleavedCoords θ (evenCoordIndex (ten_pow_eight_le_T (Fin.cast hg.symm l)))) :=
    isTranscendenceBasis_comp_bijective hxb _ (finCongr hg.symm).bijective hy
  have hQAux24 := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hyb
  refine ⟨fun l => ten_pow_eight_le_T (Fin.cast hg.symm l), hQAux24.1, ?_, ?_⟩
  · intro b
    have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin V.dim) => o.elim (V.thetaInterleavedCoords θ b)
        (fun l => V.thetaInterleavedCoords θ (evenCoordIndex (ten_pow_eight_le_T (Fin.cast hg.symm l))))) := by
      intro h
      have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
      exact (AlgebraicIndependent.option_iff.1 (h.extendScalars ℚ)).2
        (hQAux24.isAlgebraic.isAlgebraic _)
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨H, hHNonneg, hNonzero16⟩ := hnot
    obtain ⟨g', hg'⟩ := exists_bounded H
    exact ⟨g', H, hNonzero16, hg', hHNonneg⟩
  · have hr : (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (ten_pow_eight_le_T (Fin.cast hg.symm l)) / V.coord 0)) =
        Set.range fun j => KaehlerDifferential.D k V.K (x j) := by
      rw [← ((finCongr hg.symm).bijective).surjective.range_comp
        (fun j => KaehlerDifferential.D k V.K (x j))]
      congr 1
      funext l
      exact congrArg _ (hSizeNonneg2 _)
    rw [hr]
    exact homogeneous_eq_span_variable_pow

end ArithmeticCore.V.SchemeSetting2
