/- Reading edition
Constructs a reduced basis family extending any bounded datum family under the chart tree
hypotheses and establishes monotonicity of the integral basis bound.
-/

module
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.C.ChartFrameDegreeAndLocalBounds
public import P.Arithmetic.H.HeightControlledEquationTraceTables
public import P.Arithmetic.B.BoundedFamilyChartRingClosure
public import P.Arithmetic.R.ReducedBasisAssembly

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

private theorem IsReducedBasis.mono_bound {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : IsReducedBasis E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    IsReducedBasis E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  abs_le_inv_diag_add v c a := (h.abs_le_inv_diag_add v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem BoundedDatumFamily.exists_reduced_basis_family (hT : ChartTreeHypotheses) (V : BoundedDatumFamily s d Ω) :
    ∃ W : ReducedBasisFamily hT s d Ω, W.toBoundedDatumFamily = V := by
  classical
  have hg := s.σ.two_le
  have hcov : ∀ o, ∃ G G', (V.X o).IsFourCanonicalChart (V.e o) (V.exists_bounded_coeffs_det_ne_zero (s.σ.base 0)) G ∧
      (V.X o).IsFourCanonicalChart (V.e o) (V.exists_bounded_coeffs_det_ne_zero (s.σ.base 1)) G' ∧
      (V.X o).IsChartPairCover (V.e o) (V.exists_bounded_coeffs_det_ne_zero (s.σ.base 0)) (V.exists_bounded_coeffs_det_ne_zero (s.σ.base 1)) G G' := fun o =>
    ⟨_, _, (V.C o).localCharts _, (V.C o).localCharts _, (V.C o).covers⟩
  have hdisc : ∀ o, (1 : ℝ) ≤ ((discr (V.X o).F).natAbs : ℝ) := fun o => by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have hlog : ∀ o, Real.log ((discr (V.X o).F).natAbs : ℝ) ≤ 1 * max 1 (V.J o) := fun o => by
    have h1 := (V.X o).log_discriminant_le_size
    have h2 := V.size_le o
    simp only [ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant] at h1
    rw [Nat.cast_natAbs, one_mul]
    push_cast
    linarith [le_max_right 1 (V.J o)]
  have key : ∀ k : PluricanonicalIndex s.σ.g, ∃ (c : ℕ) (f : ∀ o, Fin (weightSpaceDimension s.σ.g k.1) → (V.X o).K)
      (lam : Ω → Fin (weightSpaceDimension s.σ.g k.1) → ℝ) (C : ℝ),
        (∀ a, BoundedSectionFamily V.X V.J V.e (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart) k.1 fun o => f o a) ∧ ∀ o,
        IsReducedBasis ((V.X o).indexedComponent k.1) (((V.C o).selectedLineFrames hT).levelLattice ((V.X o).indexedComponent k.1) k.1)
          (((V.C o).selectedLineFrames hT).norm s.nodeErrorBound k.1) (c * ((discr (V.X o).F).natAbs : ℝ) ^ c) (f o) (lam o) ∧
        ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * V.J o := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    obtain ⟨b, hb, hbo⟩ := exists_bounded_section_basis hg V.weight_four_span_and_bound hcov (k := k.1) (by omega)
    obtain ⟨c, hc⟩ := FrameSystem.exists_uniform_reduced_lattice_bases (weightSpaceDimension s.σ.g k.1) d
    have hNormComparison : s.σ.chartDegree2 * s.β.d * (k.1 * s.degreeSquaredAddRank) ≤ s.nodeErrorBound := by
      have hk' : k.1 ≤ 8 * s.σ.chartDegree2 + 2 := by
        unfold RectangleRepresentation.chartDegree2
        omega
      have hF : 0 < Fintype.card (ExtendedBasisIndex s.σ.g) := Fintype.card_pos
      unfold WeightedBasisSetup.nodeErrorBound WeightedBasisSetup.traceExponentCount
      calc s.σ.chartDegree2 * s.β.d * (k.1 * s.degreeSquaredAddRank)
          ≤ (s.σ.chartDegree2 * s.β.d + 1) * ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
        _ ≤ Fintype.card (ExtendedBasisIndex s.σ.g) * (s.σ.chartDegree2 * s.β.d + 1) *
            ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ hF
    obtain ⟨f, lam, P, -, C, -, h⟩ := hc s.LineIndex _ _ s.nodeErrorBound k.1 Ω (fun o => (V.X o).F)
      (fun o => (V.X o).K) V.J (fun o => (V.C o).selectedLineFrames hT) (fun o => (V.X o).indexedComponent k.1) (fun o a => b a o) 1 hNormComparison
      (fun o => (V.X o).finrank_eq) hlog (fun o => (V.C o).pluricanonical_frame_bounds hT k.1) (fun o => (hbo o).1)
      (fun o => (hbo o).2) fun c₀ γ _ i => V.trace_prod_triv_coeff_mem hT c₀ hb γ i
    refine ⟨c, f, lam, C, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨(h o).1, fun a => ?_⟩⟩
    · rw [← (h o).1.span_eq]
      exact Submodule.subset_span ⟨a, rfl⟩
    · convert sum_mem fun i (_ : i ∈ Finset.univ) => rationalFamilyRing.smul_mem3 (P a i) (hb i).bounded using 1
      funext o
      rw [(h o).2.1 a, Finset.sum_div]
      simp [Finset.sum_apply, smul_div_assoc]
    · obtain ⟨h1, h2⟩ := (h o).2.2 a
      exact ⟨h1, by rwa [max_eq_right (V.one_le_bound3 o)] at h2⟩
  choose c f lam C hBounded3 hAux using key
  refine ⟨{ toBoundedDatumFamily := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            transferCost := ∑ k, c k
            patchState := ∑ k, |C k|
            reduced := fun o k => ?_
            bounded := fun i => hBounded3 i.1 i.2
            coeffMem2 := fun o i => ((hAux i.1 o).2 i.2).1
            valuePos := fun o i => ?_ }, rfl⟩
  · have hle : c k ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine (hAux k o).1.mono_bound ?_ fun v x => FrameSystem.norm_nonneg2 x
    exact mul_le_mul (by exact_mod_cast hle) (pow_le_pow_right₀ (hdisc o) hle) (by positivity) (by positivity)
  · have hC : C i.1 ≤ ∑ k, |C k| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i.1))
    exact ((hAux i.1 o).2 i.2).2.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (V.one_le_bound3 o)))

end ArithmeticCore.FrobeniusProjectiveFiltration
