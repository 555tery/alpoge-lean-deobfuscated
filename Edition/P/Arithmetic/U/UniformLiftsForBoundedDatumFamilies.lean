/- Reading edition
For a family of bounded curve data over a height-controlled ring, constructs uniform monic
equations, pluricanonical numerators, branch setups and derivative relations that
specialize to each member.
-/

module
public import P.Arithmetic.C.ChartFrameBaseChangeIdentities
public import P.Arithmetic.H.HeightControlledPolynomialDescent
public import P.Arithmetic.C.ChartBranchDataFunctoriality

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace BoundedDatumFamily

variable {s : WeightedBasisSetup} {d : ℕ} {Ω : Type} (V : BoundedDatumFamily s d Ω)

theorem isHeightBoundedBasis (o : Ω) : (V.X o).IsHeightBoundedBasis (V.J o) (V.e o) := (V.admissible o).toIsHeightBoundedBasis

theorem exists_uniform_monic_lift : ∃ G : s.σ.Γ → V.coefficientRing[X][Y], (∀ c, (G c).Monic ∧ TotalDegreeLE s.σ.chartDegree2 (G c)) ∧
    ∀ c o, (G c).map (mapRingHom (V.value2 o)) = (V.C o).G c := by
  choose G hG using fun c => exists_uniform_monic_plane_equation (X := V.X) (J := V.J) (e := V.e) (la := V.exists_bounded_coeffs_det_ne_zero c)
    s.σ.two_le V.isHeightBoundedBasis (fun o => ⟨_, (V.C o).localCharts c⟩)
  exact ⟨G, fun c => ⟨(hG c).1, (hG c).2.1⟩,
    fun c o => ((hG c).2.2 o).plane_model.unique2 ((V.C o).localCharts c).plane_model⟩

theorem exists_edge_slope_lower_bound : ∃ t : ∀ o, (V.X o).F, (∀ o, t o ≠ 0) ∧ ∀ c j,
    BoundedSectionFamily V.X V.J V.e (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart) 4 fun o => t o • evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero c) j := by
  obtain ⟨t, ht, hb⟩ := exists_bounded_four_canonical_scaling (la := V.exists_bounded_coeffs_det_ne_zero (s.σ.base 0)) (la' := V.exists_bounded_coeffs_det_ne_zero (s.σ.base 1))
    s.σ.two_le V.isHeightBoundedBasis
    (fun o => ⟨_, _, (V.C o).localCharts _, (V.C o).localCharts _, (V.C o).covers⟩)
  refine ⟨t, ht, fun c j => ⟨fun o => ?_, ?_⟩⟩
  · refine Submodule.smul_mem _ _ ?_
    simp only [evalLinearTriple, evalLinearForm]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ ((V.isHeightBoundedBasis o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have e : (fun o => t o • evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero c) j /
        derivativeWrt (V.X o).F (V.X o).x (chartX (evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart))) ^ 4) =
        ∑ a, ((V.exists_bounded_coeffs_det_ne_zero c j a : ℕ) : ∀ o, (V.X o).K) * fun o => t o • V.e o a /
          derivativeWrt (V.X o).F (V.X o).x (chartX (evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart))) ^ 4 := by
      funext o
      simp only [evalLinearTriple, evalLinearForm, Finset.smul_sum, Finset.sum_div, Finset.sum_apply, Pi.mul_apply,
        Pi.natCast_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_smul_comm, mul_div_assoc]
    rw [e]
    exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hb a).bounded

theorem exists_uniform_pluricanonical_numerator {G : s.σ.Γ → V.coefficientRing[X][Y]} (hG : ∀ c o, (G c).map (mapRingHom (V.value2 o)) = (V.C o).G c)
    {k : ℕ} (hk : 0 < k) {w : ∀ o, (V.X o).K} (hw : BoundedSectionFamily V.X V.J V.e (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart) k w) :
    ∃ N : V.coefficientRing[X][Y], TotalDegreeLE (k * s.σ.chartDegree2 ^ 2) N ∧ ∀ o,
      (V.X o).PluricanonicalNumerator ((V.C o).chartX3 s.σ.baseChart) ((V.C o).chartY3 s.σ.baseChart) ((V.C o).G s.σ.baseChart)
        k (w o) (N.map (mapRingHom (V.value2 o))) := by
  obtain ⟨N, -, hN, hN'⟩ := hw.exists_numerator_of_change_of_chart s.σ.two_le V.isHeightBoundedBasis (fun o => ⟨_, (V.C o).localCharts _⟩)
    (G' := G s.σ.baseChart) (fun o => by rw [hG]; exact (V.C o).localCharts _) hk
  refine ⟨N, hN, fun o => ?_⟩
  have := hN' o
  rwa [hG] at this

theorem branchSetup_of_uniform_lifts {π : V.coefficientRing[X]} (hπ : ∀ o, π.map (V.value2 o) = (V.C o).π) {a : Fin s.β.r → V.coefficientRing}
    (ha : ∀ o i, V.value2 o (a i) = (V.C o).a i) :
    BranchSetup.IsFibrewiseUnramifiedOffBranch (fun o => (algebraMap (V.X o).F (V.X o).closure2).comp (V.value2 o))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).chartX3 s.σ.baseChart)) π a := by
  intro o
  have hRealization : aeval (algebraMap (V.X o).K (V.X o).L ((V.C o).chartX3 s.σ.baseChart))
      (π.map ((algebraMap (V.X o).F (V.X o).closure2).comp (V.value2 o))) =
      algebraMap (V.X o).K (V.X o).L (aeval ((V.C o).chartX3 s.σ.baseChart) (V.C o).π) := by
    rw [← Polynomial.map_map, hπ, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hai : ∀ i, ((algebraMap (V.X o).F (V.X o).closure2).comp (V.value2 o)) (a i) =
      algebraMap (V.X o).F (V.X o).closure2 ((V.C o).a i) := fun i => by rw [RingHom.comp_apply, ha]
  refine ⟨fun i j hij => (V.C o).injective ((algebraMap (V.X o).F (V.X o).closure2).injective (by
    simpa only [hai] using hij)), fun P hP hNonzero => ?_⟩
  rw [hRealization] at hNonzero ⊢
  exact (V.C o).branch _ rfl P hP fun i => by rw [← hai]; exact hNonzero i

theorem exists_derivative_inverse_relation (b : ChartBranchData s V.coefficientRing)
    (hG : ∀ c o, (b.equation2 c).map (mapRingHom (V.value2 o)) = (V.C o).G c)
    (hπ : ∀ o, (BranchSetup.branchPolynomial b.branch).map (V.value2 o) = (V.C o).π)
    (hSumBound : BranchSetup.BranchParameterConditions b.branch b.core) (η : s.LineIndex) :
    ∃ (U : V.coefficientRing[X][Y]) (D : V.coefficientRing[X]), (∀ o, D.map (V.value2 o) ≠ 0) ∧ b.equation2 (s.lineChart η) ∣
      U * (derivative (b.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * Polynomial.C (derivative (b.linePolynomial2 η))) -
        Polynomial.C (D.comp (b.coordPoly3 η)) := by
  have hρ : b.lineScale η * b.inverseOffset η = 1 := by
    rcases η with c | v
    · simp [ChartBranchData.lineScale, ChartBranchData.inverseOffset]
    · exact hSumBound.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.chartDegree2 := lt_of_lt_of_le (by norm_num) s.σ.eight_le_chartDegree
  refine heightControlledRing.exists_coordinate_denominator2 (x := fun o => (V.C o).chartX3 (s.lineChart η))
    (y := fun o => (V.C o).chartY3 (s.lineChart η)) hn (s.line_degree_pos η) (b.equation_monic_of_degree _)
    (fun o => by rw [hG]; exact ((V.C o).localCharts _).plane_model) (b.restrict_to_line_monic_of_degree η) hρ _ fun o => ?_
  have hP := ((V.C o).localCharts (s.lineChart η)).ne_zero_of_ne_zero.2.1
  rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hG, map_mul, map_pow, Polynomial.map_C,
    aevalAeval_C]
  refine mul_ne_zero (pow_ne_zero _ hP) ?_
  rcases η with c | v
  · simp [ChartBranchData.linePolynomial2]
  · have hLineMapEq : (b.linePolynomial2 (.inr v)).map (V.value2 o) = (V.C o).π := hπ o
    rw [coe_mapRingHom, ← derivative_map, hLineMapEq]
    intro h0
    have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
      (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
    have hD : derivative (V.C o).π = 0 :=
      transcendental_iff.1 ((V.C o).shifted_weierstrass_x_transcendental s.σ.baseChart) _ h0
    have := derivative_eq_zero.1 hD
    have := s.β.d_pos
    omega

end BoundedDatumFamily

end ArithmeticCore.FrobeniusProjectiveFiltration
