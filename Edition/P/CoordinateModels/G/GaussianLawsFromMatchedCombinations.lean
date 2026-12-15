/- Reading edition
Shows measures whose nonnegative linear combinations are centered Gaussians are jointly
Gaussian with covariance given by the Gram pairing, yielding product Gaussian laws for
orthogonal families and matched cancellation results.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
import P.CoordinateModels.C.CenteredGaussianLinearCombinations
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra
import P.Auxiliary.F.FiltrationFlatAndJointMoments

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone

theorem gaussian_of_nonneg_combos {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  CenteredGaussianCombinations.gaussian_of_nonneg_combos (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem eq_pi_gaussian {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [CompleteValuedLattice L]

theorem MatchedGenerated.of_eventually_measure_eq {y : Filtration2 L} {v : ℝ≥0} (h : y.extendedGroupLaw = gaussianReal 0 v) : MatchedGenerated y := by
  rw [MatchedGenerated, Filtration2.norm_sq_eq_integral_sq, h, CenteredGaussianCombinations.integral_sq_gaussianReal_zero, Real.toNNReal_coe]
theorem MatchedGenerated.pairSub {y : Filtration2 L} (h : MatchedGenerated y) (h0 : y ≠ 0) (a : ℝ) : y.extendedGroupLaw {a} = 0 := by
  have pos : 0 < norm2 y ^ 2 := pow_pos ((normOf_nonneg y).lt_of_ne' (mt normOf_eq_zero.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem MatchedGenerated.mass2 {y : Filtration2 L} (h : MatchedGenerated y) : mass2 L = 1 := by
  rw [← Filtration2.distribution_univ y, h, probReal_univ]
theorem MatchedGenerated.gaussian_moments_and_box {y : Filtration2 L} (h : MatchedGenerated y) : PrimeCoordinates.HasGaussianMoments y := fun k => by
  rw [h, CenteredGaussianCombinations.gaussianReal_eq_map_mul, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment_eq_doubleFactorial]
  exact ⟨(integrable_pow_gaussianReal _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : MeasureLattice Ω L)

private theorem filtration_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.level2 (∑ j ∈ s, g j) = PrimeCoordinates.coneSum s fun j => C.level2 (g j) := by
  rw [PrimeCoordinates.coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.filtration_zero
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.filtration_add, ih, List.map_cons, List.foldr_cons]

private theorem isProbabilityMeasure_of_mass_one (h : mass2 L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.valCell _ .univ, C.cellUniv]; exact h)

variable {C} {z : Filtration2 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (hUpperRectangle : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include hUpperRectangle hg eg

private theorem joint_law : Filtration2.jointMeasure (C.level2 g) z = μ.map fun q => (g' q.1, q.2) :=
  Filtration2.jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.filtration_step g hg eg]
    exact hUpperRectangle _ _ (hg measurableSet_Ici)

private theorem distribution_smul_add_eq_map (b : ℝ≥0) : (b • z ⊞₂ C.level2 g).extendedGroupLaw = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := Filtration2.jointMeasure_scale 1 b (C.level2 g) z
  rw [Filtration2.scale_one, ← Filtration2.smul_eq_actOn, joint_law hUpperRectangle hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [box_comm, Filtration2.distribution_box, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section RepresentsPoint
variable {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → Filtration2 L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.level2 (f j) = x j)
include hf hx

private theorem exists_lp_combination (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.level2 g = PrimeCoordinates.coneSum Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [filtration_sum, C.filtration_smul, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem integral_mul_eq_gram (j k : J) : ∫ q, q j * q k ∂C.ν = pairing2 (x j) (x k) := by
  rw [← hx, ← hx, Filtration2.inner_eq_integral_mul, C.joint_law, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end RepresentsPoint

theorem exists_joint_gaussian {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → Filtration2 L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.level2 (f j) = x j) {z : Filtration2 L} (hz : ∀ a, C.IsCellSplit (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), MatchedGenerated (b • z ⊞₂ PrimeCoordinates.coneSum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * pairing2 (x j) (x k) + 2 * b * ∑ j, c j * pairing2 (x j) z + b ^ 2 * norm2 z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, hUpperRectangle, -⟩ := C.exists_coupling hz
  have hMuProbability : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).mass2, ← Filtration2.distribution_univ z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, hMuProbability, fst, hUpperRectangle, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hXMeasurable : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, level2⟩ := exists_lp_combination C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [MatchedGenerated, ← level2, distribution_smul_add_eq_map hUpperRectangle (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have hFirstMomentsGram : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = pairing2 (x j) (x k) := fun j k => by
    rw [← integral_mul_eq_gram C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = pairing2 (x j) z := fun j => by
    rw [← hx, Filtration2.inner_eq_integral_mul, joint_law hUpperRectangle (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have hMixedMomentGram : ∀ j, ∫ q, q.2 * q.1 j ∂μ = pairing2 (x j) z := fun j => by simpa only [mul_comm] using xz j
  have hSecondMomentNormSq : ∫ q, q.2 * q.2 ∂μ = norm2 z ^ 2 := by
    rw [Filtration2.norm_sq_eq_integral_sq, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := CenteredGaussianCombinations.gaussian_of_nonneg_combos hXMeasurable cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, hFirstMomentsGram, xz, hMixedMomentGram, hSecondMomentNormSq, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem law_eq_pi_gaussian {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → Filtration2 L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.level2 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, MatchedGenerated (PrimeCoordinates.coneSum Finset.univ fun j => a j • x j))
    (trace_zero_on_real_span : ∀ j k, j ≠ k → pairing2 (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (norm2 (x j) ^ 2).toNNReal := by
  have := isProbabilityMeasure_of_mass_one C (h 0).mass2
  refine eq_pi_gaussian _ _ fun c => (gaussian_of_nonneg_combos C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, level2⟩ := exists_lp_combination C hf hx a
    have normal := h a
    rw [MatchedGenerated, ← level2, C.law_eq_map, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * pairing2 (x j) (x k) = c j ^ 2 * norm2 (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [trace_zero_on_real_span j k hk.symm, mul_zero],
        inner_self, ← sq]
    simp only [integral_mul_eq_gram C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem matched_of_cancel {V V' z : Filtration2 L} (o : Filtration2.IsOpposite V V') (k : Filtration2.CancelsOnSteps V V' z)
    (h : ∀ a b : ℝ≥0, MatchedGenerated (a • z ⊞₂ b • V)) (c : ℝ≥0) : MatchedGenerated (z ⊞₂ c • V') := by
  have comm : Filtration2.CompatibleOppositePairs (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.compatible_left, o.compatible_right⟩⟩
  obtain ⟨C, coord, hCoord⟩ := comm.exists_cellDecomposition
  obtain ⟨f, hCoordinate, level2, hCoordinateAux⟩ := Filtration2.exists_lp_coordinate_of_cells C coord ()
  obtain ⟨μ, _, -, hUpperRectangle, law⟩ := exists_joint_gaussian C (x := fun _ => V) (f := fun _ => f) (fun _ => hCoordinate) (fun _ => level2)
    (fun a => hCoord _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hCoordinate] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := distribution_smul_add_eq_map hUpperRectangle (by fun_prop) eg 1
  rw [one_smul, C.filtration_smul, hCoordinateAux] at box
  exact .of_eventually_measure_eq (box.trans (law (fun _ => -c) _))

end AuxiliaryTheory.CoordinateModels
