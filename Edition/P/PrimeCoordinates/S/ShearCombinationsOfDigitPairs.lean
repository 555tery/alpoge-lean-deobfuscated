/- Reading edition
Defines shear matrices over projective points of the prime field and the induced
combinations of paired random variables, proving they preserve digits and nondegeneracy,
and computing fibre interpolation norms and fixedness.
-/

module

public import P.PrimeCoordinates.C.ControlledApproximationOfWeightedDigitSums
public import P.PrimeCoordinates.P.PrimeFieldFibreInterpolation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

section SaturatedFiltration
variable (D : WeightedSupportSystem W) {e e' : SampleDomain → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem nondegenerate_tripleForm (ι : ℕ ↪ ℕ) {d : CoordSpace p} (hd : d ≠ 0) : Uniform2 (tripleForm p ι d) :=
  (nondegenerate_family_iff.1 (nondegenerate_of_linearIndependent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem isInvariant2 (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : GloballyFixed u) : (D.B ι).isCancelledAll u := by
  refine (D.B ι).cancelled_of_gram_nonneg (fun d hd => ?_) fun φ hφ => ?_
  · have exists_uniform_multiplier_of_lifts := nondegenerate_tripleForm ι hd
    rw [D.link ι 1 d (isAdmissibleWeight.const 1) hd, D.one _ exists_uniform_multiplier_of_lifts, inner_comm,
      (polar_partitionElement exists_uniform_multiplier_of_lifts.1).gram_eq_zero_of_finite_support ((partitionElement_fixedByStabilizer exists_uniform_multiplier_of_lifts.1).finitely_supported exists_uniform_multiplier_of_lifts.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (initialHyperplaneForms ι i φ) (initialCoordSet p ι i : Set CoordSlot) := fun _ _ e =>
      funext fun d => linear_form_dependsOn_initial ι d.2.1 e
    let B := SignedDigitExpansion.copySupport (initialCoordSet p ι i)
    have on : B.On2 (partitionValue W (initialHyperplaneForms ι i φ)) := (partitionElement_fixedByStabilizer ⟨_, dep⟩).on (dependsOn_iff_kerOn.1 dep)
    have neg : B.neg2 W = indexElement W (initialCoordSet p ι i) := one_smul _ _
    have outputNode := (polar_box_smul_opposites B.of_equiv2 ⟨B.outputNode.1, B.on_top.1.finitely_supported⟩ ⟨B.outputNode.2, B.on_top.2.finitely_supported⟩ (polar_partitionElement ⟨_, dep⟩)
      (SignedDigitExpansion.cancelsOnSteps_of_on on) 1).2
    rw [one_smul] at outputNode
    rw [D.firstH ι φ i hi hφ.1, ← neg, inner_comm, outputNode.gram_eq_zero_of_finite_support ((on_closed_subcone B).1.box _ on _ B.on_top.2).finitely_supported hu]

omit [W.IsDense] in
private theorem linearIndependent_basis_pair :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : CoordSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem exists_renaming_transport (he : Uniform2 (pair2 e e')) : ∃ (g : RenamingGroup) (B : TransportedFamily p W.M), B.m = D.m ∧
    (∀ u, GloballyFixed u → B.isCancelledAll u) ∧ ∀ γ, isAdmissibleWeight p γ → ∀ C s, fibreInterp p C (fun v => D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v)) s =
      g • fibreInterp p C (fun v => B.F γ (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : Uniform2 (pair2 (coord2 p 0) (coord2 p 1)) := nondegenerate_fin_two_iff_pair.1 (by
    convert nondegenerate_coord_family (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : rename2 g (coord2 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : rename2 g (coord2 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.sizeEq ι, fun u => isInvariant2 D ι, fun γ hγ C s => ?_⟩
  rw [smul_projective_op]
  refine projective_op_congr (fun v _ => ?_) s
  have line : tripleForm p ι (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = projectiveForm (coord2 p 0) (coord2 p 1) v := by
    cases v with
    | infty => exact linear_form_single_one ι 1
    | coe s => simp only [pencilLine, projectiveForm, linear_form_add, linear_form_smul, linear_form_single_one, ZMod.natCast_zmod_val]; rfl
  have ne : pencilLine p (Finsupp.single 0 1 : CoordSpace p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [pencilLine]
    | coe s => exact fun h => by simpa [pencilLine] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (nondegenerate_pair_iff.1 (nondegenerate_shear hc v).1).1]
  cases v <;> rfl

variable (he : Uniform2 (pair2 e e')) (hγ : isAdmissibleWeight p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem norm_sq_fibreInterp : norm2 (fibreInterp p C (fun v => D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v)) s) ^ 2 =
    ∫ μ, (exists_projective_norm_integrand C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := exists_renaming_transport D he
  rw [h γ hγ, ← inner_self, inner_smul_smul2, inner_self, (exists_projective_norm_integrand C).choose_spec.2.2 _ B _ _ linearIndependent_basis_pair γ hγ, hm]
theorem fibreInterp_add_disjoint (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    fibreInterp p C (fun v => D.fibre_interp_indicator_eq_box_add (γ + γ') (projectiveForm e e' v)) s =
      fibreInterp p C (fun v => D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v)) s ⊞₂ fibreInterp p C (fun v => D.fibre_interp_indicator_eq_box_add γ' (projectiveForm e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := exists_renaming_transport D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.projective_add_disjoint_weights linearIndependent_basis_pair hγ hγ' h0, smul_box2]
theorem fibreInterp_fixed_polar : InFixedPolar (fibreInterp p C (fun v => D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v)) s) := by
  classical
  obtain ⟨g, B, -, hB, h⟩ := exists_renaming_transport D he
  rw [h γ hγ]
  refine InFixedPolar.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [fibre_interp_empty, inner_zero_left2]
  have := (B.projective_box_split_orthogonal linearIndependent_basis_pair hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [hB u hu, B.isFibreClosedCone_cancelled.cone.zero]) s).2
  rw [fibre_interp_eq_of_zero_elsewhere ha fun v _ hNe => ite_eq_right hNe, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem weightedSupport_fixed (v : OnePoint (ZMod p)) : Invariant2 (pair2 e e') (D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v)) :=
  ((D.eqv γ hγ).perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_shear he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((nondegenerate_shear he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem fibreInterp_fixed : Invariant2 (pair2 e e') (fibreInterp p C (fun v => D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' v)) s) :=
  (stabilizer_fixed_closed_projective_op _).fib C _ s fun v _ => weightedSupport_fixed D he hγ v
theorem weightedSupport_pair_box : D.fibre_interp_indicator_eq_box_add γ (projectiveForm e e' s) ⊞₂ D.fibre_interp_indicator_eq_box_add γ (projectiveCompanion e e' s) = D.fibre_interp_indicator_eq_box_add γ e ⊞₂ D.fibre_interp_indicator_eq_box_add γ e' := by
  cases s with
  | infty => exact box_comm _ _
  | coe s =>
    simpa only [projectiveForm, projectiveCompanion, nsmul_eq_mul] using
      Le.shift_nsmul (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end SaturatedFiltration

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem DigitFlatSubcone.digitFlat_mem_pair {D : WeightedSupportSystem W} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : DigitFlatSubcone D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) : PrimeCoordinates.weightedDigitConeSum D n γ E₁ ∈ 𝒦 ∧ PrimeCoordinates.weightedDigitConeSum D n γ E₂ ∈ 𝒦 :=
  ⟨h.weightedDigitConeSum hγ 0, h.weightedDigitConeSum hγ 1⟩
def shearMatrix2 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def shearCombination (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : SampleDomain → ZMod (p ^ n) :=
  digitwiseLinearCombination (shearMatrix2 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem shearMatrix_isUnit (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (shearMatrix2 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [shearMatrix2]
omit [Fact p.Prime] in
theorem shearMatrix_rows {R : Type} [CommRing R] (E₁ E₂ : SampleDomain → R) (s : OnePoint (ZMod p)) :
    ratio_scalar_descends (shearMatrix2 R s 0) ![E₁, E₂] = projectiveForm E₁ E₂ s ∧ ratio_scalar_descends (shearMatrix2 R s 1) ![E₁, E₂] = projectiveCompanion E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [ratio_scalar_descends, shearMatrix2, projectiveForm, projectiveCompanion]

variable (E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem digit_shear_comm (i : ℕ) (α : Fin 2) :
    digitLinearCombination i (shearMatrix2 _ s α) ![E₁, E₂] = ratio_scalar_descends (shearMatrix2 _ s α) ![slotCompression p i ∘ E₁, slotCompression p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, digitLinearCombination, ratio_scalar_descends, shearMatrix2, digit_zero_eq_castHom]
theorem digit_shearCombination {i : ℕ} (hi : i < n + 1) :
    slotCompression p i ∘ shearCombination E₁ E₂ s = projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) s := by
  rw [shearCombination, digit_digitwiseLinearCombination _ _ hi, digit_shear_comm, (shearMatrix_rows _ _ s).1]
omit [Fact p.Prime] in
theorem digit_projectiveCompanion (i : ℕ) : slotCompression p i ∘ projectiveCompanion E₁ E₂ s = projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) s := by
  cases s <;> rfl
private theorem shear_rows_eq :
    (fun α => digitwiseLinearCombination (shearMatrix2 _ s α) ![E₁, E₂]) = ![shearCombination E₁ E₂ s, projectiveCompanion E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (digits_bijective _).1 (funext fun i => ?_)⟩)
  have := digit_digitwiseLinearCombination (shearMatrix2 _ s 1) ![E₁, E₂] i.2
  rw [digit_shear_comm, (shearMatrix_rows _ _ s).2, ← digit_projectiveCompanion] at this
  exact congrFun this ω
theorem shear_preserves_digits : SameResiduePartitions ![E₁, E₂] ![shearCombination E₁ E₂ s, projectiveCompanion E₁ E₂ s] :=
  shear_rows_eq E₁ E₂ s ▸ same_residue_partitions_digitwise _ (shearMatrix_isUnit _ s)

variable {E₁ E₂} {D : WeightedSupportSystem W} (hE : Uniform2 (pair2 E₁ E₂))
include hE
theorem nondegenerate_shear_pair : Uniform2 (pair2 (shearCombination E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) :=
  nondegenerate_fin_two_iff_pair.1 ((shear_preserves_digits E₁ E₂ s).exists_uniform_multiplier_of_lifts (nondegenerate_fin_two_iff_pair.2 hE))
theorem nondegenerate_digit_pair {i : ℕ} (hi : i < n + 1) : Uniform2 (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := nondegenerate_pair_iff.1 hE
  exact nondegenerate_pair_iff.2 ⟨h₁.comp (balanced_digit hi), h₂.comp (balanced_digit hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem controlled_box_shear (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
    {x y : W.M.F} (hx : Invariant2 (projectiveForm E₁ E₂ s) x) (hy : Invariant2 (projectiveCompanion E₁ E₂ s) y)
    (hxPolar : ControlledApprox (prefixPartitionSum W _ (projectiveForm E₁ E₂ s)) x (weightedDigitConeSum D _ γ (projectiveForm E₁ E₂ s)))
    (ny : ControlledApprox (prefixPartitionSum W _ (projectiveCompanion E₁ E₂ s)) y (weightedDigitConeSum D _ γ' (projectiveCompanion E₁ E₂ s))) :
    ControlledApprox (familyPrefixPartitionSum W _ ![E₁, E₂]) (x ⊞₂ y) (weightedDigitConeSum D _ γ (shearCombination E₁ E₂ s) ⊞₂ weightedDigitConeSum D _ γ' (projectiveCompanion E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := shearMatrix_rows E₁ E₂ s
  have := controlled_approx_combined_digit_sums (D := D) (nondegenerate_fin_two_iff_pair.2 hE) (shearMatrix_isUnit _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ hxPolar, l₁ ▸ ny⟩) hp
  rwa [cone_sum_fin_two, cone_sum_fin_two, congrFun (shear_rows_eq E₁ E₂ s) 1] at this
theorem digitSum_shear_box {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, isAdmissibleWeight p (δ i)) :
    weightedDigitConeSum D _ δ (shearCombination E₁ E₂ s) ⊞₂ weightedDigitConeSum D _ δ (projectiveCompanion E₁ E₂ s) = weightedDigitConeSum D _ δ E₁ ⊞₂ weightedDigitConeSum D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : SampleDomain → ZMod (p ^ (n + 1))}, Uniform2 (pair2 L₁ L₂) → weightedDigitConeSum D _ δ L₁ ⊞₂ weightedDigitConeSum D _ δ L₂ =
      coneSum (Finset.range (n + 1)) fun i => D.fibre_interp_indicator_eq_box_add (δ i) (slotCompression p i ∘ L₁) ⊞₂ D.fibre_interp_indicator_eq_box_add (δ i) (slotCompression p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 hL)
    exact (h.flat.finsetBoxSum_box (fun i hi => h.fibre_interp_indicator_eq_box_add (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.fibre_interp_indicator_eq_box_add (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (nondegenerate_shear_pair s hE)]
  refine finsetBoxSum_congr fun i hi => ?_
  rw [digit_shearCombination _ _ _ (Finset.mem_range.1 hi), digit_projectiveCompanion,
    weightedSupport_pair_box D (nondegenerate_digit_pair hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end AuxiliaryTheory.PrimeCoordinates
