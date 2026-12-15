/- Reading edition
Introduces graded SL2 representations extended over rational functions and shows affine
compatible matrices carry graded lattice sections to shifted lattices, compatibly with
weight projections.
-/

module
public import P.PrimeCoordinates.L.LocalLatticesAndSpecializationRelation

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def matrixRegularAt (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ CoordPolynomial s
abbrev constantLift (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def xSubCPowUnit (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (wittVariables c ^ n) (pow_ne_zero n (xSubC_ne_zero c))
def xPowUnit (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure AffineCompatible {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, matrixRegularAt (b v : OnePoint K) r ∧ g = constantLift (κ v) * diagonalTorus (xSubCPowUnit (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → matrixRegularAt (s : OnePoint K) g
  infty : ∃ r, matrixRegularAt OnePoint.infty r ∧ g = r * diagonalTorus (xPowUnit K G)

structure DegreeCompatible (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends GradedSLTwoRepresentation K W m where
  idem : ∀ i, π i * π i = π i
  trace_zero_on_real_span : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  proj_shift_mul_V : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  map_baseChange2 : ∀ g, (ϱ (constantLift g)).1 = (ρ g).1.baseChange (RatFunc K)
  map_unipotent : ∀ β, (ϱ (upperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  map_diag : ∀ t : (RatFunc K)ˣ, (ϱ (diagonalTorus t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  preserves_regular : ∀ s g, matrixRegularAt s g → ∀ S, toGradedSLTwoRepresentation.BoundedTensorSublattice S → ∀ w ∈ regularTensorSubmodule s S, (ϱ g).1 w ∈ regularTensorSubmodule s S
  smul_compat : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, RegularAt3 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, SpecializesTo c w x → SpecializesTo c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace DegreeCompatible
variable (R : DegreeCompatible K W m)
abbrev projBaseChange (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem ratAction_mul (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  rw [map_mul]; rfl
theorem invariant_top2 : R.toGradedSLTwoRepresentation.BoundedTensorSublattice ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem projBaseChange_comp (i j : ℤ) (w) : R.projBaseChange i (R.projBaseChange j w) = if i = j then R.projBaseChange j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.trace_zero_on_real_span i j h, LinearMap.baseChange_zero]; rfl

theorem ratAction_diagonal_of_eigenvector (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.projBaseChange i w = w) :
    (R.ϱ (diagonalTorus t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  have key : ∀ i', R.projBaseChange i' w = if i' = i then w else 0 := fun i' => by
    conv_lhs => rw [← h]
    rw [R.projBaseChange_comp, h]
  simp only [R.map_diag, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [← h]
    show 0 = _ • (R.π i).baseChange (RatFunc K) w
    rw [R.out i hi, LinearMap.baseChange_zero, LinearMap.zero_apply, smul_zero]

variable {R}
theorem ratAction_mem_localLattice_of_regular {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z a)) {g}
    (hg : matrixRegularAt (c : OnePoint K) g) {w} (hw : w ∈ logBalancedWordCount c z) : (R.ϱ g).1 w ∈ logBalancedWordCount c z :=
  map_mem_of_mem_localLattice (R.ϱ g).1 (logBalancedWordCount c z) (fun a _ hr _ hx => zpow_smul_mem_localLattice a
    (R.preserves_regular _ g hg _ (hz a) _ (tmul_mem_local_sections hr hx))) hw

theorem ratAction_nodeFactor_mem_localLattice {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ logBalancedWordCount c z) :
    (R.ϱ (constantLift κ * diagonalTorus (xSubCPowUnit c n))).1 w ∈ logBalancedWordCount c z' := by
  refine map_mem_of_mem_localLattice _ (logBalancedWordCount c z') (fun a r hr x hx => ?_) hw
  simp only [R.ratAction_mul, R.map_diag, R.map_baseChange2, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.baseChange_tmul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : wittVariables c ^ (-a) * (xSubCPowUnit c n : RatFunc K) ^ (-2 * i - 1) = wittVariables c ^ (-(a + n * (2 * i + 1))) := by
    rw [xSubCPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (xSubC_ne_zero c)]
    congr 1; ring
  rw [e]
  exact tmul_mem_localLattice _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem coefficientSpace_action (hg : AffineCompatible b κ n G g) (hs : ∀ v a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : coefficientSpace b z c w) (hi : R.projBaseChange i w = w) : coefficientSpace b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) where
  node v := by
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.ratAction_mul]
    exact ratAction_nodeFactor_mem_localLattice (hz v) (ratAction_mem_localLattice_of_regular (hs v) hr (hw.node v))
  off s hb := R.preserves_regular _ g (hg.off s hb) ⊤ R.invariant_top2 _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    have hX : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * (xPowUnit K G : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [xPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    have := R.preserves_regular _ r hr ⊤ R.invariant_top2 _ hw.infty
    rw [map_smul] at this
    rwa [e, R.ratAction_mul, R.ratAction_diagonal_of_eigenvector _ hi, map_smul, smul_smul, hX]

variable (R b z) in
def weightedSpan (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, coefficientSpace b z (c - G * (2 * i + 1)) w ∧ R.projBaseChange i w = w}

theorem projBaseChange_mem_weightedSpan (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.projBaseChange i w ∈ R.weightedSpan b z G (c + G * (2 * i + 1)) := by
  have key : gen b z c ≤ (R.weightedSpan b z G (c + G * (2 * i + 1))).comap (R.projBaseChange i) := by
    rw [gen, Submodule.span_le]
    intro u (hu : coefficientSpace b z c u)
    rw [SetLike.mem_coe, Submodule.mem_comap, weightedSpan]
    refine Submodule.subset_span ⟨i, ?_, by rw [R.projBaseChange_comp]; simp⟩
    rw [add_sub_cancel_right]
    exact hu.coefficientSpace_baseChange _ fun v a x hx => hπ v a i x hx
  exact key hw

theorem ratAction_borel_mem_weightedSpan (hs : ∀ v a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.weightedSpan b z G c) : (R.ϱ (diagonalTorus t * upperUnipotent β)).1 w ∈ R.weightedSpan b z G c := by
  have key : R.weightedSpan b z G c ≤ (R.weightedSpan b z G c).comap (R.ϱ (diagonalTorus t * upperUnipotent β)).1 := by
    conv_lhs => rw [weightedSpan]
    rw [Submodule.span_le]
    rintro u ⟨i, hu, hui⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.ratAction_mul, R.map_unipotent]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have hc : R.projBaseChange (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
      have := congrArg (fun f : Module.End K W => f.baseChange (RatFunc K) u) (R.proj_shift_mul_V i l)
      have hBaseChangeFix : (R.π i).baseChange (RatFunc K) u = u := hui
      simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, hBaseChangeFix] using this
    rw [R.ratAction_diagonal_of_eigenvector t hc, weightedSpan]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.coefficientSpace_baseChange _ fun v a x hx =>
      (hs v a l).2 x hx).lower_left_trace_eq_zero ?_, hc⟩)
    have : (0 : ℤ) ≤ G * l := by positivity
    linarith
  exact key hw

theorem ratAction_mul_borel_mem_gen (hg : AffineCompatible b κ n G g) (hs : ∀ v a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (diagonalTorus t * upperUnipotent β))).1 (R.projBaseChange i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  have key : R.weightedSpan b z G (c + G * (2 * i + 1)) ≤ (gen b z' (c + G * (2 * i + 1))).comap (R.ϱ g).1 := by
    rw [weightedSpan, Submodule.span_le]
    rintro u ⟨j, hu, hWitnessSpec⟩
    have := coefficientSpace_action hg hs hz hu hWitnessSpec
    rw [sub_add_cancel] at this
    exact Submodule.subset_span this
  rw [R.ratAction_mul]
  exact key (ratAction_borel_mem_weightedSpan hs t β (projBaseChange_mem_weightedSpan hπ i hw))
end DegreeCompatible

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
