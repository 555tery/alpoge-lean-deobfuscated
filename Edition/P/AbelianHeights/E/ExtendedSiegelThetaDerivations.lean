/- Reading edition
Defines the holomorphic algebra on the extended Siegel fiber chart, embeds base Siegel
functions, and proves fiber and heat-equation derivation formulas plus nonvanishing for
scaled weighted theta series.
-/

module
public import P.AbelianHeights.S.SiegelChartThetaJacobians
import P.AbelianHeights.T.ThetaCharacteristicShiftAndNonvanishing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open ArithmeticCore.HeightUnderFieldExtension TopologicalSpace

abbrev ExtendedChartIndex (g : ℕ) := ExtendedSymmetricIndex g ⊕ Option (Fin g)

def extendedChartOpen (g : ℕ) : Opens (ExtendedChartIndex g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ siegelChartOpen g},
    (siegelChartOpen g).isOpen.preimage (f := fun (x : ExtendedChartIndex g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev ExtendedChartAlgebra (g : ℕ) := holomorphicAlgebra (extendedChartOpen g)

instance : IsDomain (ExtendedChartAlgebra g) := by
  refine holomorphicAlgebra.is_domain_of_convex_of_nonempty (fun x hx y hy a b ha hb hab => convex_siegel_coords hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def basePullback (g : ℕ) : SiegelChartAlgebra g →ₐ[ℂ] ExtendedChartAlgebra g :=
  holomorphicAlgebra.comap7 (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem weighted_theta_contDiffOn (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : ExtendedChartIndex g → ℂ =>
      weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (extendedChartOpen g) := by
  have hf : ContDiff ℂ ∞ (fun x : ExtendedChartIndex g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : ExtendedChartIndex g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (extendedChartOpen g) {x | sourceSiegel (symmetricMatrixOfCoords x.1)} := fun x hx => hx
  exact ((contDiffOn_weightedShiftedTheta s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def fiberScaleCoord (g : ℕ) : ExtendedChartAlgebra g := holomorphicAlgebra.ofContDiffOn (fun x => x (.inr none)) (by fun_prop)

def scaledWeightedTheta (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : ThetaCharacteristic g M) : ExtendedChartAlgebra g :=
  holomorphicAlgebra.ofContDiffOn _ (weighted_theta_contDiffOn s M c r)

def scaledThetaGenerator (M : ℕ) (c : ThetaCharacteristic g M) : ExtendedChartAlgebra g := fiberScaleCoord g * scaledWeightedTheta 0 M 1 c

def normalizedCoordinateDerivation (j : Fin g) : Derivation ℂ (ExtendedChartAlgebra g) (ExtendedChartAlgebra g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr (some j)) 1)

def baseDerivation (t : ExtendedSymmetricIndex g) : Derivation ℂ (ExtendedChartAlgebra g) (ExtendedChartAlgebra g) :=
  holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inl t) 1)

private theorem proj_inl_add_smul_inl (x : ExtendedChartIndex g → ℂ) (u : ℂ) (t : ExtendedSymmetricIndex g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : ExtendedChartIndex g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem proj_inl_add_smul_inr (x : ExtendedChartIndex g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : ExtendedChartIndex g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem eval_matrix_add_smul_single (y : ExtendedSymmetricIndex g → ℂ) (t : ℂ) (p : SymmetricIndex g) :
    symmetricMatrixOfCoordinates (y + t • Pi.single (some p) 1) = symmetricMatrixOfCoordinates y + t • symmetricDirection p := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem directional_deriv_eq_zero_of_invariant (v : ExtendedChartIndex g → ℂ) (f : ExtendedChartAlgebra g)
    {F : (ExtendedChartIndex g → ℂ) → ℂ}
    (h : ∀ x : extendedChartOpen g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem basePullback_apply (F : SiegelChartAlgebra g) (x : extendedChartOpen g) :
    (basePullback g F).1 x = holomorphicAlgebra.extend2 F fun s => x.1 (.inl s) :=
  (holomorphicAlgebra.extend_apply2 F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem basePullback_injective : Function.Injective (basePullback g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : ExtendedChartAlgebra g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem fiber_deriv_basePullback (j : Fin g) (F : SiegelChartAlgebra g) : normalizedCoordinateDerivation j (basePullback g F) = 0 := by
  rw [normalizedCoordinateDerivation, Derivation.smul_apply, directional_deriv_eq_zero_of_invariant _ _
    (F := fun y => holomorphicAlgebra.extend2 F fun s => y (.inl s)) (basePullback_apply F)
    fun x t => by rw [proj_inl_add_smul_inr], smul_zero]

theorem base_deriv_basePullback (t : ExtendedSymmetricIndex g) (F : SiegelChartAlgebra g) :
    baseDerivation t (basePullback g F) =
      basePullback g (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ siegelChartOpen g := x.2
  refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _
    (F := fun y => holomorphicAlgebra.extend2 F fun s => y (.inl s)) (basePullback_apply F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : ExtendedSymmetricIndex g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : ExtendedSymmetricIndex g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (holomorphicAlgebra.extend2 F) (fderiv ℂ (holomorphicAlgebra.extend2 F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : ExtendedSymmetricIndex g → ℂ)) := by
    simpa using (holomorphicAlgebra.differentiable_at_extend F hx).hasFDerivAt
  simp only [proj_inl_add_smul_inl]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem fiber_deriv_fiberScaleCoord (j : Fin g) : normalizedCoordinateDerivation j (fiberScaleCoord g) = 0 := by
  rw [normalizedCoordinateDerivation, Derivation.smul_apply, directional_deriv_eq_zero_of_invariant _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem base_deriv_fiberScaleCoord (t : ExtendedSymmetricIndex g) : baseDerivation t (fiberScaleCoord g) = 0 := by
  exact directional_deriv_eq_zero_of_invariant _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem fiber_deriv_scaledWeightedTheta (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) :
    normalizedCoordinateDerivation j (scaledWeightedTheta s M 1 c) = scaledWeightedTheta (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : sourceSiegel (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) := x.2
  have hD : (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr (some j)) 1) (scaledWeightedTheta s M 1 c)).1 x =
      2 * Real.pi * I * (scaledWeightedTheta (j ::ₘ s) M 1 c).1 x := by
    refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _ (F := fun y =>
      weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := hasDerivAt_weightedTheta_z s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [weightedThetaSeries2, proj_inl_add_smul_inr]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, weightedThetaSeries2, scaledWeightedTheta, holomorphicAlgebra.ofContDiffOn]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr (some j)) 1) (scaledWeightedTheta s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem base_deriv_none_scaledWeightedTheta (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) :
    baseDerivation none (scaledWeightedTheta s M 1 c) = 0 := by
  refine directional_deriv_eq_zero_of_invariant _ _ (F := fun y =>
    weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [proj_inl_add_smul_inl]
  simp [symmetricMatrixOfCoordinates]

theorem base_deriv_some_scaledWeightedTheta (p : SymmetricIndex g) (s : Multiset (Fin g)) (M : ℕ)
    (c : ThetaCharacteristic g M) : baseDerivation (some p) (scaledWeightedTheta s M 1 c) =
      (2 * Real.pi * I : ℂ) • scaledWeightedTheta (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : sourceSiegel (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) := x.2
  refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _ (F := fun y =>
    weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := hasDerivAt_weightedTheta_tau s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [weightedThetaSeries2, proj_inl_add_smul_inl, eval_matrix_add_smul_single]
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem scaledWeightedTheta_zero (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) :
    scaledWeightedTheta s M 0 c = basePullback g (derivedThetaFunction s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show weightedThetaSeries2 s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = weightedThetaSeries2 s M _ 0 c
  rw [zero_smul]

theorem scaled_theta_ne_zero (M : ℕ) (c : ThetaCharacteristic g M) : scaledThetaGenerator M c ≠ 0 := by
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  have hτ : sourceSiegel (symmetricMatrixOfCoords t) := ht
  obtain ⟨z₀, hz₀⟩ := exists_theta_ne_zero hτ
  have key := theta_char_add_eq_shift hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - symmetricMatrixOfCoords t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (symmetricMatrixOfCoords t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : ExtendedChartIndex g → ℂ) ∈ extendedChartOpen g := hτ
  intro h
  have h1 := congrArg (fun f : ExtendedChartAlgebra g => f.1 ⟨_, hx⟩) h
  have hValueEq : (scaledThetaGenerator M c).1 ⟨_, hx⟩ = weightedShiftedThetaSum 0 (symmetricMatrixOfCoords t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - symmetricMatrixOfCoords t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * weightedThetaSeries2 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, weightedThetaSeries2]
    congr 1
    funext j
    simp [hw]
  have hValueNeZero : (scaledThetaGenerator M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [hValueEq, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact hValueNeZero h1

end ArithmeticCore.AbelianHeights2
