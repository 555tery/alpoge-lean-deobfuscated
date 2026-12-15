/- Reading edition
Builds a smooth function algebra on a Siegel chart with a scale coordinate, defines scaled
theta constants and frame Jacobian forms, and computes their derivatives via the heat
equation.
-/

module
public import P.AbelianHeights.S.SmoothnessOfWeightedThetaSeries
public import P.Arithmetic.H.HolomorphicFunctionAlgebraAndJacobian

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open ArithmeticCore.HeightUnderFieldExtension TopologicalSpace

abbrev ExtendedSymmetricIndex (g : ℕ) := Option (SymmetricIndex g)

def symmetricMatrixOfCoordinates (x : ExtendedSymmetricIndex g → ℂ) : Matrix (Fin g) (Fin g) ℂ := symmetricMatrixOfCoords fun p => x (some p)

def siegelChartOpen (g : ℕ) : Opens (ExtendedSymmetricIndex g → ℂ) :=
  ⟨{x | sourceSiegel (symmetricMatrixOfCoordinates x)},
    isOpen_siegel_coords.preimage (f := fun (x : ExtendedSymmetricIndex g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev SiegelChartAlgebra (g : ℕ) := holomorphicAlgebra (siegelChartOpen g)

instance : IsDomain (SiegelChartAlgebra g) := by
  refine holomorphicAlgebra.is_domain_of_convex_of_nonempty (fun x hx y hy a b ha hb hab => convex_siegel_coords hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem exists_siegelChart_point {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (κ : ℂ) :
    ∃ x : siegelChartOpen g, symmetricMatrixOfCoordinates x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := exists_coords_of_isSymm hτ.1
  have hx : sourceSiegel (symmetricMatrixOfCoordinates fun o => o.elim κ t) := by
    change sourceSiegel (symmetricMatrixOfCoords t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem contDiffOn_derivedThetaConstant (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) :
    ContDiffOn ℂ ∞ (fun x : ExtendedSymmetricIndex g → ℂ => weightedThetaSeries2 s M (symmetricMatrixOfCoordinates x) 0 c) (siegelChartOpen g) := by
  have hf : ContDiff ℂ ∞ (fun x : ExtendedSymmetricIndex g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : ExtendedSymmetricIndex g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (siegelChartOpen g)
      {x | sourceSiegel (symmetricMatrixOfCoords x.1)} := fun x hx => hx
  have h := (contDiffOn_weightedShiftedTheta s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, weightedThetaSeries2, symmetricMatrixOfCoordinates]

def scaleCoordinate2 (g : ℕ) : SiegelChartAlgebra g := holomorphicAlgebra.ofContDiffOn (fun x => x none) (by fun_prop)

def derivedThetaFunction (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) : SiegelChartAlgebra g :=
  holomorphicAlgebra.ofContDiffOn _ (contDiffOn_derivedThetaConstant s M c)

def thetaGenerator (M : ℕ) (c : ThetaCharacteristic g M) : SiegelChartAlgebra g := scaleCoordinate2 g * derivedThetaFunction 0 M c

def gradientThetaDet (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → ThetaCharacteristic g M) : ℂ :=
  (Matrix.of fun i j => weightedThetaSeries2 {j} M τ 0 (E i)).det

def scaledGradientDet (M : ℕ) (E : Fin g → ThetaCharacteristic g M) : SiegelChartAlgebra g :=
  scaleCoordinate2 g ^ (g + 2) * (Matrix.of fun i j => derivedThetaFunction {j} M (E i)).det

def normalizedJacobian (F : ExtendedSymmetricIndex g → SiegelChartAlgebra g) : SiegelChartAlgebra g :=
  ((2 * Real.pi * I) ^ Fintype.card (SymmetricIndex g))⁻¹ • (scaleCoordinate2 g ^ (2 * g + 3) * holomorphicAlgebra.jacobianDet6 F)

def frameJacobianForm (M : ℕ) (f : Frame g M) : SiegelChartAlgebra g := normalizedJacobian fun s => thetaGenerator M (f s)

def isHomogeneousInScale (d : ℕ) (F : SiegelChartAlgebra g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : siegelChartOpen g, F.1 x = x.1 none ^ d * f (symmetricMatrixOfCoordinates x.1)

private theorem det_apply_point {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (SiegelChartAlgebra g)) (x : siegelChartOpen g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (holomorphicAlgebra.value2 x).toRingHom A

private theorem card_symmetricIndex (g : ℕ) : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem evaluationMatrix_add_single (x : ExtendedSymmetricIndex g → ℂ) (t : ℂ) (p : SymmetricIndex g) :
    symmetricMatrixOfCoordinates (x + t • Pi.single (some p) 1) = symmetricMatrixOfCoordinates x + t • symmetricDirection p := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem scaledThetaConstant_apply (M : ℕ) (c : ThetaCharacteristic g M) (x : siegelChartOpen g) :
    (thetaGenerator M c).1 x = x.1 none * thetaConstant M (symmetricMatrixOfCoordinates x.1) c := by
  rw [thetaConstant, theta_eq_weightedTheta_zero]
  rfl

theorem scaledGradientDet_apply (M : ℕ) (E : Fin g → ThetaCharacteristic g M) (x : siegelChartOpen g) :
    (scaledGradientDet M E).1 x = x.1 none ^ (g + 2) * gradientThetaDet M (symmetricMatrixOfCoordinates x.1) E := by
  have hWitness : ∀ F : SiegelChartAlgebra g, F.1 x = holomorphicAlgebra.value2 x F := fun _ => rfl
  rw [hWitness, scaledGradientDet, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem scaleDeriv_derivedTheta_eq_zero (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) :
    holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single none 1) (derivedThetaFunction s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _
    (F := fun y => weightedThetaSeries2 s M (symmetricMatrixOfCoordinates y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => weightedThetaSeries2 s M (symmetricMatrixOfCoordinates (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => weightedThetaSeries2 s M (symmetricMatrixOfCoordinates x.1) 0 c := by
    funext t
    simp [symmetricMatrixOfCoordinates]
  exact h ▸ hasDerivAt_const _ _

theorem periodDeriv_derivedTheta_eq_heat (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) (p : SymmetricIndex g) :
    holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single (some p) 1) (derivedThetaFunction s M c) =
      (2 * Real.pi * I : ℂ) • derivedThetaFunction (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _
    (F := fun y => weightedThetaSeries2 s M (symmetricMatrixOfCoordinates y) 0 c) (fun _ => rfl) x ?_
  have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  have h := hasDerivAt_weightedTheta_tau s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [evaluationMatrix_add_single]
  exact h

theorem deriv_scaleCoordinate (t : ExtendedSymmetricIndex g) :
    holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (scaleCoordinate2 g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : ExtendedSymmetricIndex g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : ExtendedSymmetricIndex g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem deriv_scaledThetaConstant_apply (M : ℕ) (c : ThetaCharacteristic g M) (t : ExtendedSymmetricIndex g) (x : siegelChartOpen g) :
    (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (thetaConstant M (symmetricMatrixOfCoordinates x.1) c) fun p => normalizedThetaDerivative M (symmetricMatrixOfCoordinates x.1) c p := by
  have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  rw [thetaGenerator, Derivation.leibniz, deriv_scaleCoordinate]
  cases t with
  | none =>
    rw [scaleDeriv_derivedTheta_eq_zero, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * thetaConstant M (symmetricMatrixOfCoordinates x.1) c
    rw [one_mul, thetaConstant, theta_eq_weightedTheta_zero]
    rfl
  | some p =>
    rw [periodDeriv_derivedTheta_eq_heat, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * normalizedThetaDerivative M (symmetricMatrixOfCoordinates x.1) c p
    rw [thetaNullTauDeriv_eq M hx c p]
    show x.1 none * ((2 * Real.pi * I) * weightedThetaSeries2 (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (symmetricMatrixOfCoordinates x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem frameJacobianForm_apply (M : ℕ) (f : Frame g M) (x : siegelChartOpen g) :
    (frameJacobianForm M f).1 x = x.1 none ^ thetaFrameExponent g * thetaFrameDeterminant M (symmetricMatrixOfCoordinates x.1) f := by
  have hFirstComponentEq : (holomorphicAlgebra.jacobianDet6 fun s => thetaGenerator M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (SymmetricIndex g) * thetaFrameDeterminant M (symmetricMatrixOfCoordinates x.1) f := by
    rw [holomorphicAlgebra.jacobianDet6, det_apply_point]
    have hA : (Matrix.of fun s t : ExtendedSymmetricIndex g =>
        holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : ExtendedSymmetricIndex g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : ExtendedSymmetricIndex g => t.elim (thetaConstant M (symmetricMatrixOfCoordinates x.1) (f s))
            fun p => normalizedThetaDerivative M (symmetricMatrixOfCoordinates x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, deriv_scaledThetaConstant_apply]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have hWitness : ∀ F : SiegelChartAlgebra g, F.1 x = holomorphicAlgebra.value2 x F := fun _ => rfl
  have hκ : holomorphicAlgebra.value2 x (scaleCoordinate2 g) = x.1 none := rfl
  have hn : thetaFrameExponent g = Fintype.card (SymmetricIndex g) + (2 * g + 3) := by
    rw [card_symmetricIndex, thetaFrameExponent]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (SymmetricIndex g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [hWitness, frameJacobianForm, normalizedJacobian, map_smul, map_mul, map_pow, hκ, ← hWitness, hFirstComponentEq, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end ArithmeticCore.AbelianHeights2
