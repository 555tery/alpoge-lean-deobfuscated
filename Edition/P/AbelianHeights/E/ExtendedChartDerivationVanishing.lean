/- Reading edition
Relates the extended chart algebra to the Siegel chart by restriction, and proves that a
scaling-homogeneous function vanishes when all restricted iterated z-derivatives vanish,
via Taylor expansion along lines.
-/

module
public import P.AbelianHeights.E.ExtendedSiegelThetaDerivations
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open ArithmeticCore.HeightUnderFieldExtension

def restrictToChart (g : ℕ) : ExtendedChartAlgebra g →ₐ[ℂ] SiegelChartAlgebra g :=
  holomorphicAlgebra.comap7 (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : ExtendedSymmetricIndex g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : ExtendedSymmetricIndex g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem restrict_basePullback (F : SiegelChartAlgebra g) : restrictToChart g (basePullback g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem restrict_thetaCoordinates (M : ℕ) (c : ThetaCharacteristic g M) :
    restrictToChart g (scaledThetaGenerator M c) = thetaGenerator M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates x.1) 0 c
  rw [one_smul]
  rfl

private def directionVector (w : Fin g → ℂ) : ExtendedChartIndex g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def chartEmbedding (y : ExtendedSymmetricIndex g → ℂ) : ExtendedChartIndex g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem chartEmbedding_add_mem {y : ExtendedSymmetricIndex g → ℂ} (hy : y ∈ siegelChartOpen g) (w : Fin g → ℂ) (t : ℂ) :
    chartEmbedding y + t • directionVector w ∈ extendedChartOpen g := by
  have h : (fun s => (chartEmbedding y + t • directionVector w) (.inl s)) = y := by
    funext s
    simp [chartEmbedding, directionVector]
  show (fun s => (chartEmbedding y + t • directionVector w) (.inl s)) ∈ siegelChartOpen g
  rw [h]
  exact hy

private theorem derivation_direction_eq_sum (w : Fin g → ℂ) (G : ExtendedChartAlgebra g) :
    holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (directionVector w) G =
      ∑ j, (2 * Real.pi * I * w j) • normalizedCoordinateDerivation j G := by
  have hEmbeddingEqSum : directionVector w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : ExtendedChartIndex g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [directionVector, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (holomorphicAlgebra.extend2 G) x (directionVector w) =
    holomorphicAlgebra.value2 x (∑ j, (2 * Real.pi * I * w j) • normalizedCoordinateDerivation j G)
  rw [map_sum, hEmbeddingEqSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : holomorphicAlgebra.value2 x (normalizedCoordinateDerivation j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (holomorphicAlgebra.extend2 G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (holomorphicAlgebra.extend2 G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem has_deriv_at_extend_along_line (G : ExtendedChartAlgebra g) (x v : ExtendedChartIndex g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ extendedChartOpen g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => holomorphicAlgebra.extend2 G (x + s • v))
      (holomorphicAlgebra.extend2 (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v G) (x + t • v)) t := by
  rw [show holomorphicAlgebra.extend2 _ (x + t • v) = _ from
    holomorphicAlgebra.extend_apply2 (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v G) ⟨x + t • v, hx t⟩,
    holomorphicAlgebra.directional_derivation_apply2]
  have hG : HasFDerivAt (holomorphicAlgebra.extend2 G) (fderiv ℂ (holomorphicAlgebra.extend2 G) (x + t • v)) (x + t • v) :=
    (holomorphicAlgebra.differentiable_at_extend G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem iterated_deriv_extend_along_line (x v : ExtendedChartIndex g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ extendedChartOpen g)
    (k : ℕ) (G : ExtendedChartAlgebra g) :
    iteratedDeriv k (fun s : ℂ => holomorphicAlgebra.extend2 G (x + s • v)) =
      fun s => holomorphicAlgebra.extend2 ((holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v G)]
    congr 1
    funext t
    exact (has_deriv_at_extend_along_line G x v hx t).deriv

private theorem eq_zero_on_line_of_derivs_vanish (G : ExtendedChartAlgebra g) (x v : ExtendedChartIndex g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ extendedChartOpen g)
    (h : ∀ k, holomorphicAlgebra.extend2 ((holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v)^[k] G) x = 0) (t : ℂ) :
    holomorphicAlgebra.extend2 G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => holomorphicAlgebra.extend2 G (x + s • v)) :=
    fun s => (has_deriv_at_extend_along_line G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => holomorphicAlgebra.extend2 G (x + s • v)) 0 = 0 := fun n => by
    rw [iterated_deriv_extend_along_line x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def derivationWord (l : List (Fin g)) : ExtendedChartAlgebra g →ₗ[ℂ] ExtendedChartAlgebra g :=
  l.foldr (fun j L => (normalizedCoordinateDerivation j).toLinearMap ∘ₗ L) LinearMap.id

private theorem derivationWord_apply (l : List (Fin g)) (G : ExtendedChartAlgebra g) :
    derivationWord l G = l.foldr (fun j G => normalizedCoordinateDerivation j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => normalizedCoordinateDerivation j G) ih

private theorem restrict_words_vanish_after_direction {G : ExtendedChartAlgebra g}
    (h : ∀ l : List (Fin g), restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G)
      (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (directionVector w) G)) = 0 := by
  rw [← derivationWord_apply, derivation_direction_eq_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, derivationWord_apply, smul_eq_zero]
  exact Or.inr hj

private theorem restrict_words_vanish_after_iterate {G : ExtendedChartAlgebra g}
    (h : ∀ l : List (Fin g), restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G)
      ((holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (directionVector w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact restrict_words_vanish_after_direction ih w

theorem eq_zero_of_homogeneous_words_vanish {m : ℕ} {F : ExtendedChartAlgebra g}
    (hF : ∀ x x' : extendedChartOpen g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : extendedChartOpen g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x hx2
    have hyo : (fun s => x.1 (.inl s)) ∈ siegelChartOpen g := x.2
    have hmem := chartEmbedding_add_mem hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = chartEmbedding (fun s => x.1 (.inl s)) + (1 : ℂ) • directionVector fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [chartEmbedding, directionVector]
      · simp [chartEmbedding, directionVector, hx2]
      · simp [chartEmbedding, directionVector]
    have hLeftImageMem : chartEmbedding (fun s => x.1 (.inl s)) ∈ extendedChartOpen g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := eq_zero_on_line_of_derivs_vanish F _ _ hmem (fun k => ?_) 1
    · rw [← hx, holomorphicAlgebra.extend_apply2] at hz
      exact hz
    · have h0 := congrArg (fun G : SiegelChartAlgebra g => G.1 ⟨_, hyo⟩) (restrict_words_vanish_after_iterate h (fun j => x.1 (.inr (some j))) k [])
      exact (holomorphicAlgebra.extend_apply2 _ ⟨_, hLeftImageMem⟩).trans h0
  have hpos : ∀ x : extendedChartOpen g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ extendedChartOpen g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ siegelChartOpen g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : basePullback g (scaleCoordinate2 g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have hValueNeZero : basePullback g (scaleCoordinate2 g) ≠ 0 := by
    obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : ExtendedChartIndex g → ℂ) ∈ extendedChartOpen g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : ExtendedChartAlgebra g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left hValueNeZero

end ArithmeticCore.AbelianHeights2
